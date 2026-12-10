import logging
import sys
import html
from collections import defaultdict
import os

# Conditional Telegram Import
# Telegram is optional due to regional bans (e.g., India)
# Set ENABLE_TELEGRAM=true to enable the Telegram bot
_TELEGRAM_AVAILABLE = False
try:
    import httpx
    from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup
    from telegram.ext import Application, CommandHandler, MessageHandler, CallbackQueryHandler, ContextTypes, filters
    from telegram.request import HTTPXRequest
    from telegram.error import NetworkError, TimedOut
    _TELEGRAM_AVAILABLE = True
except ImportError:
    # Telegram library not installed - will use web server only
    httpx = None
    Update = None
    InlineKeyboardButton = None
    InlineKeyboardMarkup = None
    Application = None
    CommandHandler = None
    MessageHandler = None
    CallbackQueryHandler = None
    ContextTypes = None
    filters = None
    HTTPXRequest = None
    NetworkError = None
    TimedOut = None
import ctypes
import subprocess
import asyncio
import re
import time
import threading
import signal
import http.server
import socketserver
import json
import gzip
import hashlib
import concurrent.futures
from email.message import Message as _EmailMessage
from email.parser import BytesParser as _EmailBytesParser
from email.policy import default as _email_default_policy
import tempfile
from typing import Union, Optional, Any, Dict, Callable, Awaitable
import requests
import jwt
import datetime
import socket  # Import the socket module for socket.timeout
import base64
import uuid
import shutil
import mimetypes
import atexit
from urllib.parse import urlparse, parse_qs, unquote
from env_config import get_env

from gh import update_github_pages_with_video, delete_video_from_drive_and_github, get_commit_details
from production_benchmark import run_production_benchmark, BENCHMARKING_ENABLED, _save_json_and_csv
from recon_integration import update_recon_index_scores

from admin_auth import authenticate_admin, get_session_expiry_time, update_admin_credential_in_file, verify_password, ADMIN_CREDENTIALS, SESSION_TIMEOUT_ENABLED, SESSION_DURATION_DAYS

# Configuration
TELEGRAM_BOT_TOKEN = get_env("TELEGRAM_BOT_TOKEN")
TELEGRAM_BOT_API_BASE_URL = get_env("TELEGRAM_BOT_API_BASE_URL", "").strip()
TELEGRAM_BOT_API_BASE_FILE_URL = get_env("TELEGRAM_BOT_API_BASE_FILE_URL", "").strip()
TELEGRAM_BOT_API_LOCAL_MODE = get_env("TELEGRAM_BOT_API_LOCAL_MODE", "false").strip().lower() in {"1", "true", "yes", "on"}
ENABLE_TELEGRAM = get_env("ENABLE_TELEGRAM", "false").strip().lower() in {"1", "true", "yes", "on"}
USE_GITHUB_PAGES = True
PUBLIC_WEBSITE_URL = get_env("PUBLIC_WEBSITE_URL", "https://projectglyphmotion.github.io/")
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
OUTPUT_SUBDIRECTORY = os.path.join(BASE_DIR, "output")
INPUT_SUBDIRECTORY = os.path.join(BASE_DIR, "input")
WEB_SERVER_PORT = 5000
TRACKING_SUBDIRECTORY = os.path.join(BASE_DIR, "tracking")
LEGACY_TRACKING_DATA_FILE = os.path.join(BASE_DIR, 'tracking_data.json')
TRACKING_DATA_FILE = os.path.join(TRACKING_SUBDIRECTORY, 'tracking_data.json')
UPTIME_DATA_FILE = os.path.join(TRACKING_SUBDIRECTORY, 'uptime_data.json')
TELEGRAM_CHAT_LOG_FILE = os.path.join(TRACKING_SUBDIRECTORY, 'telegram_chat_logs.jsonl')
UPTIME_MAX_EVENTS = 200000
UPTIME_HEARTBEAT_INTERVAL_SECONDS = 5
UPTIME_OFFLINE_INFER_MULTIPLIER = 2.5
UPTIME_EVENT_DEDUPE_TOLERANCE_SECONDS = 2.0
UPTIME_SHUTDOWN_BROADCAST_GRACE_SECONDS = 0.75
POWER_TELEMETRY_MAX_SAMPLES = 20000

FRAME_RESTRICTION_ENABLED = True
FRAME_RESTRICTION_VALUE = 200000
FFPROBE_TIMEOUT_SECONDS = 10

JWT_SECRET_KEY = get_env("JWT_SECRET_KEY", "")

# Master admin accounts must also exist in ADMIN_CREDENTIALS in admin_auth.py.
MASTER_ADMIN_USERNAMES = {"SHITIJ.dev", "sayann70"}
MASTER_ADMIN_USER_IDS = {188357894, 1883578947, 915418821}

_ADS_ENABLED_GLOBALLY = False
_SHOW_ADS_TO_ADMINS = False
AD_SETTINGS_FILE = os.path.join(BASE_DIR, 'ad_settings.json')

PREVIEW_SUBDIRECTORY = os.path.join(BASE_DIR, "preview_temp")
CHUNK_UPLOAD_SUBDIRECTORY = os.path.join(BASE_DIR, "chunk_uploads")
PREVIEW_CLEANUP_TIMEOUT_SECONDS = 300
PREVIEW_CLEANUP_INTERVAL_SECONDS = 60


def ensure_runtime_directories():
    """Creates all required runtime directories if they were removed or are missing."""
    for directory in (
        OUTPUT_SUBDIRECTORY,
        INPUT_SUBDIRECTORY,
        PREVIEW_SUBDIRECTORY,
        CHUNK_UPLOAD_SUBDIRECTORY,
        TRACKING_SUBDIRECTORY,
    ):
        os.makedirs(directory, exist_ok=True)


ensure_runtime_directories()

logging.basicConfig(format="%(asctime)s - %(name)s - %(levelname)s - %(message)s", level=logging.INFO)
logger = logging.getLogger(__name__)

# Suppress polling/request spam while keeping bot interaction logs from this module visible.
logging.getLogger("httpx").setLevel(logging.WARNING)
if _TELEGRAM_AVAILABLE:
    logging.getLogger("telegram.ext.Application").setLevel(logging.WARNING)
    logging.getLogger("telegram").setLevel(logging.WARNING)
    
    class TelegramNetworkFilter(logging.Filter):
        """Suppress noisy tracebacks & rapid duplicate bursts for transient Telegram polling network errors."""
        _lock = threading.Lock()
        _last_logged_at = 0.0
        _suppressed = 0

        def filter(self, record):
            exc_str = ""
            if record.exc_info:
                exc_type, exc_val, _ = record.exc_info
                exc_str = f"{exc_type.__name__}: {exc_val}"
            else:
                exc_str = str(record.getMessage() or "")

            transient_markers = (
                "ReadError",
                "ConnectError",
                "ConnectTimeout",
                "ReadTimeout",
                "TimedOut",
                "NetworkError",
                "RemoteProtocolError",
                "Temporary failure in name resolution",
                "httpcore",
                "httpx",
            )
            if any(k in exc_str for k in transient_markers):
                now = time.monotonic()
                with self._lock:
                    if now - self._last_logged_at < 30.0:
                        self._suppressed += 1
                        return False
                    suppressed = self._suppressed
                    self._suppressed = 0
                    self._last_logged_at = now
                suffix = f" ({suppressed} suppressed)" if suppressed > 0 else ""
                summary = str(record.exc_info[1] or record.exc_info[0].__name__) if record.exc_info else exc_str
                record.levelno = logging.WARNING
                record.levelname = "WARNING"
                record.msg = f"Telegram polling transient network issue (auto-reconnecting): {summary}{suffix}"
                record.args = ()
                record.exc_info = None
                record.exc_text = None
            return True

    logging.getLogger("telegram.ext.Updater").addFilter(TelegramNetworkFilter())

# Global variable for web server status and tracking data
_current_processing_status: Union[str, None] = None
_status_lock = threading.RLock()  # Re-entrant lock protects status + inline progress guard against same-thread self-deadlock
_tracking_data: list = []  # List to hold processed video tracking data
_tracking_data_lock = threading.RLock()  # Re-entrant lock to avoid deadlocks in nested save paths
_uptime_data: dict = {}
_uptime_data_lock = threading.Lock()
_uptime_monitor_stop_event = threading.Event()
_uptime_monitor_thread: Optional[threading.Thread] = None
_admin_tracker_landing_sessions: Dict[str, float] = {}
_admin_tracker_landing_sessions_lock = threading.Lock()
_telegram_chat_log_lock = threading.Lock()

# List to keep track of invalidated JWTs (for immediate logout)
_invalidated_tokens = set()
_token_invalidation_lock = threading.Lock()


def _record_admin_tracker_landing_once(session_id: str, admin_username: str, source_ip: str) -> bool:
    """Returns True only the first time a landing session ID is seen."""
    clean_session = (session_id or '').strip()
    if not clean_session:
        return False

    now = time.time()
    cutoff = now - 86400
    with _admin_tracker_landing_sessions_lock:
        stale_keys = [k for k, ts in _admin_tracker_landing_sessions.items() if ts < cutoff]
        for stale_key in stale_keys:
            _admin_tracker_landing_sessions.pop(stale_key, None)

        if clean_session in _admin_tracker_landing_sessions:
            return False

        _admin_tracker_landing_sessions[clean_session] = now

    logger.info(f"Admin landed on tracker page: {admin_username} ({source_ip})")
    return True

# Preview Session Management
# Stores preview sessions: {session_id: {'video_path': str, 'created_at': float, 'used': bool}}
_preview_sessions = {}
_preview_sessions_lock = threading.Lock()

_benchmark_lock = threading.Lock()
_benchmark_in_progress = False
_benchmarking_enabled_runtime = BENCHMARKING_ENABLED
_benchmarking_enabled_lock = threading.Lock()
_active_benchmark_task = None
_benchmark_progress: Dict[str, Any] = {
    "runId": "",
    "progressPct": 0,
    "stage": "idle",
    "detail": "",
    "etaSeconds": None,
    "updatedAt": 0,
}

_processing_job_lock = threading.Lock()
_active_processing_job: Dict[str, Any] = {
    "jobId": "",
    "future": None,
    "startedAt": 0,
    "cancelRequested": False,
    "ownerClientId": "",
    "ownerClientIp": "",
    "ownerUsername": "",
    "ownerIsAdmin": False,
    "ownerSource": "",
}
_last_processing_cancellation_ts = 0.0
_telegram_network_error_last_logged_at = 0.0
_telegram_network_error_suppressed_count = 0

_processing_queue_lock = threading.Lock()
_processing_request_queue: list = []
_processing_queue_worker_running = False
_processing_duration_history_seconds: list[float] = []
_processing_duration_history_limit = 20

_active_async_processes_lock = threading.Lock()
_active_async_processes: Dict[int, Dict[str, Any]] = {}

# Deletion queue state: serialize delete operations to avoid concurrent GitHub/Drive mutation races.
_delete_queue_lock = threading.Lock()
_delete_request_queue: list = []
_delete_worker_running = False


def _enqueue_delete_request(job: Dict[str, Any]) -> int:
    """Appends a delete job and returns its 1-based queue position."""
    with _delete_queue_lock:
        _delete_request_queue.append(job)
        # Include active in-flight worker job in position so queued status is intuitive.
        in_flight = 1 if _delete_worker_running else 0
        return len(_delete_request_queue) + in_flight


def _try_start_delete_worker() -> bool:
    """Marks delete worker as running if not already active."""
    global _delete_worker_running
    with _delete_queue_lock:
        if _delete_worker_running:
            return False
        _delete_worker_running = True
        return True


def _stop_delete_worker() -> None:
    """Marks delete worker as stopped."""
    global _delete_worker_running
    with _delete_queue_lock:
        _delete_worker_running = False


def is_benchmarking_enabled() -> bool:
    """Returns current runtime benchmark enable state."""
    with _benchmarking_enabled_lock:
        return bool(_benchmarking_enabled_runtime)


def set_benchmarking_enabled(enabled: bool) -> bool:
    """Sets runtime benchmark enable state and returns updated value."""
    global _benchmarking_enabled_runtime
    with _benchmarking_enabled_lock:
        _benchmarking_enabled_runtime = bool(enabled)
        return _benchmarking_enabled_runtime


def _new_processing_job_id() -> str:
    return str(uuid.uuid4())


def _new_benchmark_run_id() -> str:
    return f"bench-{int(time.time() * 1000)}"


def _set_benchmark_progress(
    *,
    progress_pct: Optional[int] = None,
    stage: Optional[str] = None,
    detail: Optional[str] = None,
    eta_seconds: Optional[int] = None,
    run_id: Optional[str] = None,
) -> None:
    with _benchmark_lock:
        if run_id is not None:
            _benchmark_progress["runId"] = run_id
        if progress_pct is not None:
            _benchmark_progress["progressPct"] = max(0, min(100, int(progress_pct)))
        if stage is not None:
            _benchmark_progress["stage"] = stage
        if detail is not None:
            _benchmark_progress["detail"] = detail
        _benchmark_progress["etaSeconds"] = eta_seconds
        _benchmark_progress["updatedAt"] = int(time.time())


def _reset_benchmark_progress() -> None:
    with _benchmark_lock:
        _benchmark_progress.update({
            "runId": "",
            "progressPct": 0,
            "stage": "idle",
            "detail": "",
            "etaSeconds": None,
            "updatedAt": int(time.time()),
        })


def _set_active_benchmark_task(task) -> None:
    global _active_benchmark_task
    with _benchmark_lock:
        _active_benchmark_task = task


def _clear_active_benchmark_task(task=None) -> None:
    global _active_benchmark_task
    with _benchmark_lock:
        if task is None or _active_benchmark_task is task:
            _active_benchmark_task = None


def _cancel_active_benchmark_task(main_loop: asyncio.AbstractEventLoop) -> bool:
    with _benchmark_lock:
        task = _active_benchmark_task
        if not task or task.done():
            return False

    def _cancel():
        try:
            if task and not task.done():
                task.cancel()
        except Exception as cancel_error:
            logger.warning(f"Failed to cancel active benchmark task: {cancel_error}")

    main_loop.call_soon_threadsafe(_cancel)
    return True


def _snapshot_active_processing_job() -> Dict[str, Any]:
    with _processing_job_lock:
        job_id = _active_processing_job.get("jobId") or ""
        future = _active_processing_job.get("future")
        started_at = int(_active_processing_job.get("startedAt") or 0)
        cancel_requested = bool(_active_processing_job.get("cancelRequested"))
        owner_client_id = (_active_processing_job.get("ownerClientId") or "").strip()
        owner_client_ip = (_active_processing_job.get("ownerClientIp") or "").strip()
        owner_username = (_active_processing_job.get("ownerUsername") or "").strip()
        owner_is_admin = bool(_active_processing_job.get("ownerIsAdmin"))
        owner_source = (_active_processing_job.get("ownerSource") or "").strip().lower()
        is_active = bool(job_id and future and not future.done())
        return {
            "jobId": job_id if is_active else "",
            "isActive": is_active,
            "startedAt": started_at if is_active else 0,
            "cancelRequested": cancel_requested if is_active else False,
            "ownerClientId": owner_client_id if is_active else "",
            "ownerClientIp": owner_client_ip if is_active else "",
            "ownerUsername": owner_username if is_active else "",
            "ownerIsAdmin": owner_is_admin if is_active else False,
            "ownerSource": owner_source if is_active else "",
        }


def _clear_active_processing_job_if_matches(job_id: str) -> None:
    with _processing_job_lock:
        if (_active_processing_job.get("jobId") or "") != job_id:
            return
        _active_processing_job.update({
            "jobId": "",
            "future": None,
            "startedAt": 0,
            "cancelRequested": False,
            "ownerClientId": "",
            "ownerClientIp": "",
            "ownerUsername": "",
            "ownerIsAdmin": False,
            "ownerSource": "",
        })


def _register_processing_future(
    job_id: str,
    future: concurrent.futures.Future,
    owner_client_id: str = "",
    owner_client_ip: str = "",
    owner_username: str = "",
    owner_is_admin: bool = False,
    owner_source: str = "",
) -> None:
    with _processing_job_lock:
        _active_processing_job.update({
            "jobId": job_id,
            "future": future,
            "startedAt": int(time.time()),
            "cancelRequested": False,
            "ownerClientId": (owner_client_id or "").strip(),
            "ownerClientIp": (owner_client_ip or "").strip(),
            "ownerUsername": (owner_username or "").strip(),
            "ownerIsAdmin": bool(owner_is_admin),
            "ownerSource": (owner_source or "").strip().lower(),
        })

    def _on_done(done_future: concurrent.futures.Future):
        cancelled = done_future.cancelled()
        _clear_active_processing_job_if_matches(job_id)
        if cancelled:
            set_processing_status("⛔ Processing cancelled. Server is ready for the next video.")
            reset_status_after_delay(4)

    future.add_done_callback(_on_done)


def _record_processing_duration(duration_seconds: float) -> None:
    duration = float(duration_seconds or 0)
    if duration <= 0:
        return
    with _processing_queue_lock:
        _processing_duration_history_seconds.append(duration)
        if len(_processing_duration_history_seconds) > _processing_duration_history_limit:
            del _processing_duration_history_seconds[:-_processing_duration_history_limit]


def _average_processing_duration_seconds() -> int:
    with _processing_queue_lock:
        values = list(_processing_duration_history_seconds)
    if not values:
        return 420
    return max(30, int(sum(values) / len(values)))


def _snapshot_processing_queue(requester_client_id: str = "", requester_client_ip: str = "") -> Dict[str, Any]:
    active_job = _snapshot_active_processing_job()
    requester_id = (requester_client_id or "").strip()
    requester_ip = (requester_client_ip or "").strip()
    with _processing_queue_lock:
        queue_copy = [
            {
                "requestId": item.get("requestId", ""),
                "ownerClientId": item.get("ownerClientId", ""),
                "ownerClientIp": item.get("ownerClientIp", ""),
                "ownerUsername": item.get("ownerUsername", ""),
                "queuedAt": int(item.get("queuedAt") or 0),
            }
            for item in _processing_request_queue
        ]

    waiting_count = len(queue_copy)
    active_in_flight = 1 if active_job.get("isActive") else 0
    requester_queue_index = -1
    if requester_id or requester_ip:
        for idx, item in enumerate(queue_copy):
            owner_id = (item.get("ownerClientId") or "").strip()
            owner_ip = (item.get("ownerClientIp") or "").strip()
            id_match = bool(requester_id and owner_id and owner_id == requester_id)
            ip_match = bool(requester_ip and owner_ip and owner_ip == requester_ip)
            if id_match or ip_match:
                requester_queue_index = idx
                break

    requester_queue_position = 0
    requester_jobs_ahead = 0
    active_owner_id = (active_job.get("ownerClientId") or "").strip()
    active_owner_ip = (active_job.get("ownerClientIp") or "").strip()
    active_id_match = bool(requester_id and active_owner_id and active_owner_id == requester_id)
    active_ip_match = bool(requester_ip and active_owner_ip and active_owner_ip == requester_ip)
    if active_in_flight and (active_id_match or active_ip_match):
        requester_queue_position = 1
        requester_jobs_ahead = 0
    elif requester_queue_index >= 0:
        requester_queue_position = requester_queue_index + 1 + active_in_flight
        requester_jobs_ahead = requester_queue_index + active_in_flight

    avg_seconds = _average_processing_duration_seconds()
    active_remaining_seconds = 0
    if active_in_flight:
        started_at = int(active_job.get("startedAt") or 0)
        if started_at > 0:
            elapsed = max(0, int(time.time()) - started_at)
            active_remaining_seconds = max(0, avg_seconds - elapsed)
        else:
            active_remaining_seconds = max(1, avg_seconds)

    benchmark_in_progress = False
    benchmark_eta_seconds = 0
    with _benchmark_lock:
        benchmark_in_progress = bool(_benchmark_in_progress)
        try:
            benchmark_eta_seconds = max(0, int(_benchmark_progress.get("etaSeconds") or 0))
        except Exception:
            benchmark_eta_seconds = 0
        benchmark_stage = str(_benchmark_progress.get("stage") or "idle")
        benchmark_pct = int(_benchmark_progress.get("progressPct") or 0)

    # If benchmark ETA is unknown but benchmark is running, keep a conservative floor.
    if benchmark_in_progress and benchmark_eta_seconds <= 0:
        benchmark_eta_seconds = 90

    estimated_wait_seconds = (waiting_count * avg_seconds) + active_remaining_seconds + benchmark_eta_seconds

    requester_wait_seconds = 0
    if requester_queue_position > 0:
        if requester_queue_position == 1:
            requester_wait_seconds = benchmark_eta_seconds
        elif requester_queue_index >= 0:
            requester_wait_seconds = (requester_queue_index * avg_seconds) + active_remaining_seconds + benchmark_eta_seconds

    queue_status_line = ""
    if waiting_count > 0:
        if requester_queue_position > 0:
            queue_status_line = (
                f"Queue active: {waiting_count} waiting | Your position: {requester_queue_position} "
                f"(~{_format_eta_seconds(requester_wait_seconds) or 'soon'})"
            )
        else:
            queue_status_line = (
                f"Queue active: {waiting_count} waiting "
                f"(~{_format_eta_seconds(estimated_wait_seconds) or 'soon'} total)"
            )

    return {
        "activeInFlight": active_in_flight,
        "waitingCount": waiting_count,
        "queueTotal": waiting_count + active_in_flight,
        "estimatedWaitSeconds": estimated_wait_seconds,
        "activeRemainingSeconds": active_remaining_seconds,
        "averageJobSeconds": avg_seconds,
        "benchmarkInProgress": benchmark_in_progress,
        "benchmarkEtaSeconds": benchmark_eta_seconds,
        "benchmarkStage": benchmark_stage,
        "benchmarkProgressPct": benchmark_pct,
        "requesterQueuePosition": requester_queue_position,
        "requesterJobsAhead": requester_jobs_ahead,
        "requesterEstimatedWaitSeconds": requester_wait_seconds,
        "queueStatusLine": queue_status_line,
    }


def _cancel_processing_job(job_id: Optional[str]) -> Dict[str, Any]:
    global _last_processing_cancellation_ts
    active_future = None
    active_job_id = ""
    with _processing_job_lock:
        active_job_id = _active_processing_job.get("jobId") or ""
        active_future = _active_processing_job.get("future")

        if not active_job_id or not active_future or active_future.done():
            return {"ok": False, "reason": "no_active_job", "jobId": ""}

        if job_id and job_id != active_job_id:
            return {"ok": False, "reason": "job_id_mismatch", "jobId": active_job_id}

        _active_processing_job["cancelRequested"] = True

    # call cancel outside the lock to avoid deadlock from done-callback lock reentry.
    cancelled = active_future.cancel()

    if not cancelled:
        set_processing_status("⛔ Cancellation requested. Stopping current processing...")
    _last_processing_cancellation_ts = time.time()
    return {
        "ok": True,
        "reason": "cancel_requested",
        "jobId": active_job_id,
        "cancelSignalAccepted": bool(cancelled),
    }


def _sanitize_client_id(raw_client_id: str) -> str:
    candidate = (raw_client_id or "").strip()
    if not candidate:
        return ""
    candidate = re.sub(r'[^A-Za-z0-9._-]', '', candidate)
    return candidate[:96]


def _can_requester_cancel_active_job(active_job_snapshot: Dict[str, Any], requester: Dict[str, Any]) -> bool:
    if not active_job_snapshot.get("isActive"):
        return False
    if requester.get("isAdmin"):
        return True
    owner_client_id = (active_job_snapshot.get("ownerClientId") or "").strip()
    owner_client_ip = (active_job_snapshot.get("ownerClientIp") or "").strip()
    requester_client_id = (requester.get("clientId") or "").strip()
    requester_client_ip = (requester.get("clientIp") or "").strip()
    id_match = bool(owner_client_id and requester_client_id and owner_client_id == requester_client_id)
    ip_match = bool(owner_client_ip and requester_client_ip and owner_client_ip == requester_client_ip)
    return id_match or ip_match


def run_async_loop(loop: asyncio.AbstractEventLoop):
    """Runs an asyncio event loop forever in a dedicated daemon thread."""
    asyncio.set_event_loop(loop)
    loop.run_forever()


def _log_scheduled_future_error(future, operation_name: str):
    """Logs unhandled exceptions from run_coroutine_threadsafe futures."""
    try:
        if future.cancelled():
            logger.debug(f"Scheduled async operation '{operation_name}' was cancelled.")
            return
        exc = future.exception()
        if exc:
            logger.error(f"Scheduled async operation '{operation_name}' failed: {exc}", exc_info=True)
    except Exception as callback_error:
        logger.error(f"Error while checking future for '{operation_name}': {callback_error}", exc_info=True)


def _schedule_processing_job(
    main_loop: asyncio.AbstractEventLoop,
    coroutine,
    operation_name: str,
    owner_client_id: str = "",
    owner_client_ip: str = "",
    owner_username: str = "",
    owner_is_admin: bool = False,
    owner_source: str = "web",
) -> tuple[Optional[str], Optional[concurrent.futures.Future], Optional[str]]:
    """
    Enqueues a processing coroutine into the global FIFO worker.
    Returns (job_id, future, error_message). Future is attached once execution starts.
    """
    global _processing_queue_worker_running

    if not coroutine:
        return None, None, "No processing coroutine provided."

    request_id = _new_processing_job_id()
    queued_job = {
        "requestId": request_id,
        "mainLoop": main_loop,
        "coroutine": coroutine,
        "operationName": operation_name,
        "ownerClientId": (owner_client_id or "").strip(),
        "ownerClientIp": (owner_client_ip or "").strip(),
        "ownerUsername": (owner_username or "").strip(),
        "ownerIsAdmin": bool(owner_is_admin),
        "ownerSource": (owner_source or "web").strip().lower(),
        "queuedAt": int(time.time()),
    }

    with _processing_queue_lock:
        _processing_request_queue.append(queued_job)

    def _queue_worker() -> None:
        global _processing_queue_worker_running
        while True:
            with _processing_queue_lock:
                has_waiting_jobs = bool(_processing_request_queue)
                if not has_waiting_jobs:
                    _processing_queue_worker_running = False
                    return

            with _benchmark_lock:
                benchmark_busy = bool(_benchmark_in_progress)
            if benchmark_busy:
                # Hold queued processing until benchmark fully completes.
                time.sleep(0.4)
                continue

            with _processing_queue_lock:
                next_job = _processing_request_queue.pop(0)

            started_at = time.time()
            job_loop = next_job.get("mainLoop")
            job_coro = next_job.get("coroutine")
            job_id = next_job.get("requestId") or _new_processing_job_id()
            op_name = next_job.get("operationName") or "queued_processing_job"
            future = asyncio.run_coroutine_threadsafe(job_coro, job_loop)

            _register_processing_future(
                job_id,
                future,
                owner_client_id=next_job.get("ownerClientId") or "",
                owner_client_ip=next_job.get("ownerClientIp") or "",
                owner_username=next_job.get("ownerUsername") or "",
                owner_is_admin=bool(next_job.get("ownerIsAdmin")),
                owner_source=next_job.get("ownerSource") or "web",
            )

            if time.time() - float(_last_processing_cancellation_ts or 0) <= 30:
                owner_name = (next_job.get("ownerUsername") or "requester").strip() or "requester"
                set_processing_status(f"Previous video cancelled. Starting next queued video for {owner_name}...")
            future.add_done_callback(lambda f, name=op_name: _log_scheduled_future_error(f, name))

            try:
                future.result()
            except concurrent.futures.CancelledError:
                logger.info(f"Queued processing job '{job_id}' cancelled.")
            except Exception as queue_job_error:
                logger.error(
                    f"Queued processing job '{job_id}' failed: {queue_job_error}",
                    exc_info=True,
                )
            finally:
                _record_processing_duration(time.time() - started_at)

    with _processing_queue_lock:
        should_start_worker = not _processing_queue_worker_running
        if should_start_worker:
            _processing_queue_worker_running = True

    if should_start_worker:
        threading.Thread(target=_queue_worker, daemon=True).start()

    return request_id, None, None


def _register_async_process(process: asyncio.subprocess.Process, label: str) -> None:
    if not process:
        return
    with _active_async_processes_lock:
        _active_async_processes[id(process)] = {
            "process": process,
            "label": label,
            "pid": process.pid,
            "registeredAt": int(time.time()),
        }


def _unregister_async_process(process: asyncio.subprocess.Process) -> None:
    if not process:
        return
    with _active_async_processes_lock:
        _active_async_processes.pop(id(process), None)


def _snapshot_async_processes() -> list:
    with _active_async_processes_lock:
        return list(_active_async_processes.values())


def _start_new_session_kwargs() -> Dict[str, Any]:
    # Put spawned subprocesses in independent process groups for reliable cancel semantics.
    return {"start_new_session": True} if os.name == "posix" else {}


def _is_pid_alive(pid: int) -> bool:
    if not pid or pid <= 0:
        return False
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False
    except Exception:
        return False


def _terminate_pid_tree_sync(pid: int, label: str) -> bool:
    if not pid or pid <= 0:
        return False

    try:
        if os.name == "posix":
            try:
                pgid = os.getpgid(pid)
                logger.debug(f"SIGTERM process group for '{label}' (pid={pid}, pgid={pgid})")
                os.killpg(pgid, signal.SIGTERM)
            except ProcessLookupError:
                return False
        else:
            logger.debug(f"SIGTERM process for '{label}' (pid={pid})")
            os.kill(pid, signal.SIGTERM)
    except ProcessLookupError:
        return False
    except Exception as term_error:
        logger.warning(f"Failed to SIGTERM '{label}' (pid={pid}): {term_error}")
        return False

    for _ in range(10):
        if not _is_pid_alive(pid):
            return True
        time.sleep(0.1)

    try:
        if os.name == "posix":
            try:
                pgid = os.getpgid(pid)
                logger.debug(f"SIGKILL process group for '{label}' (pid={pid}, pgid={pgid})")
                os.killpg(pgid, signal.SIGKILL)
            except ProcessLookupError:
                return True
        else:
            logger.debug(f"SIGKILL process for '{label}' (pid={pid})")
            os.kill(pid, signal.SIGKILL)
    except ProcessLookupError:
        return True
    except Exception as kill_error:
        logger.warning(f"Failed to SIGKILL '{label}' (pid={pid}): {kill_error}")
        return False

    for _ in range(10):
        if not _is_pid_alive(pid):
            return True
        time.sleep(0.1)

    return not _is_pid_alive(pid)


def _terminate_registered_async_processes_sync() -> int:
    snapshot = _snapshot_async_processes()
    if not snapshot:
        return 0

    terminated = 0
    for item in snapshot:
        process = item.get("process")
        pid = int(item.get("pid") or 0)
        label = item.get("label") or "subprocess"
        stopped = _terminate_pid_tree_sync(pid, label)
        if stopped:
            terminated += 1
        if stopped and process:
            _unregister_async_process(process)
    return terminated


def _list_child_pids(pid: int) -> list[int]:
    if not pid or pid <= 0:
        return []
    try:
        output = subprocess.check_output(["ps", "-o", "pid=", "--ppid", str(pid)], text=True)
        return [int(line.strip()) for line in output.splitlines() if line.strip().isdigit()]
    except Exception:
        return []


def _collect_descendant_pids(root_pid: int) -> list[int]:
    stack = [root_pid]
    descendants: list[int] = []
    seen: set[int] = set()
    while stack:
        current = stack.pop()
        if current in seen:
            continue
        seen.add(current)
        children = _list_child_pids(current)
        for child in children:
            if child not in seen:
                descendants.append(child)
                stack.append(child)
    return descendants


def _force_kill_pid_family_sync(root_pid: int, label: str) -> int:
    if not root_pid or root_pid <= 0:
        return 0

    killed = 0
    descendants = _collect_descendant_pids(root_pid)
    # Kill descendants first, then root.
    for pid in descendants:
        try:
            os.kill(pid, signal.SIGKILL)
            killed += 1
            logger.debug(f"Force-killed descendant process for '{label}' (pid={pid}, root={root_pid})")
        except Exception:
            pass

    try:
        os.kill(root_pid, signal.SIGKILL)
        killed += 1
        logger.debug(f"Force-killed root process for '{label}' (pid={root_pid})")
    except Exception:
        pass

    return killed


def _force_kill_registered_process_families_sync() -> int:
    snapshot = _snapshot_async_processes()
    killed = 0
    for item in snapshot:
        process = item.get("process")
        pid = int(item.get("pid") or 0)
        label = item.get("label") or "subprocess"
        if pid > 0:
            killed += _force_kill_pid_family_sync(pid, label)
        if process:
            _unregister_async_process(process)
    return killed


def _emergency_kill_registered_processes_sync() -> int:
    """Immediate best-effort kill for tracked subprocesses.
    This is used in cancel handler before any potentially blocking cancellation flows.
    """
    snapshot = _snapshot_async_processes()
    if not snapshot:
        return 0

    killed = 0
    for item in snapshot:
        process = item.get("process")
        pid = int(item.get("pid") or 0)
        label = item.get("label") or "subprocess"

        # Fast path: kill through process handle when available.
        try:
            if process and process.returncode is None:
                process.kill()
                killed += 1
                logger.debug(f"Emergency process.kill() for '{label}' (pid={pid})")
        except Exception as kill_handle_error:
            logger.warning(f"Emergency process.kill() failed for '{label}' (pid={pid}): {kill_handle_error}")

        # Fallback path: kill process group/root pid directly.
        try:
            if pid > 0:
                if os.name == "posix":
                    try:
                        pgid = os.getpgid(pid)
                        os.killpg(pgid, signal.SIGKILL)
                        logger.debug(f"Emergency SIGKILL process group for '{label}' (pid={pid}, pgid={pgid})")
                    except Exception:
                        os.kill(pid, signal.SIGKILL)
                        logger.debug(f"Emergency SIGKILL process for '{label}' (pid={pid})")
                else:
                    os.kill(pid, signal.SIGKILL)
                    logger.debug(f"Emergency SIGKILL process for '{label}' (pid={pid})")
        except Exception as direct_kill_error:
            logger.warning(f"Emergency direct kill failed for '{label}' (pid={pid}): {direct_kill_error}")

        if not _is_pid_alive(pid):
            if process:
                _unregister_async_process(process)
    return killed


async def _terminate_all_registered_async_processes() -> int:
    snapshot = _snapshot_async_processes()
    if not snapshot:
        return 0

    terminated = 0
    for item in snapshot:
        process = item.get("process")
        label = item.get("label") or "subprocess"
        if process:
            await _terminate_async_process(process, label)
            terminated += 1
    return terminated

def generate_preview_session_id():
    """Generates a unique preview session ID."""
    import uuid
    return str(uuid.uuid4())

def create_preview_session(video_path: str, original_filename: str = None) -> str:
    """Creates a new preview session and returns the session ID."""
    session_id = generate_preview_session_id()
    # If no original filename provided, try to extract from path
    if original_filename is None:
        original_filename = os.path.basename(video_path)
    with _preview_sessions_lock:
        _preview_sessions[session_id] = {
            'video_path': video_path,
            'original_filename': original_filename,
            'created_at': time.time(),
            'used': False  # Set to True when processing starts
        }
    logger.info(f"Created preview session {session_id} for {video_path} (original: {original_filename})")
    return session_id

def get_preview_session(session_id: str) -> dict:
    """Gets a preview session by ID."""
    with _preview_sessions_lock:
        return _preview_sessions.get(session_id)

def mark_preview_session_used(session_id: str):
    """Marks a preview session as used (processing started)."""
    with _preview_sessions_lock:
        if session_id in _preview_sessions:
            _preview_sessions[session_id]['used'] = True
            logger.info(f"Preview session {session_id} marked as used")

def remove_preview_session(session_id: str):
    """Removes a preview session."""
    with _preview_sessions_lock:
        if session_id in _preview_sessions:
            del _preview_sessions[session_id]
            logger.info(f"Removed preview session {session_id}")

def cleanup_abandoned_previews():
    """Cleans up preview sessions that have been abandoned (not used within timeout)."""
    current_time = time.time()
    sessions_to_remove = []
    
    with _preview_sessions_lock:
        for session_id, session_data in list(_preview_sessions.items()):
            age = current_time - session_data['created_at']
            if age > PREVIEW_CLEANUP_TIMEOUT_SECONDS and not session_data['used']:
                sessions_to_remove.append((session_id, session_data['video_path']))
    
    # Clean up outside the lock to avoid holding it too long
    for session_id, video_path in sessions_to_remove:
        try:
            if os.path.exists(video_path):
                os.remove(video_path)
                logger.info(f"Cleaned up abandoned preview file: {video_path}")
        except Exception as e:
            logger.error(f"Error cleaning up preview file {video_path}: {e}")
        remove_preview_session(session_id)
    
    if sessions_to_remove:
        logger.info(f"Cleaned up {len(sessions_to_remove)} abandoned preview sessions")

def start_preview_cleanup_scheduler():
    """Starts a background thread to periodically clean up abandoned previews."""
    def cleanup_loop():
        while True:
            time.sleep(PREVIEW_CLEANUP_INTERVAL_SECONDS)
            cleanup_abandoned_previews()
    
    cleanup_thread = threading.Thread(target=cleanup_loop, daemon=True)
    cleanup_thread.start()
    logger.info("Preview cleanup scheduler started")

def extract_video_frame(video_path: str, output_image_path: str, seek_time: float = 1.0) -> bool:
    """
    Extracts a single frame from a video using FFmpeg.
    
    Args:
        video_path: Path to the video file
        output_image_path: Path to save the extracted frame (JPEG)
        seek_time: Time in seconds to seek to (default 1 second)
    
    Returns:
        bool: True if successful, False otherwise
    """
    try:
        duration_cmd = [
            "ffprobe", "-v", "error",
            "-show_entries", "format=duration",
            "-of", "default=noprint_wrappers=1:nokey=1",
            video_path
        ]
        result = subprocess.run(duration_cmd, capture_output=True, text=True, timeout=15)
        
        if result.returncode == 0 and result.stdout.strip():
            try:
                duration = float(result.stdout.strip())
                # Seek to 10% of duration or 1 second, whichever is smaller
                seek_time = min(seek_time, duration * 0.1, duration - 0.1)
                seek_time = max(0, seek_time)
            except ValueError:
                seek_time = 0
        
        extract_cmd = [
            "ffmpeg", "-y",
            "-ss", str(seek_time),
            "-i", video_path,
            "-vframes", "1",
            "-q:v", "2",
            output_image_path
        ]
        
        result = subprocess.run(extract_cmd, capture_output=True, text=True, timeout=30)
        
        if result.returncode == 0 and os.path.exists(output_image_path):
            logger.info(f"Extracted frame from {video_path} at {seek_time:.2f}s")
            return True
        else:
            logger.error(f"FFmpeg frame extraction failed: {result.stderr}")
            return False
            
    except subprocess.TimeoutExpired:
        logger.error(f"Frame extraction timed out for {video_path}")
        return False
    except Exception as e:
        logger.error(f"Error extracting frame: {e}")
        return False

def resolve_uploaded_filename(upload_field, fallback_prefix: str = "uploaded_video") -> str:
    """Builds a filesystem-safe upload filename while preserving original names when available."""
    raw_name = (getattr(upload_field, "filename", "") or "").strip()
    filename = os.path.basename(raw_name).replace("\x00", "")

    # Some clients submit multipart files without filename metadata.
    if not filename:
        content_type = (getattr(upload_field, "type", "") or "").split(";", 1)[0].strip().lower()
        guessed_ext = mimetypes.guess_extension(content_type) if content_type else None
        if guessed_ext in (".jpe",):
            guessed_ext = ".jpg"
        if not guessed_ext:
            guessed_ext = ".mp4"
        filename = f"{fallback_prefix}_{int(time.time())}{guessed_ext}"

    return filename.replace("/", "_").replace("\\", "_")

def sanitize_chunk_upload_id(upload_id: str) -> str:
    """Allows only safe characters for chunk upload session IDs."""
    cleaned = re.sub(r'[^A-Za-z0-9_-]', '', (upload_id or '').strip())
    if 8 <= len(cleaned) <= 80:
        return cleaned
    return ""

def sanitize_filename_value(filename: str, fallback_prefix: str = "uploaded_video") -> str:
    """Sanitizes a raw filename string and preserves extension when possible."""
    safe_name = os.path.basename((filename or "").strip()).replace("\x00", "")
    safe_name = safe_name.replace("/", "_").replace("\\", "_")
    if not safe_name:
        safe_name = f"{fallback_prefix}_{int(time.time())}.mp4"
    return safe_name


def build_unique_input_path(filename: str, fallback_prefix: str = "uploaded_video") -> str:
    """Ensures INPUT_SUBDIRECTORY exists and returns a non-colliding path inside it."""
    os.makedirs(INPUT_SUBDIRECTORY, exist_ok=True)
    safe_name = sanitize_filename_value(filename, fallback_prefix=fallback_prefix)
    target_path = os.path.join(INPUT_SUBDIRECTORY, safe_name)
    if os.path.exists(target_path):
        stem, ext = os.path.splitext(safe_name)
        target_path = os.path.join(
            INPUT_SUBDIRECTORY,
            f"{stem}_{int(time.time())}_{uuid.uuid4().hex[:6]}{ext or '.mp4'}",
        )
    return target_path


class MultipartField:
    """Drop-in replacement for cgi.FieldStorage item with .value, .file, .filename, and .type."""

    def __init__(
        self,
        name: str,
        filename: Optional[str] = None,
        content_type: str = "",
        file_obj: Optional[Any] = None,
        value: Optional[str] = None,
    ):
        self.name = name
        self.filename = filename
        self.type = content_type
        self.file = file_obj
        self.value = value


class MultipartForm(dict):
    """Drop-in replacement for cgi.FieldStorage supporting `in form`, `form[key]`, and `getfirst`."""

    def getfirst(self, key: str, default: Optional[str] = None) -> Optional[str]:
        item = self.get(key)
        if item is None:
            return default
        return item.value if item.value is not None else default


def _parse_header_params(header_value: str) -> tuple[str, dict[str, str]]:
    """Stdlib replacement for deprecated cgi.parse_header using email.message.Message."""
    msg = _EmailMessage()
    msg["content-type"] = header_value or ""
    main_type = (msg.get_content_type() or "").lower()
    raw_params = msg.get_params(failobj=[]) or []
    params: dict[str, str] = {}
    for k, v in raw_params[1:]:
        params[str(k).lower()] = str(v)
    return main_type, params


def _parse_disposition_params(header_value: str) -> dict[str, str]:
    """Extracts Content-Disposition parameters (e.g., name, filename) via stdlib email parser."""
    msg = _EmailMessage()
    msg["content-disposition"] = header_value or ""
    raw_params = msg.get_params(failobj=[], header="content-disposition") or []
    return {str(k).lower(): str(v) for k, v in raw_params[1:]}


def _iter_multipart_parts(rfile, boundary: bytes, content_length: Optional[int], chunk_size: int = 256 * 1024):
    """
    Streams multipart/form-data parts without loading huge file uploads completely into memory.
    Yields (headers_msg, disp_params, raw_value_bytes_or_None, spooled_file_or_None).
    """
    marker_start = b"--" + boundary
    delim = b"\r\n--" + boundary
    lf_delim = b"\n--" + boundary
    remaining = int(content_length) if content_length is not None else None
    buf = bytearray()
    eof = False

    def _fill(min_bytes: int):
        nonlocal remaining, eof
        while not eof and len(buf) < min_bytes:
            to_read = chunk_size if remaining is None else min(chunk_size, remaining)
            if to_read <= 0:
                eof = True
                break
            chunk = rfile.read(to_read)
            if not chunk:
                eof = True
                break
            buf.extend(chunk)
            if remaining is not None:
                remaining -= len(chunk)

    # Consume preamble up to first boundary marker
    _fill(len(marker_start) + 4)
    start_idx = buf.find(marker_start)
    while start_idx == -1 and not eof:
        if len(buf) > len(marker_start):
            del buf[: len(buf) - len(marker_start)]
        _fill(len(buf) + chunk_size)
        start_idx = buf.find(marker_start)
    if start_idx == -1:
        return
    del buf[: start_idx + len(marker_start)]

    parser = _EmailBytesParser(policy=_email_default_policy)
    keep_tail = len(delim) + 2

    while True:
        _fill(4)
        if buf.startswith(b"--"):
            break
        if buf.startswith(b"\r\n"):
            del buf[:2]
        elif buf.startswith(b"\n"):
            del buf[:1]

        _fill(1024)
        hdr_end = buf.find(b"\r\n\r\n")
        sep_len = 4
        if hdr_end == -1:
            hdr_end = buf.find(b"\n\n")
            sep_len = 2
        while hdr_end == -1 and not eof:
            _fill(len(buf) + 4096)
            hdr_end = buf.find(b"\r\n\r\n")
            sep_len = 4
            if hdr_end == -1:
                hdr_end = buf.find(b"\n\n")
                sep_len = 2
            if len(buf) > 128 * 1024:
                return
        if hdr_end == -1:
            return

        header_bytes = bytes(buf[:hdr_end])
        del buf[: hdr_end + sep_len]
        headers_msg = parser.parsebytes(header_bytes)
        disp_params = _parse_disposition_params(headers_msg.get("Content-Disposition", ""))
        is_file_part = "filename" in disp_params

        out_file = tempfile.SpooledTemporaryFile(max_size=2 * 1024 * 1024) if is_file_part else None
        out_bytes = None if is_file_part else bytearray()

        while True:
            _fill(keep_tail + 16)
            d_idx = buf.find(delim)
            d_len = len(delim)
            if d_idx == -1:
                lf_idx = buf.find(lf_delim)
                if lf_idx != -1:
                    d_idx = lf_idx
                    d_len = len(lf_delim)
            if d_idx != -1:
                body_chunk = bytes(buf[:d_idx])
                if out_file is not None:
                    out_file.write(body_chunk)
                else:
                    out_bytes.extend(body_chunk)
                del buf[: d_idx + d_len]
                break
            if eof:
                if out_file is not None:
                    out_file.write(buf)
                else:
                    out_bytes.extend(buf)
                buf.clear()
                break
            flush_len = max(0, len(buf) - keep_tail)
            if flush_len > 0:
                if out_file is not None:
                    out_file.write(buf[:flush_len])
                else:
                    out_bytes.extend(buf[:flush_len])
                del buf[:flush_len]

        if out_file is not None:
            out_file.seek(0)
        yield headers_msg, disp_params, (bytes(out_bytes) if out_bytes is not None else None), out_file
        if eof and not buf:
            break


def persist_uploaded_field_to_input(upload_field, fallback_prefix: str = "uploaded_video") -> str:
    """Persists an uploaded MultipartField file payload to INPUT_SUBDIRECTORY and returns saved path."""
    filename = resolve_uploaded_filename(upload_field, fallback_prefix=fallback_prefix)
    target_path = build_unique_input_path(filename, fallback_prefix=fallback_prefix)

    if hasattr(upload_field.file, "seek"):
        upload_field.file.seek(0)
    with open(target_path, "wb") as output_file:
        shutil.copyfileobj(upload_field.file, output_file)
    return target_path


def parse_multipart_form(handler) -> tuple[Optional[MultipartForm], Optional[str]]:
    """Safely parses multipart/form-data requests without deprecated cgi, returning (form, error_message)."""
    content_type_header = handler.headers.get('Content-Type') or handler.headers.get('content-type') or ''
    ctype, pdict = _parse_header_params(content_type_header)
    boundary = (pdict.get('boundary') or '').strip()
    if ctype != 'multipart/form-data' or not boundary:
        return None, "Expected multipart/form-data payload with boundary."

    raw_len = handler.headers.get('Content-Length')
    try:
        content_length = int(raw_len) if raw_len is not None else None
    except ValueError:
        return None, "Invalid Content-Length header."

    form = MultipartForm()
    for headers_msg, disp_params, raw_val, file_obj in _iter_multipart_parts(
        handler.rfile,
        boundary.encode('latin-1', errors='ignore'),
        content_length,
    ):
        field_name = disp_params.get('name', '')
        if not field_name:
            if file_obj is not None:
                file_obj.close()
            continue

        filename = disp_params.get('filename')
        part_ctype = (headers_msg.get_content_type() or 'text/plain').lower()

        if file_obj is not None:
            file_obj.seek(0, os.SEEK_END)
            file_size = file_obj.tell()
            file_obj.seek(0)
            # Empty <input type="file"> submissions have filename="" and 0 bytes
            if filename == "" and file_size == 0:
                file_obj.close()
                if field_name not in form:
                    form[field_name] = MultipartField(name=field_name, filename="", content_type=part_ctype, file_obj=None, value="")
                continue
            form[field_name] = MultipartField(
                name=field_name,
                filename=filename,
                content_type=part_ctype,
                file_obj=file_obj,
                value=None,
            )
        else:
            charset = headers_msg.get_content_charset() or 'utf-8'
            decoded = (raw_val or b"").decode(charset, errors='replace')
            form[field_name] = MultipartField(
                name=field_name,
                filename=None,
                content_type=part_ctype,
                file_obj=None,
                value=decoded,
            )

    return form, None

def invalidate_token(token: str):
    """Adds a token to the invalidated list."""
    with _token_invalidation_lock:
        _invalidated_tokens.add(token)
        logger.info(f"Token invalidated: {token[:10]}...")

def clear_all_sessions():
    """Simulates logging out all admins by invalidating all current and future tokens
    until a new master key is generated or some other persistent store is used.
    For this example, we'll effectively invalidate all current tokens.
    In a true production app, this would involve more sophisticated session management (e.g., refreshing JWT secret or using a blacklist in a DB).
    For now, we'll just log and let session timeout handle cleanup.
    """
    logger.warning("MASTER ADMIN COMMAND: All admin sessions are being invalidated!")
    global JWT_SECRET_KEY
    # Rotate the key to invalidate all existing tokens that were signed with the old key
    JWT_SECRET_KEY = os.urandom(32).hex() 
    logger.info("JWT Secret Key rotated. All old tokens are now invalid.")
    # Also clear the in-memory invalidated tokens set, as they refer to old keys
    with _token_invalidation_lock:
        _invalidated_tokens.clear()


_inline_progress_active = False
_inline_guard_tls = threading.local()
_status_update_counter = 0


def _clear_inline_progress_line():
    """Clears an active in-place terminal Progress line before normal log output prints."""
    global _inline_progress_active
    with _status_lock:
        if not _inline_progress_active:
            return
        _inline_progress_active = False
        try:
            sys.stdout.write("\r\033[K")
            sys.stdout.flush()
        except Exception:
            pass


class _InlineProgressLogGuard(logging.Filter):
    """Ensures any log record breaks/clears an active in-place Progress line before printing."""

    def filter(self, record):
        if getattr(_inline_guard_tls, "active", False):
            return True
        if record.levelno >= logging.getLogger().getEffectiveLevel():
            _inline_guard_tls.active = True
            try:
                _clear_inline_progress_line()
            finally:
                _inline_guard_tls.active = False
        return True


def _install_inline_progress_log_guard():
    guard = _InlineProgressLogGuard()
    root_logger = logging.getLogger()
    for handler in root_logger.handlers:
        if not any(isinstance(f, _InlineProgressLogGuard) for f in getattr(handler, "filters", [])):
            handler.addFilter(guard)


_install_inline_progress_log_guard()


def set_processing_status(message: Union[str, None]):
    """Sets the global processing status message."""
    global _current_processing_status, _status_update_counter, _inline_progress_active
    with _status_lock:
        if message == _current_processing_status:
            return
        _current_processing_status = message
        _status_update_counter += 1
        is_dynamic = bool(
            message and (
                message.startswith("Processing:") or
                message.startswith("Tracking ") or
                message.startswith("Rendering ") or
                message.startswith("Pass 1/2 ") or
                message.startswith("Downloading:") or
                message.startswith("Transcoding ") or
                message.startswith("Merging") or
                message.startswith("Finalizing") or
                message.startswith("Post-processing:") or
                message.startswith("Uploading:") or
                message.startswith("📊 Benchmark")
            )
        )
        if is_dynamic:
            _inline_progress_active = True
            sys.stdout.write(f"\r\033[K\033[1;36mProgress:\033[0m {message}")
            sys.stdout.flush()
            return
        had_inline = _inline_progress_active
        _inline_progress_active = False
    
    if message:
        if had_inline:
            sys.stdout.write("\r\033[K")
            sys.stdout.flush()
        logger.info(f"Global Status Update: {message}")
    elif had_inline:
        sys.stdout.write("\r\033[K")
        sys.stdout.flush()

def _status_indicates_processing_complete(status_message: str) -> bool:
    """Returns True when status indicates a processing success path finished."""
    if not status_message:
        return False

    normalized = status_message.lower()
    completion_markers = (
        "object tracking and github pages update complete",
        "object tracking complete! output saved locally"
    )
    return any(marker in normalized for marker in completion_markers)


def _format_eta_seconds(eta_seconds: Optional[int]) -> str:
    """Formats ETA seconds into a compact human-readable string."""
    if eta_seconds is None:
        return ""
    try:
        total = max(0, int(eta_seconds))
    except Exception:
        return ""

    minutes, seconds = divmod(total, 60)
    hours, minutes = divmod(minutes, 60)
    if hours > 0:
        return f"{hours}h {minutes}m {seconds}s"
    if minutes > 0:
        return f"{minutes}m {seconds}s"
    return f"{seconds}s"

def get_status_payload(requester: Optional[Dict[str, Any]] = None) -> dict:
    """Builds a consistent status payload for REST and SSE consumers."""
    with _status_lock:
        status_message = _current_processing_status
        status_counter = _status_update_counter

    active_job = _snapshot_active_processing_job()
    requester_info = requester or {}
    queue_snapshot = _snapshot_processing_queue(
        requester_client_id=requester_info.get("clientId", ""),
        requester_client_ip=requester_info.get("clientIp", ""),
    )
    with _benchmark_lock:
        benchmark_progress = dict(_benchmark_progress)
        benchmark_in_progress = bool(_benchmark_in_progress)

    is_processing_complete = _status_indicates_processing_complete(status_message if status_message is not None else "")

    benchmark_one_line = ""
    if benchmark_in_progress:
        benchmark_one_line = (
            f"Benchmark {benchmark_progress.get('progressPct', 0)}% | "
            f"Stage: {benchmark_progress.get('stage', 'running')}"
        )
        detail = (benchmark_progress.get("detail") or "").strip()
        if detail:
            benchmark_one_line += f" | {detail}"
        eta_text = _format_eta_seconds(benchmark_progress.get("etaSeconds"))
        if eta_text:
            benchmark_one_line += f" | ETA: {eta_text}"

    return {
        "status": status_message if status_message is not None else "",
        "statusCounter": status_counter,
        "processingComplete": is_processing_complete,
        "galleryRefreshSuggested": is_processing_complete,
        "processingActive": active_job.get("isActive", False),
        "activeProcessingJobId": active_job.get("jobId", ""),
        "cancelRequested": active_job.get("cancelRequested", False),
        "processingStartedAt": active_job.get("startedAt", 0),
        "canCancelActiveJob": _can_requester_cancel_active_job(active_job, requester_info),
        "frameRestrictionEnabled": FRAME_RESTRICTION_ENABLED,
        "frameRestrictionValue": FRAME_RESTRICTION_VALUE,
        "benchmarkingEnabled": is_benchmarking_enabled(),
        "benchmarkInProgress": benchmark_in_progress,
        "benchmarkProgress": benchmark_progress,
        "benchmarkStatusLine": benchmark_one_line,
        "queueWaitingCount": queue_snapshot.get("waitingCount", 0),
        "queueTotalCount": queue_snapshot.get("queueTotal", 0),
        "queueEstimatedWaitSeconds": queue_snapshot.get("estimatedWaitSeconds", 0),
        "queueStatusLine": queue_snapshot.get("queueStatusLine", ""),
        "requesterQueuePosition": queue_snapshot.get("requesterQueuePosition", 0),
        "requesterJobsAhead": queue_snapshot.get("requesterJobsAhead", 0),
        "requesterEstimatedWaitSeconds": queue_snapshot.get("requesterEstimatedWaitSeconds", 0),
    }

def reset_status_after_delay(delay_seconds: int = 5):
    """Schedules a task to reset the status to None after a delay, ONLY if no new status has been set."""
    logger.info(f"Scheduling status reset to 'None' (hide) in {delay_seconds} seconds.")
    
    with _status_lock:
        current_counter = _status_update_counter
    
    def delayed_reset():
        global _current_processing_status, _status_update_counter, _inline_progress_active
        job_active = bool(_snapshot_active_processing_job().get("isActive"))
        did_reset = False
        had_inline = False
        with _status_lock:
            # Only reset if the status hasn't been updated since we started the timer and no job is running.
            if (not job_active) and _status_update_counter == current_counter:
                _current_processing_status = None
                _status_update_counter += 1
                had_inline = bool(_inline_progress_active)
                _inline_progress_active = False
                if had_inline:
                    try:
                        sys.stdout.write("\r\033[K")
                        sys.stdout.flush()
                    except Exception:
                        pass
                did_reset = True

        if did_reset:
            logger.info("Global Status Reset to None.")
        else:
            logger.info("Global Status Reset cancelled: new status was set in the meantime.")

    timer = threading.Timer(delay_seconds, delayed_reset)
    timer.daemon = True
    timer.start()


def _default_uptime_data() -> dict:
    return {
        "version": 1,
        "currentStatus": "off",
        "lastHeartbeatTs": 0,
        "updatedAt": 0,
        "events": [],
        "sessions": [],
        "powerData": _default_power_data(),
    }


def _default_power_data() -> dict:
    return {
        "version": 1,
        "currentStatus": "unknown",
        "updatedAt": 0,
        "lastChangedAt": 0,
        "events": [],
        "sessions": [],
        "samples": [],
        "latest": {
            "source": "unknown",
            "acOnline": None,
            "batteryStatus": "unknown",
            "batteryPercent": None,
            "voltageNowUv": None,
            "currentNowUa": None,
            "updatedAt": 0,
        },
    }


def _sanitize_uptime_status(status: Any) -> str:
    s = str(status or '').strip().lower()
    return 'on' if s in ('on', 'connected', 'live') else 'off'


def _read_text_file(path: str) -> str:
    try:
        with open(path, 'r', encoding='utf-8') as handle:
            return handle.read().strip()
    except Exception:
        return ""


def _parse_int_value(value: str) -> Optional[int]:
    try:
        return int(str(value or '').strip())
    except Exception:
        return None


def _read_power_telemetry_snapshot() -> dict:
    snapshot = {
        "source": "sysfs",
        "acOnline": None,
        "batteryStatus": "unknown",
        "batteryPercent": None,
        "voltageNowUv": None,
        "currentNowUa": None,
        "updatedAt": float(time.time()),
    }

    import subprocess

    supply_root = '/sys/class/power_supply'
    try:
        entries = [name for name in os.listdir(supply_root) if os.path.isdir(os.path.join(supply_root, name))]
        ac_candidates = []
        for entry in entries:
            entry_path = os.path.join(supply_root, entry)
            entry_type = _read_text_file(os.path.join(entry_path, 'type')).lower()
            if entry_type in {'mains', 'usb'}:
                ac_candidates.append(entry_path)

        snapshot["acOnline"] = False
        for ac_path in ac_candidates:
            online_value = _parse_int_value(_read_text_file(os.path.join(ac_path, 'online')))
            if online_value == 1:
                snapshot["acOnline"] = True
                break
    except Exception:
        pass

    try:
        upower_output = subprocess.check_output(['upower', '-i', '/org/freedesktop/UPower/devices/battery_BAT0'], text=True, timeout=2)
        upower_data = {}
        for line in upower_output.split('\n'):
            line = line.strip()
            if ':' in line:
                k, v = line.split(':', 1)
                upower_data[k.strip()] = v.strip()

        if 'state' in upower_data:
            snapshot["batteryStatus"] = upower_data['state']
        if 'percentage' in upower_data:
            try: snapshot["batteryPercent"] = float(upower_data['percentage'].replace('%', ''))
            except ValueError: pass
        if 'voltage' in upower_data:
            try: snapshot["voltageNowUv"] = int(float(upower_data['voltage'].replace('V', '')) * 1000000)
            except ValueError: pass
        if 'energy-rate' in upower_data:
            try: 
                watts = float(upower_data['energy-rate'].replace('W', ''))
                if snapshot.get("voltageNowUv"):
                    amps = watts / (snapshot["voltageNowUv"] / 1000000)
                    snapshot["currentNowUa"] = int(amps * 1000000)
            except ValueError: pass
        if 'energy-full' in upower_data:
            try: snapshot["energyFullUwh"] = int(float(upower_data['energy-full'].replace('Wh', '')) * 1000000)
            except ValueError: pass
        if 'energy-full-design' in upower_data:
            try: snapshot["energyFullDesignUwh"] = int(float(upower_data['energy-full-design'].replace('Wh', '')) * 1000000)
            except ValueError: pass
        if 'capacity' in upower_data:
            try: snapshot["batteryHealthPct"] = float(upower_data['capacity'].replace('%', ''))
            except ValueError: pass
        if 'temperature' in upower_data:
            try: snapshot["batteryTempC"] = float(upower_data['temperature'].replace('degrees C', '').strip())
            except ValueError: pass
        snapshot["source"] = 'upower'
        
        if snapshot.get("batteryStatus") in ['charging', 'fully-charged']:
            snapshot["acOnline"] = True
            
    except Exception as e:
        logger.warning(f"upower parsing failed: {e}")
        pass

    try:
        sensors_output = subprocess.check_output(['sensors'], text=True, timeout=2)
        for line in sensors_output.split('\n'):
            line = line.strip()
            if line.startswith('CPU:') and '°C' in line and not snapshot.get('cpuTempC'):
                val = line.split(':')[1].split('°C')[0].strip().replace('+', '')
                try: snapshot["cpuTempC"] = float(val)
                except ValueError: pass
            elif line.startswith('GPU:') and '°C' in line and not snapshot.get('gpuTempC'):
                val = line.split(':')[1].split('°C')[0].strip().replace('+', '')
                try: snapshot["gpuTempC"] = float(val)
                except ValueError: pass
    except Exception as e:
        pass

    if snapshot["acOnline"] is None and snapshot["batteryStatus"] == 'unknown' and snapshot["batteryPercent"] is None:
        snapshot["source"] = 'unavailable'

    return snapshot


def _rebuild_uptime_sessions_from_events_locked(now_ts: Optional[int] = None) -> None:
    now_value = float(now_ts if now_ts is not None else time.time())
    events = _uptime_data.get("events", [])
    sessions = []
    active_session = None

    for event in events:
        if not isinstance(event, dict):
            continue
        status = _sanitize_uptime_status(event.get("status"))
        ts = float(event.get("ts", 0) or 0)
        reason = str(event.get("reason", "") or "")

        if status == "on":
            if active_session is None:
                active_session = {"startTs": ts, "endTs": None, "startReason": reason}
            else:
                # Back-to-back ON events can happen after reconnect/recovery; keep earliest open start.
                if ts < float(active_session.get("startTs", ts)):
                    active_session["startTs"] = ts
                if reason and not active_session.get("startReason"):
                    active_session["startReason"] = reason
        else:
            if active_session is not None:
                active_session["endTs"] = ts
                active_session["endReason"] = reason
                sessions.append(active_session)
                active_session = None

    if active_session is not None:
        sessions.append(active_session)

    _uptime_data["sessions"] = sessions
    _uptime_data["lastHeartbeatTs"] = float(_uptime_data.get("lastHeartbeatTs", now_value) or now_value)
    _uptime_data["updatedAt"] = float(_uptime_data.get("updatedAt", now_value) or now_value)


def _rebuild_power_sessions_from_events_locked(now_ts: Optional[int] = None) -> None:
    now_value = float(now_ts if now_ts is not None else time.time())
    power_data = _uptime_data.setdefault("powerData", _default_power_data())
    events = power_data.get("events", [])
    sessions = []
    active_session = None

    for event in events:
        if not isinstance(event, dict):
            continue
        status = _sanitize_uptime_status(event.get("status"))
        ts = float(event.get("ts", 0) or 0)
        reason = str(event.get("reason", "") or "")

        if status == "on":
            if active_session is None:
                active_session = {"startTs": ts, "endTs": None, "startReason": reason}
        else:
            if active_session is not None:
                active_session["endTs"] = ts
                active_session["endReason"] = reason
                sessions.append(active_session)
                active_session = None

    if active_session is not None:
        sessions.append(active_session)

    power_data["sessions"] = sessions
    power_data["updatedAt"] = float(power_data.get("updatedAt", now_value) or now_value)


def _repair_power_data_locked(now_ts: Optional[int] = None) -> None:
    now_value = float(now_ts if now_ts is not None else time.time())
    power_data = _uptime_data.setdefault("powerData", _default_power_data())

    raw_events = power_data.get("events", [])
    cleaned_events = []
    if isinstance(raw_events, list):
        for item in raw_events:
            if not isinstance(item, dict):
                continue
            try:
                ts = float(item.get("ts", 0) or 0)
            except Exception:
                continue
            if ts <= 0:
                continue
            cleaned_events.append({
                "ts": ts,
                "status": _sanitize_uptime_status(item.get("status")),
                "reason": str(item.get("reason", "") or "")
            })

    cleaned_events.sort(key=lambda e: e["ts"])
    power_data["events"] = cleaned_events
    power_data["version"] = 1

    if cleaned_events:
        power_data["currentStatus"] = cleaned_events[-1]["status"]
        power_data["lastChangedAt"] = cleaned_events[-1]["ts"]
        power_data["updatedAt"] = cleaned_events[-1]["ts"]
    else:
        power_data["currentStatus"] = "unknown"
        power_data["updatedAt"] = now_value

    raw_samples = power_data.get("samples", [])
    cleaned_samples = []
    if isinstance(raw_samples, list):
        for item in raw_samples:
            if not isinstance(item, dict):
                continue
            try:
                ts = float(item.get("ts", 0) or 0)
            except Exception:
                continue
            if ts <= 0:
                continue
            cleaned_samples.append({
                "ts": ts,
                "acOnline": item.get("acOnline", None),
                "batteryStatus": str(item.get("batteryStatus", "") or "unknown"),
                "batteryPercent": item.get("batteryPercent", None),
                "voltageNowUv": item.get("voltageNowUv", None),
                "currentNowUa": item.get("currentNowUa", None),
            })

    cleaned_samples.sort(key=lambda e: e["ts"])
    if len(cleaned_samples) > POWER_TELEMETRY_MAX_SAMPLES:
        cleaned_samples = cleaned_samples[-POWER_TELEMETRY_MAX_SAMPLES:]
    power_data["samples"] = cleaned_samples

    latest = power_data.get("latest", {})
    if not isinstance(latest, dict):
        latest = {}
    latest.setdefault("source", "unknown")
    latest.setdefault("updatedAt", now_value)
    latest.setdefault("acOnline", None)
    latest.setdefault("batteryStatus", "unknown")
    latest.setdefault("batteryPercent", None)
    latest.setdefault("voltageNowUv", None)
    latest.setdefault("currentNowUa", None)
    power_data["latest"] = latest

    _rebuild_power_sessions_from_events_locked(now_ts=now_value)


def _append_power_event_locked(status: str, reason: str, event_ts: Optional[int] = None) -> None:
    power_data = _uptime_data.setdefault("powerData", _default_power_data())
    ts = float(event_ts if event_ts is not None else time.time())
    normalized_status = _sanitize_uptime_status(status)
    power_data.setdefault("events", []).append({"ts": ts, "status": normalized_status, "reason": reason})
    power_data["currentStatus"] = normalized_status
    power_data["lastChangedAt"] = ts
    power_data["updatedAt"] = ts


def _append_power_sample_locked(snapshot: dict) -> None:
    power_data = _uptime_data.setdefault("powerData", _default_power_data())
    samples = power_data.setdefault("samples", [])
    ts = float(snapshot.get("updatedAt") or time.time())
    sample = {
        "ts": ts,
        "acOnline": snapshot.get("acOnline", None),
        "batteryStatus": str(snapshot.get("batteryStatus") or "unknown"),
        "batteryPercent": snapshot.get("batteryPercent", None),
        "voltageNowUv": snapshot.get("voltageNowUv", None),
        "currentNowUa": snapshot.get("currentNowUa", None),
        "energyFullUwh": snapshot.get("energyFullUwh", None),
        "energyFullDesignUwh": snapshot.get("energyFullDesignUwh", None),
        "batteryHealthPct": snapshot.get("batteryHealthPct", None),
        "batteryTempC": snapshot.get("batteryTempC", None),
        "cpuTempC": snapshot.get("cpuTempC", None),
        "gpuTempC": snapshot.get("gpuTempC", None),
    }

    if samples:
        last_sample = samples[-1]
        if isinstance(last_sample, dict) and last_sample.get("acOnline") == sample["acOnline"] and last_sample.get("batteryPercent") == sample["batteryPercent"] and last_sample.get("voltageNowUv") == sample["voltageNowUv"] and last_sample.get("currentNowUa") == sample["currentNowUa"] and last_sample.get("batteryStatus") == sample["batteryStatus"] and last_sample.get("cpuTempC") == sample["cpuTempC"] and last_sample.get("gpuTempC") == sample["gpuTempC"]:
            power_data["latest"] = {
                "source": snapshot.get("source", "unknown"),
                **sample,
                "updatedAt": ts,
            }
            return

    samples.append(sample)
    if len(samples) > POWER_TELEMETRY_MAX_SAMPLES:
        del samples[:-POWER_TELEMETRY_MAX_SAMPLES]

    power_data["latest"] = {
        "source": snapshot.get("source", "unknown"),
        **sample,
        "updatedAt": ts,
    }


def _update_power_telemetry_locked(now_ts: Optional[int] = None) -> None:
    now_value = float(now_ts if now_ts is not None else time.time())
    snapshot = _read_power_telemetry_snapshot()
    snapshot["updatedAt"] = now_value

    power_data = _uptime_data.setdefault("powerData", _default_power_data())
    previous_status = str(power_data.get("currentStatus") or "unknown").lower()
    previous_online = None
    latest = power_data.get("latest", {}) if isinstance(power_data.get("latest"), dict) else {}
    if latest:
        previous_online = latest.get("acOnline")

    _append_power_sample_locked(snapshot)

    ac_online = snapshot.get("acOnline")
    if ac_online is not None:
        normalized_status = "on" if bool(ac_online) else "off"
        if previous_status == "unknown":
            _append_power_event_locked(normalized_status, "power_monitor_start", event_ts=now_value)
        elif previous_status != normalized_status:
            _append_power_event_locked(normalized_status, "power_ac_online" if ac_online else "power_ac_offline", event_ts=now_value)

    _repair_power_data_locked(now_ts=now_value)


def _repair_uptime_data_locked(now_ts: Optional[int] = None) -> None:
    now_value = float(now_ts if now_ts is not None else time.time())

    raw_events = _uptime_data.get("events", [])
    cleaned_events = []
    if isinstance(raw_events, list):
        for item in raw_events:
            if not isinstance(item, dict):
                continue
            ts_raw = item.get("ts", 0)
            try:
                ts = float(ts_raw or 0)
            except Exception:
                continue
            if ts <= 0:
                continue
            cleaned_events.append({
                "ts": ts,
                "status": _sanitize_uptime_status(item.get("status")),
                "reason": str(item.get("reason", "") or "")
            })

    cleaned_events.sort(key=lambda e: e["ts"])

    # Keep all event transitions (no dedupe) so rapid restart tests remain visible and truthful.
    _uptime_data["events"] = cleaned_events
    _uptime_data["version"] = 1

    if cleaned_events:
        _uptime_data["currentStatus"] = cleaned_events[-1]["status"]
        _uptime_data["updatedAt"] = cleaned_events[-1]["ts"]
    else:
        _uptime_data["currentStatus"] = "off"
        _uptime_data["updatedAt"] = now_value

    _uptime_data["lastHeartbeatTs"] = float(_uptime_data.get("lastHeartbeatTs", now_value) or now_value)
    _rebuild_uptime_sessions_from_events_locked(now_ts=now_value)


def _safe_uptime_snapshot_locked() -> dict:
    return json.loads(json.dumps(_uptime_data, ensure_ascii=False))


def _save_uptime_data_locked() -> None:
    try:
        with open(UPTIME_DATA_FILE, 'w', encoding='utf-8') as f:
            json.dump(_uptime_data, f, indent=2, ensure_ascii=False)
    except Exception as e:
        logger.error(f"Error saving {UPTIME_DATA_FILE}: {e}")


def _close_open_sessions_locked(end_ts: int, end_reason: str) -> None:
    sessions = _uptime_data.get("sessions", [])
    for session in reversed(sessions):
        if session.get("endTs") is None:
            session["endTs"] = float(end_ts)
            session["endReason"] = end_reason
            break


def _event_exists_near_locked(status: str, event_ts: float, tolerance_seconds: float = UPTIME_EVENT_DEDUPE_TOLERANCE_SECONDS) -> bool:
    target_status = _sanitize_uptime_status(status)
    ts_value = float(event_ts or 0)
    if ts_value <= 0:
        return False

    events = _uptime_data.get("events", [])
    if not isinstance(events, list) or not events:
        return False

    for event in reversed(events):
        if not isinstance(event, dict):
            continue
        existing_status = _sanitize_uptime_status(event.get("status"))
        if existing_status != target_status:
            continue
        try:
            existing_ts = float(event.get("ts", 0) or 0)
        except Exception:
            continue
        if abs(existing_ts - ts_value) <= float(tolerance_seconds):
            return True
    return False


def _append_uptime_event_if_missing_locked(status: str, reason: str, event_ts: Optional[int] = None) -> bool:
    ts_value = float(event_ts if event_ts is not None else time.time())
    if _event_exists_near_locked(status=status, event_ts=ts_value):
        return False
    _append_uptime_event_locked(status=status, reason=reason, event_ts=ts_value)
    return True


def _infer_unrecorded_offline_gap_locked(startup_ts: float) -> None:
    """If previous run was marked ON but process restarted, infer OFF start from last heartbeat.
    This preserves true overnight downtime gaps instead of collapsing OFF at restart time.
    """
    if _sanitize_uptime_status(_uptime_data.get("currentStatus")) != "on":
        return

    events = _uptime_data.get("events", [])
    if isinstance(events, list) and events:
        last_event = events[-1]
        if isinstance(last_event, dict) and _sanitize_uptime_status(last_event.get("status")) == "off":
            return

    last_seen_candidates = []
    for value in (
        _uptime_data.get("lastHeartbeatTs", 0),
        _uptime_data.get("updatedAt", 0),
    ):
        try:
            parsed = float(value or 0)
            if parsed > 0:
                last_seen_candidates.append(parsed)
        except Exception:
            pass

    if isinstance(events, list) and events:
        try:
            last_event_ts = float((events[-1] or {}).get("ts", 0) or 0)
            if last_event_ts > 0:
                last_seen_candidates.append(last_event_ts)
        except Exception:
            pass

    if not last_seen_candidates:
        return

    last_seen_ts = max(last_seen_candidates)
    infer_after = last_seen_ts + (UPTIME_HEARTBEAT_INTERVAL_SECONDS * UPTIME_OFFLINE_INFER_MULTIPLIER)
    inferred_off_ts = min(float(startup_ts), max(last_seen_ts, infer_after))

    if inferred_off_ts >= float(startup_ts):
        inferred_off_ts = max(last_seen_ts, float(startup_ts) - 0.001)

    _append_uptime_event_if_missing_locked(
        status="off",
        reason="inferred_offline_gap",
        event_ts=inferred_off_ts,
    )


def _append_uptime_event_locked(status: str, reason: str, event_ts: Optional[int] = None) -> None:
    ts = float(event_ts if event_ts is not None else time.time())
    status = _sanitize_uptime_status(status)
    events = _uptime_data.setdefault("events", [])
    sessions = _uptime_data.setdefault("sessions", [])

    events.append({"ts": ts, "status": status, "reason": reason})
    if len(events) > UPTIME_MAX_EVENTS:
        del events[:-UPTIME_MAX_EVENTS]

    if status == "on":
        sessions.append({"startTs": ts, "endTs": None, "startReason": reason})
    elif status == "off":
        _close_open_sessions_locked(ts, reason)

    _uptime_data["currentStatus"] = status
    _uptime_data["updatedAt"] = ts
    _uptime_data["lastHeartbeatTs"] = ts


def _write_uptime_event(status: str, reason: str, event_ts: Optional[int] = None) -> None:
    with _uptime_data_lock:
        _append_uptime_event_if_missing_locked(status=status, reason=reason, event_ts=event_ts)
        _repair_uptime_data_locked()
        _save_uptime_data_locked()


def _touch_uptime_heartbeat() -> None:
    with _uptime_data_lock:
        now_ts = float(time.time())
        # Self-heal stale OFF state while process is alive (prevents lingering red timeline after recovery).
        if _sanitize_uptime_status(_uptime_data.get("currentStatus")) != "on":
            _append_uptime_event_locked(status="on", reason="heartbeat_recover", event_ts=now_ts)

        _uptime_data["lastHeartbeatTs"] = now_ts
        _uptime_data["updatedAt"] = now_ts
        _update_power_telemetry_locked(now_ts=now_ts)
        _repair_uptime_data_locked(now_ts=now_ts)
        _save_uptime_data_locked()


def _run_uptime_monitor() -> None:
    logger.info("Uptime monitor thread started")
    while not _uptime_monitor_stop_event.wait(UPTIME_HEARTBEAT_INTERVAL_SECONDS):
        _touch_uptime_heartbeat()
    logger.info("Uptime monitor thread stopped")


def start_uptime_monitor() -> None:
    global _uptime_monitor_thread
    if _uptime_monitor_thread and _uptime_monitor_thread.is_alive():
        return
    _uptime_monitor_stop_event.clear()
    _uptime_monitor_thread = threading.Thread(target=_run_uptime_monitor, daemon=True)
    _uptime_monitor_thread.start()


def stop_uptime_monitor() -> None:
    _uptime_monitor_stop_event.set()


def load_uptime_data() -> None:
    global _uptime_data
    loaded = _default_uptime_data()

    if os.path.exists(UPTIME_DATA_FILE):
        try:
            with open(UPTIME_DATA_FILE, 'r', encoding='utf-8') as f:
                parsed = json.load(f)
            if isinstance(parsed, dict):
                loaded["events"] = parsed.get("events", []) if isinstance(parsed.get("events"), list) else []
                loaded["sessions"] = parsed.get("sessions", []) if isinstance(parsed.get("sessions"), list) else []
                loaded["currentStatus"] = str(parsed.get("currentStatus", "off") or "off")
                loaded["lastHeartbeatTs"] = float(parsed.get("lastHeartbeatTs", 0) or 0)
                loaded["updatedAt"] = float(parsed.get("updatedAt", 0) or 0)
                power_data = parsed.get("powerData", {}) if isinstance(parsed.get("powerData"), dict) else {}
                loaded["powerData"] = {
                    **_default_power_data(),
                    **power_data,
                    "events": power_data.get("events", []) if isinstance(power_data.get("events"), list) else [],
                    "sessions": power_data.get("sessions", []) if isinstance(power_data.get("sessions"), list) else [],
                    "samples": power_data.get("samples", []) if isinstance(power_data.get("samples"), list) else [],
                    "latest": power_data.get("latest", {}) if isinstance(power_data.get("latest"), dict) else _default_power_data()["latest"],
                }
        except Exception as e:
            logger.error(f"Error loading {UPTIME_DATA_FILE}: {e}. Starting with default uptime data.")

    with _uptime_data_lock:
        _uptime_data = loaded
        now_ts = float(time.time())
        _repair_uptime_data_locked(now_ts=now_ts)
        _infer_unrecorded_offline_gap_locked(startup_ts=now_ts)
        _append_uptime_event_locked(status="on", reason="startup", event_ts=now_ts)
        _update_power_telemetry_locked(now_ts=now_ts)
        _repair_uptime_data_locked(now_ts=now_ts)
        _save_uptime_data_locked()


def mark_uptime_shutdown(reason: str = "shutdown") -> None:
    try:
        _write_uptime_event(status="off", reason=reason)
    except Exception as e:
        logger.warning(f"Failed to mark uptime shutdown: {e}")


def _build_uptime_signature(uptime_data: dict) -> str:
    """Computes a lightweight deterministic signature for uptime/power state without deep-copying."""
    if not isinstance(uptime_data, dict):
        return ""
    events = uptime_data.get("events", [])
    sessions = uptime_data.get("sessions", [])
    power_data = uptime_data.get("powerData", {}) if isinstance(uptime_data.get("powerData"), dict) else {}
    power_events = power_data.get("events", [])
    power_samples = power_data.get("samples", [])
    power_latest = power_data.get("latest", {}) if isinstance(power_data.get("latest"), dict) else {}
    last_event = events[-1] if isinstance(events, list) and events else {}
    last_session = sessions[-1] if isinstance(sessions, list) and sessions else {}
    last_power_event = power_events[-1] if isinstance(power_events, list) and power_events else {}
    last_power_sample = power_samples[-1] if isinstance(power_samples, list) and power_samples else {}
    signature_payload = {
        "currentStatus": uptime_data.get("currentStatus", ""),
        "eventCount": len(events) if isinstance(events, list) else 0,
        "sessionCount": len(sessions) if isinstance(sessions, list) else 0,
        "lastEventTs": last_event.get("ts", 0) if isinstance(last_event, dict) else 0,
        "lastEventStatus": last_event.get("status", "") if isinstance(last_event, dict) else "",
        "lastSessionStart": last_session.get("startTs", 0) if isinstance(last_session, dict) else 0,
        "lastSessionEnd": last_session.get("endTs", None) if isinstance(last_session, dict) else None,
        "powerCurrentStatus": power_data.get("currentStatus", ""),
        "powerUpdatedAt": power_data.get("updatedAt", 0),
        "powerEventCount": len(power_events) if isinstance(power_events, list) else 0,
        "powerSampleCount": len(power_samples) if isinstance(power_samples, list) else 0,
        "powerLastEventTs": last_power_event.get("ts", 0) if isinstance(last_power_event, dict) else 0,
        "powerLastEventStatus": last_power_event.get("status", "") if isinstance(last_power_event, dict) else "",
        "powerLastSampleTs": last_power_sample.get("ts", 0) if isinstance(last_power_sample, dict) else 0,
        "powerLastSampleAcOnline": last_power_sample.get("acOnline", None) if isinstance(last_power_sample, dict) else None,
        "powerLatestAcOnline": power_latest.get("acOnline", None),
        "powerLatestBatteryStatus": power_latest.get("batteryStatus", ""),
        "powerLatestBatteryPercent": power_latest.get("batteryPercent", None),
        "powerLatestUpdatedAt": power_latest.get("updatedAt", 0),
    }
    return json.dumps(signature_payload, ensure_ascii=False, sort_keys=True)


def get_uptime_payload(include_power_duplicate: bool = True) -> dict:
    with _uptime_data_lock:
        _repair_uptime_data_locked()
        _repair_power_data_locked()
        data = _safe_uptime_snapshot_locked()
    if include_power_duplicate:
        return {"uptimeData": data, "powerData": data.get("powerData", {})}
    return {"uptimeData": data}


def migrate_tracking_data_file_if_needed() -> None:
    if os.path.exists(LEGACY_TRACKING_DATA_FILE) and not os.path.exists(TRACKING_DATA_FILE):
        try:
            shutil.move(LEGACY_TRACKING_DATA_FILE, TRACKING_DATA_FILE)
            logger.info(f"Migrated {LEGACY_TRACKING_DATA_FILE} -> {TRACKING_DATA_FILE}")
        except Exception as e:
            logger.warning(f"Could not migrate tracking data file: {e}")

def load_tracking_data():
    """Loads tracking data from the JSON file on startup."""
    global _tracking_data
    migrate_tracking_data_file_if_needed()
    if os.path.exists(TRACKING_DATA_FILE):
        with _tracking_data_lock:
            try:
                with open(TRACKING_DATA_FILE, 'r', encoding='utf-8') as f:
                    _tracking_data = json.load(f)
                logger.info(f"Loaded {len(_tracking_data)} entries from {TRACKING_DATA_FILE}")
            except json.JSONDecodeError as e:
                logger.error(f"Error decoding {TRACKING_DATA_FILE}: {e}. Starting with empty tracking data.")
                _tracking_data = []
            except Exception as e:
                logger.error(f"Error loading {TRACKING_DATA_FILE}: {e}. Starting with empty tracking data.")
                _tracking_data = []
    else:
        logger.info(f"{TRACKING_DATA_FILE} not found. Starting with empty tracking data.")
        _tracking_data = []

def save_tracking_data():
    """Saves tracking data to the JSON file."""
    with _tracking_data_lock:
        try:
            os.makedirs(os.path.dirname(TRACKING_DATA_FILE) or TRACKING_SUBDIRECTORY, exist_ok=True)
            with open(TRACKING_DATA_FILE, 'w', encoding='utf-8') as f:
                json.dump(_tracking_data, f, indent=4)
            logger.info(f"Saved {len(_tracking_data)} entries to {TRACKING_DATA_FILE}")
        except Exception as e:
            logger.error(f"Error saving {TRACKING_DATA_FILE}: {e}")

def load_ad_settings():
    """Loads ad settings from the JSON file on startup."""
    global _ADS_ENABLED_GLOBALLY, _SHOW_ADS_TO_ADMINS
    if os.path.exists(AD_SETTINGS_FILE):
        try:
            with open(AD_SETTINGS_FILE, 'r') as f:
                settings = json.load(f)
                _ADS_ENABLED_GLOBALLY = settings.get('ads_enabled_globally', _ADS_ENABLED_GLOBALLY)
                _SHOW_ADS_TO_ADMINS = settings.get('show_ads_to_admins', _SHOW_ADS_TO_ADMINS)
            logger.info(f"Loaded ad settings from {AD_SETTINGS_FILE}: Globally Enabled={_ADS_ENABLED_GLOBALLY}, Show to Admins={_SHOW_ADS_TO_ADMINS}")
        except json.JSONDecodeError as e:
            logger.error(f"Error decoding {AD_SETTINGS_FILE}: {e}. Using default ad settings.")
        except Exception as e:
            logger.error(f"Error loading {AD_SETTINGS_FILE}: {e}. Using default ad settings.")
    else:
        logger.info(f"{AD_SETTINGS_FILE} not found. Using default ad settings.")
        save_ad_settings()

def save_ad_settings():
    """Saves ad settings to the JSON file."""
    settings = {
        'ads_enabled_globally': _ADS_ENABLED_GLOBALLY,
        'show_ads_to_admins': _SHOW_ADS_TO_ADMINS
    }
    try:
        with open(AD_SETTINGS_FILE, 'w') as f:
            json.dump(settings, f, indent=4)
        logger.info(f"Saved ad settings to {AD_SETTINGS_FILE}")
    except Exception as e:
        logger.error(f"Error saving {AD_SETTINGS_FILE}: {e}")

def get_client_ip(handler):
    """
    Extracts the client's IP address from the request handler.
    Prioritizes X-Forwarded-For header for proxy compatibility (e.g., Cloudflare).
    """
    x_forwarded_for = handler.headers.get('X-Forwarded-For')
    if x_forwarded_for:
        # X-Forwarded-For can contain multiple IPs, the client's IP is usually the first
        ip = x_forwarded_for.split(',')[0].strip()
        logger.debug(f"Client IP (X-Forwarded-For): {ip}")
        return ip
    
    ip = handler.client_address[0]
    logger.debug(f"Client IP (Direct Connection): {ip}")
    return ip

def get_geolocation_data(ip_address: str) -> dict:
    """
    Fetches geolocation data for a given IP address using ip-api.com.
    Includes comprehensive details like country, region, city, lat/lon, ISP, etc.
    Handles localhost (127.0.0.1) explicitly.
    """
    # Default values for "N/A" or "Unknown"
    default_geo_data = {
        "query": ip_address,
        "country": "Unknown", "countryCode": "N/A", "region": "N/A",
        "regionName": "Unknown", "city": "Unknown", "district": "N/A", "zip": "N/A",
        "lat": "N/A", "lon": "N/A", "timezone": "N/A", "offset": "N/A",
        "currency": "N/A", "isp": "Unknown", "org": "Unknown", "as": "Unknown",
        "asname": "Unknown", "mobile": "N/A", "proxy": "N/A", "hosting": "N/A",
        "status": "fail", "message": "Geolocation data not available"
    }

    if ip_address == '127.0.0.1':
        return {
            **default_geo_data,
            "query": "127.0.0.1",
            "country": "Localhost", "countryCode": "LO", "regionName": "N/A",
            "city": "N/A", "status": "success", "message": "Localhost IP"
        }
    
    try:
        response = requests.get(f"http://ip-api.com/json/{ip_address}", timeout=(2.5, 4.0))
        response.raise_for_status()  # Raise HTTPError for bad responses (4xx or 5xx)
        data = response.json()

        if data.get('status') == 'success':
            return {
                "query": data.get('query', ip_address),
                "country": data.get('country', 'N/A'),
                "countryCode": data.get('countryCode', 'N/A'),
                "region": data.get('region', 'N/A'),
                "regionName": data.get('regionName', 'N/A'),
                "city": data.get('city', 'N/A'),
                "district": data.get('district', 'N/A'),
                "zip": data.get('zip', 'N/A'),
                "lat": data.get('lat', 'N/A'),
                "lon": data.get('lon', 'N/A'),
                "timezone": data.get('timezone', 'N/A'),
                "offset": data.get('offset', 'N/A'),
                "currency": data.get('currency', 'N/A'),
                "isp": data.get('isp', 'N/A'),
                "org": data.get('org', 'N/A'),
                "as": data.get('as', 'N/A'),
                "asname": data.get('asname', 'N/A'),
                "mobile": "N/A", "proxy": "N/A", "hosting": "N/A",
                "status": "success",
                "message": data.get('message', 'Lookup successful')
            }
        else:
            logger.warning(f"Geolocation API returned non-success status for {ip_address}: {data.get('message')}")
            return {
                **default_geo_data,
                "status": "fail",
                "message": data.get('message', 'API lookup failed')
            }
    except requests.exceptions.RequestException as e:
        logger.error(f"Error fetching geolocation for {ip_address}: {e}")
        return {
            **default_geo_data,
            "status": "error",
            "message": str(e)
        }

async def get_video_frame_count(video_path: str) -> Union[int, None]:
    """
    Uses ffprobe to get the total number of frames in a video.
    Strategy:
      1. Read nb_frames from container metadata (instant, no decoding).
      2. If unavailable (returns 'N/A' or empty), calculate from duration × fps (also instant).
    Returns the frame count as an int, or None if it cannot be determined.
    """
    async def run_ffprobe(args: list) -> tuple[int, str, str]:
        """Helper to run an ffprobe command with timeout, returns (returncode, stdout, stderr)."""
        process = await asyncio.create_subprocess_exec(
            *args,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            **_start_new_session_kwargs()
        )
        _register_async_process(process, "ffprobe-frame-count")
        try:
            stdout, stderr = await asyncio.wait_for(process.communicate(), timeout=FFPROBE_TIMEOUT_SECONDS)
        except asyncio.TimeoutError:
            logger.error(f"FFprobe command timed out after {FFPROBE_TIMEOUT_SECONDS} seconds for {video_path}. Terminating process.")
            process.kill()
            await process.wait()
            _unregister_async_process(process)
            return -1, "", "timeout"
        finally:
            _unregister_async_process(process)
        return process.returncode, stdout.decode('utf-8', errors='ignore').strip(), stderr.decode('utf-8', errors='ignore').strip()

    try:
        # Try reading nb_frames from container metadata (near-instant)
        cmd_metadata = [
            "ffprobe", "-v", "error",
            "-select_streams", "v:0",
            "-show_entries", "stream=nb_frames",
            "-of", "default=nokey=1:noprint_wrappers=1",
            video_path
        ]
        logger.info(f"Running ffprobe (metadata) to get frame count: {' '.join(cmd_metadata)}")
        rc, stdout, stderr = await run_ffprobe(cmd_metadata)

        if rc == 0 and stdout and stdout not in ('N/A', 'n/a', ''):
            try:
                frame_count = int(stdout)
                logger.info(f"FFprobe (metadata) retrieved frame count: {frame_count} for {video_path}")
                return frame_count
            except ValueError:
                logger.warning(f"Could not parse nb_frames from metadata output: '{stdout}', falling back to duration×fps.")
        elif rc == -1:
            return None
        else:
            logger.warning(f"nb_frames not available in metadata (output: '{stdout}'), falling back to duration×fps.")

        # Fallback — calculate from duration and avg_frame_rate (also near-instant)
        cmd_duration = [
            "ffprobe", "-v", "error",
            "-select_streams", "v:0",
            "-show_entries", "stream=duration,avg_frame_rate",
            "-of", "default=nokey=1:noprint_wrappers=1",
            video_path
        ]
        logger.info(f"Running ffprobe (duration+fps) fallback for frame count: {' '.join(cmd_duration)}")
        rc, stdout, stderr = await run_ffprobe(cmd_duration)

        if rc == 0 and stdout:
            lines = [l.strip() for l in stdout.splitlines() if l.strip() and l.strip() not in ('N/A', 'n/a')]
            try:
                # ffprobe outputs avg_frame_rate first, then duration (order depends on show_entries)
                duration = None
                fps = None
                for token in lines:
                    if '/' in token:
                        num, den = token.split('/')
                        if float(den) != 0:
                            fps = float(num) / float(den)
                    else:
                        try:
                            duration = float(token)
                        except ValueError:
                            pass
                if duration is not None and fps is not None and fps > 0:
                    frame_count = int(round(duration * fps))
                    logger.info(f"FFprobe (duration×fps) calculated frame count: {frame_count} (duration={duration:.2f}s, fps={fps:.3f}) for {video_path}")
                    return frame_count
                else:
                    logger.error(f"Could not extract valid duration/fps from ffprobe output: {lines}")
                    return None
            except Exception as parse_err:
                logger.error(f"Error parsing duration/fps from ffprobe output '{stdout}': {parse_err}")
                return None
        elif rc == -1:
            return None
        else:
            logger.error(f"FFprobe (duration+fps) failed with exit code {rc}: {stderr}")
            return None

    except FileNotFoundError:
        logger.error("ffprobe command not found. Please ensure FFmpeg is installed and in your system's PATH.")
        return None
    except Exception as e:
        logger.error(f"An unexpected error occurred while getting frame count: {e}", exc_info=True)
        return None


# Codec Compatibility Check and Transcode

async def _terminate_async_process(process: asyncio.subprocess.Process, label: str) -> None:
    """Best-effort graceful shutdown for subprocesses used by processing jobs."""
    if not process:
        return
    try:
        if process.returncode is not None:
            _unregister_async_process(process)
            return
        pid = process.pid or 0
        if os.name == "posix" and pid > 0:
            try:
                pgid = os.getpgid(pid)
                logger.debug(f"Terminating active subprocess group '{label}' (pid={pid}, pgid={pgid})")
                os.killpg(pgid, signal.SIGTERM)
            except ProcessLookupError:
                _unregister_async_process(process)
                return
            except Exception:
                logger.debug(f"Falling back to direct terminate for subprocess '{label}' (pid={pid})")
                process.terminate()
        else:
            logger.debug(f"Terminating active subprocess '{label}' (pid={process.pid})")
            process.terminate()
        await asyncio.wait_for(process.wait(), timeout=2)
    except Exception:
        try:
            if process.returncode is None:
                pid = process.pid or 0
                if os.name == "posix" and pid > 0:
                    try:
                        pgid = os.getpgid(pid)
                        logger.debug(f"Force-killing subprocess group '{label}' (pid={pid}, pgid={pgid})")
                        os.killpg(pgid, signal.SIGKILL)
                    except Exception:
                        logger.debug(f"Falling back to direct kill for subprocess '{label}' (pid={pid})")
                        process.kill()
                else:
                    logger.debug(f"Force-killing active subprocess '{label}' (pid={process.pid})")
                    process.kill()
                await asyncio.wait_for(process.wait(), timeout=2)
        except Exception as kill_error:
            logger.warning(f"Failed to force-stop subprocess '{label}': {kill_error}")
    finally:
        if process.returncode is not None:
            _unregister_async_process(process)
        else:
            logger.warning(f"Subprocess '{label}' (pid={process.pid}) still appears alive after termination attempts.")

def _ffmpeg_subprocess_env() -> dict:
    """Ensures ~/.local/bin and ~/.local/lib (libvmaf) are available to ffmpeg/ffprobe."""
    env = _ytdlp_subprocess_env()
    local_lib = os.path.expanduser("~/.local/lib")
    if os.path.isdir(local_lib):
        existing = [p for p in env.get("LD_LIBRARY_PATH", "").split(os.pathsep) if p]
        if local_lib not in existing:
            existing.insert(0, local_lib)
        env["LD_LIBRARY_PATH"] = os.pathsep.join(existing)
    return env


async def ensure_h264_codec(
    video_path: str,
    progress_message_obj=None,
    preserve_original: bool = False,
) -> tuple[bool, str]:
    """
    Checks if the video uses a codec/pixel format compatible with OpenCV (8-bit H.264).
    If it's AV1, VP9, 10-bit HDR, or other incompatible format (e.g., 4K YouTube streams),
    transcodes to 8-bit yuv420p H.264 using zero-copy CUDA NVDEC->NVENC first (high-quality
    VBR CQ 16, preset p2, no faststart double-write), falling back to hybrid CUDA->NVENC
    and multi-threaded CPU libx264 (-threads 0), while streaming real-time progress.
    When preserve_original=True, writes the OpenCV-safe working file to a sibling
    `.h264_work.mp4` path so the untouched source file remains intact for accurate
    original-vs-processed benchmarking (size, bitrate, codec, resolution, VMAF).
    Returns (success, final_video_path).
    """
    INCOMPATIBLE_CODECS = {'av1', 'av01', 'vp9', 'vp09', 'vp8', 'hevc', 'h265'}
    ff_env = _ffmpeg_subprocess_env()
    try:
        cmd = [
            "ffprobe", "-v", "error",
            "-select_streams", "v:0",
            "-show_entries", "stream=codec_name,pix_fmt,duration:format=duration",
            "-of", "json",
            video_path
        ]
        process = await asyncio.create_subprocess_exec(
            *cmd, env=ff_env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            **_start_new_session_kwargs()
        )
        _register_async_process(process, "ffprobe-codec")
        try:
            stdout, _ = await asyncio.wait_for(process.communicate(), timeout=10)
        except asyncio.CancelledError:
            await _terminate_async_process(process, "ffprobe-codec")
            raise
        finally:
            _unregister_async_process(process)

        codec = ''
        pix_fmt = ''
        duration_sec = 0.0
        try:
            probe_json = json.loads(stdout.decode('utf-8', errors='ignore') or '{}')
            stream_info = (probe_json.get('streams') or [{}])[0]
            fmt_info = probe_json.get('format') or {}
            codec = str(stream_info.get('codec_name') or '').strip().lower()
            pix_fmt = str(stream_info.get('pix_fmt') or '').strip().lower()
            for dur_raw in (stream_info.get('duration'), fmt_info.get('duration')):
                try:
                    dur_val = float(dur_raw)
                    if dur_val > 0:
                        duration_sec = dur_val
                        break
                except (TypeError, ValueError):
                    pass
        except Exception:
            pass

        is_10bit = ('10' in pix_fmt) or ('12' in pix_fmt)
        is_zerocopy_yuv = pix_fmt in {'yuv420p', 'nv12', 'yuvj420p'}
        logger.info(f"Detected video codec: '{codec}', pix_fmt: '{pix_fmt or 'unknown'}', duration: {duration_sec:.2f}s for {video_path}")

        if codec and codec not in INCOMPATIBLE_CODECS and not is_10bit:
            logger.info(f"Codec '{codec}' ({pix_fmt}) is OpenCV-compatible. No transcode needed.")
            return True, video_path

        # Codec or pixel format is incompatible — transcode to 8-bit yuv420p H.264
        codec_label = (codec or 'video').upper()
        logger.warning(f"Codec '{codec}' ({pix_fmt}) requires H.264 yuv420p transcoding...")
        start_msg = f"Transcoding {codec_label} → H.264: 0% (Starting...)"
        if progress_message_obj:
            await progress_message_obj.edit_text(start_msg)
        set_processing_status(start_msg)

        temp_path = video_path + ('.h264_work.part.mp4' if preserve_original else '.transcode_tmp.mp4')

        # 1. Zero-copy CUDA decode + NVENC encode (8-bit yuv420p/nv12 sources: no CPU decode/PCIe copy)
        # 2. Hybrid CUDA NVDEC decode + 8-bit yuv420p NVENC encode (handles 10-bit/HDR/non-420 formats)
        # 3. Multi-threaded CPU libx264 fallback using all cores (-threads 0)
        transcode_attempts = []
        if is_zerocopy_yuv and not is_10bit:
            transcode_attempts.append((
                'h264_nvenc',
                'NVENC CUDA',
                ['-hwaccel', 'cuda', '-hwaccel_output_format', 'cuda'],
                ['-c:v', 'h264_nvenc', '-preset', 'p2', '-rc', 'vbr', '-cq', '16', '-b:v', '0'],
            ))
        transcode_attempts.append((
            'h264_nvenc',
            'NVENC GPU',
            ['-threads', '0', '-hwaccel', 'cuda'],
            ['-c:v', 'h264_nvenc', '-preset', 'p2', '-rc', 'vbr', '-cq', '16', '-b:v', '0', '-pix_fmt', 'yuv420p'],
        ))
        transcode_attempts.append((
            'libx264',
            'CPU 16T',
            ['-threads', '0'],
            ['-c:v', 'libx264', '-preset', 'superfast', '-crf', '17', '-threads', '0', '-pix_fmt', 'yuv420p'],
        ))

        for encoder, encoder_label, hw_in_args, enc_args in transcode_attempts:
            for audio_args in (['-c:a', 'copy'], ['-c:a', 'aac', '-b:a', '192k']):
                transcode_cmd = [
                    "ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
                    "-progress", "pipe:1", "-nostats",
                    *hw_in_args,
                    "-i", video_path,
                    *enc_args,
                    *audio_args,
                    temp_path
                ]
                logger.info(f"Transcoding with {encoder_label} ({' '.join(audio_args)}): {' '.join(transcode_cmd)}")
                transcode_proc = await asyncio.create_subprocess_exec(
                    *transcode_cmd,
                    env=ff_env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    **_start_new_session_kwargs()
                )
                _register_async_process(transcode_proc, f"ffmpeg-transcode-{encoder}")

                stderr_task = asyncio.create_task(transcode_proc.stderr.read())
                progress_state = {
                    'frame': '',
                    'fps': '',
                    'speed': '',
                    'out_time_us': 0,
                }
                last_emit_time = time.monotonic()
                last_emitted_text = ""

                async def _emit_transcode_progress(force: bool = False):
                    nonlocal last_emit_time, last_emitted_text
                    now = time.monotonic()
                    if not force and (now - last_emit_time) < 0.75:
                        return
                    out_sec = max(0.0, progress_state['out_time_us'] / 1_000_000.0)
                    speed_raw = progress_state['speed'].strip()
                    speed_val = 0.0
                    if speed_raw.endswith('x'):
                        try:
                            speed_val = float(speed_raw[:-1])
                        except ValueError:
                            speed_val = 0.0
                    fps_raw = progress_state['fps'].strip()
                    details = [encoder_label]
                    if fps_raw and fps_raw != '0.0':
                        details.append(f"{fps_raw} fps")
                    if speed_raw and speed_raw != 'N/A':
                        details.append(speed_raw)
                    if duration_sec > 0:
                        pct = min(99, max(0, int(round((out_sec / duration_sec) * 100))))
                        if speed_val > 0 and out_sec < duration_sec:
                            eta_sec = max(0, int(round((duration_sec - out_sec) / speed_val)))
                            details.append(f"ETA: {_format_eta_seconds(eta_sec)}")
                        status_txt = f"Transcoding {codec_label} → H.264: {pct}% ({' | '.join(details)})"
                    else:
                        frame_raw = progress_state['frame'] or '0'
                        status_txt = f"Transcoding {codec_label} → H.264: frame {frame_raw} ({' | '.join(details)})"
                    if status_txt != last_emitted_text:
                        set_processing_status(status_txt)
                        if progress_message_obj:
                            try:
                                await progress_message_obj.edit_text(status_txt)
                            except Exception:
                                pass
                        last_emitted_text = status_txt
                        last_emit_time = now

                try:
                    while True:
                        raw_line = await transcode_proc.stdout.readline()
                        if not raw_line:
                            break
                        line = raw_line.decode('utf-8', errors='ignore').strip()
                        if '=' not in line:
                            continue
                        key, val = line.split('=', 1)
                        key = key.strip()
                        val = val.strip()
                        if key in ('out_time_us', 'out_time_ms') and val.lstrip('-').isdigit():
                            raw_num = max(0, int(val))
                            # ffmpeg out_time_ms is historically also in microseconds in -progress output
                            progress_state['out_time_us'] = raw_num
                        elif key == 'frame':
                            progress_state['frame'] = val
                        elif key == 'fps':
                            progress_state['fps'] = val
                        elif key == 'speed':
                            progress_state['speed'] = val
                        elif key == 'progress':
                            await _emit_transcode_progress(force=(val == 'end'))
                    await transcode_proc.wait()
                    stderr_bytes = await stderr_task
                except asyncio.CancelledError:
                    await _terminate_async_process(transcode_proc, f"ffmpeg-transcode-{encoder}")
                    stderr_task.cancel()
                    raise
                finally:
                    _unregister_async_process(transcode_proc)

                if transcode_proc.returncode == 0 and os.path.exists(temp_path):
                    done_txt = f"Transcoding {codec_label} → H.264: 100% ({encoder_label} complete)"
                    set_processing_status(done_txt)
                    if progress_message_obj:
                        try:
                            await progress_message_obj.edit_text(done_txt)
                        except Exception:
                            pass
                    stem_no_ext = os.path.splitext(video_path)[0]
                    target_mp4 = f"{stem_no_ext}.h264_work.mp4" if preserve_original else f"{stem_no_ext}.mp4"
                    try:
                        os.replace(temp_path, target_mp4)
                        if (not preserve_original) and os.path.abspath(target_mp4) != os.path.abspath(video_path) and os.path.exists(video_path):
                            try:
                                os.remove(video_path)
                            except OSError:
                                pass
                    except OSError as e:
                        logger.error(f"Could not place H.264 working file after transcode: {e}")
                        return False, video_path
                    logger.info(
                        f"Transcode to H.264 successful using {encoder}. "
                        f"Working file: {target_mp4} (preserve_original={preserve_original})"
                    )
                    return True, target_mp4
                else:
                    err_msg = stderr_bytes.decode('utf-8', errors='ignore').strip()
                    logger.warning(f"Transcode with {encoder} ({' '.join(audio_args)}) failed: {err_msg[:200]}")
                    if os.path.exists(temp_path):
                        try:
                            os.remove(temp_path)
                        except OSError:
                            pass

        logger.error(f"All transcode attempts failed for {video_path}.")
        return False, video_path

    except asyncio.TimeoutError:
        logger.error("Codec detection timed out.")
        return False, video_path
    except FileNotFoundError:
        logger.error("ffprobe/ffmpeg not found during codec check.")
        return False, video_path
    except Exception as e:
        logger.error(f"Unexpected error in ensure_h264_codec: {e}", exc_info=True)
        return False, video_path


# Helper Functions for Streaming Subprocess Output

async def _stream_output_and_update_message(
    stream: asyncio.StreamReader,
    progress_message_obj,  # Can be Update.message or WebProgressReporter
    context: ContextTypes.DEFAULT_TYPE,
    stream_name: str,
    progress_type: str,  # 'wget', 'tqdm', 'ffmpeg', 'general', 'yt-dlp'
    tracking_state: Optional[dict] = None,
):
    """
    Reads from a subprocess stream, handling carriage returns for real-time updates,
    and updates the Telegram message or web progress.
    """
    last_update_time = time.time()
    last_progress_text = ""
    current_line_buffer = ""

    wget_progress_regex = re.compile(r"^\s*\d+[KMGT]?\s+[\.\s]+\s*\d+%.*")
    tqdm_pass1_regex = re.compile(r"Pass 1/2 Track[^:]*:\s*(.*)")
    tqdm_pass2_regex = re.compile(r"Pass 2/2 Render[^:]*:\s*(.*)")
    tqdm_regex = re.compile(r"Processing Frames[^:]*:\s*(.*)")
    tqdm_pct_regex = re.compile(r"^\s*(\d{1,3})%")
    ffmpeg_regex = re.compile(r"frame=\s*\d+\s+fps=[\d\.]+\s+q=[\d\.\-]+.*")
    # Match both DASH HTTPS and HLS fragment progress lines (as well as 100% completion lines)
    yt_dlp_progress_regex = re.compile(r"\[download\]\s+(\d+(?:\.\d+)?)%\s+of\b.*")
    yt_dlp_post_process_regex = re.compile(r'\[(?:Merger|FixupM3u8|Fixup[^\]]+|ffmpeg)\]\s*(.*)')
    # Regex to detect [ADAPTIVE] telemetry lines (suppressed to DEBUG)
    adaptive_line_regex = re.compile(r"\[ADAPTIVE\]")

    def _parse_line_progress(line_text: str) -> str:
        if progress_type == 'wget':
            if wget_progress_regex.search(line_text):
                return f"Downloading: {line_text}"
        elif progress_type == 'yt-dlp':
            if yt_dlp_progress_regex.search(line_text):
                return f"Downloading: {line_text}"
            elif yt_dlp_post_process_regex.search(line_text):
                return f"Merging downloaded streams (99%)..."
            elif '[jsc:' in line_text:
                return "Downloading: 0% (Solving YouTube challenge...)"
        elif progress_type == 'tqdm' and (tracking_state is None or tracking_state.get('phase') == 'tracking'):
            p1_match = tqdm_pass1_regex.search(line_text)
            if p1_match:
                body = p1_match.group(1).strip()
                pct_m = tqdm_pct_regex.match(body)
                if pct_m:
                    overall = min(48, int(round(int(pct_m.group(1)) * 0.48)))
                    return f"Tracking (Pass 1/2 · {overall}%): {body}"
                return f"Tracking (Pass 1/2): {body}"
            p2_match = tqdm_pass2_regex.search(line_text)
            if p2_match:
                body = p2_match.group(1).strip()
                pct_m = tqdm_pct_regex.match(body)
                if pct_m:
                    overall = min(95, 50 + int(round(int(pct_m.group(1)) * 0.45)))
                    return f"Rendering (Pass 2/2 · {overall}%): {body}"
                return f"Rendering (Pass 2/2): {body}"
            tqdm_match = tqdm_regex.search(line_text)
            if tqdm_match:
                return f"Processing: {tqdm_match.group(1).strip()}"
        elif progress_type == 'ffmpeg':
            ffmpeg_match = ffmpeg_regex.search(line_text)
            if ffmpeg_match:
                return f"Merging Audio: {ffmpeg_match.group(0).strip()}"
        return ""

    while True:
        chunk = await stream.read(128)
        if not chunk:
            break
        
        decoded_chunk = chunk.decode('utf-8', errors='ignore')

        for char in decoded_chunk:
            if char == '\r':
                if current_line_buffer:
                    progress_info = current_line_buffer.strip()
                    new_progress_text = _parse_line_progress(progress_info)
                    if new_progress_text and new_progress_text != last_progress_text and (time.time() - last_update_time >= 0.75):
                        set_processing_status(new_progress_text)
                        try:
                            if progress_message_obj:
                                await progress_message_obj.edit_text(new_progress_text)
                            last_progress_text = new_progress_text
                            last_update_time = time.time()
                        except Exception as e:
                            logger.warning(f"Could not edit progress message ({progress_type} progress): {e}")
                current_line_buffer = ""
            elif char == '\n':
                full_line = current_line_buffer.strip()
                milestone_text = ""
                if stream_name in ('ot_stdout', 'ot_stderr'):
                    if 'Loading YOLO' in full_line or 'Loading model' in full_line:
                        milestone_text = "Initializing YOLOv8 model & tracker (0%)..."
                    elif '[v5.0 Pass 1/2] Tracked' in full_line:
                        milestone_text = "Pass 1/2 complete · Finalizing Tracklet Graph & starting Render (50%)..."
                    elif 'Main loop finished. Signaling I/O threads to stop' in full_line:
                        if tracking_state is not None:
                            tracking_state['phase'] = 'finalizing'
                        milestone_text = 'Finalizing video stream (96%)...'
                    elif '[AUDIO_MERGE] Attempting to extract and merge audio' in full_line:
                        if tracking_state is not None:
                            tracking_state['phase'] = 'audio_merge'
                        milestone_text = 'Merging Audio (98%)...'
                elif progress_type == 'yt-dlp' and full_line:
                    parsed_yt = _parse_line_progress(full_line)
                    if parsed_yt:
                        milestone_text = parsed_yt

                if milestone_text and milestone_text != last_progress_text:
                    set_processing_status(milestone_text)
                    last_progress_text = milestone_text
                    last_update_time = time.time()
                    if progress_message_obj:
                        try:
                            await progress_message_obj.edit_text(milestone_text)
                        except Exception as e:
                            logger.warning(f"Could not update milestone status: {e}")

                # Suppress [ADAPTIVE] telemetry to DEBUG to avoid terminal spam
                if adaptive_line_regex.search(full_line):
                    logger.debug(f"[{stream_name} full line] {full_line}")
                else:
                    # Keep terminal noise lower for heavy tracker output while preserving diagnostics in DEBUG.
                    if stream_name in ("ot_stdout", "ot_stderr"):
                        if "[ERROR]" in full_line:
                            logger.error("[%s] %s", stream_name, full_line)
                        elif "[WARNING]" in full_line:
                            logger.warning("[%s] %s", stream_name, full_line)
                        else:
                            logger.debug(f"[{stream_name} full line] {full_line}")
                    elif progress_type == 'yt-dlp':
                        # Route verbose Deno/EJS stacktrace frames to DEBUG so terminal logs stay clean
                        is_ejs_trace = (
                            full_line.startswith("at ") or
                            full_line.startswith("input = NChallengeInput") or
                            "addOnDisposeCallback" in full_line or
                            "Please report this issue on" in full_line or
                            "$deno$stdin.js" in full_line
                        )
                        if is_ejs_trace:
                            logger.debug(f"[{stream_name} full line] {full_line}")
                        elif "n challenge solving failed" in full_line:
                            logger.warning("[yt-dlp] YouTube EJS n-challenge solver warning (update yt-dlp / yt-dlp-ejs if formats are missing); continuing with fallback formats.")
                        else:
                            logger.info(f"[{stream_name} full line] {full_line}")
                    else:
                        logger.info(f"[{stream_name} full line] {full_line}")
                if "ERROR" in full_line:
                    if progress_message_obj and context:  # Only send new Telegram message if context is available
                        try:
                            with _status_lock:
                                status_text = (_current_processing_status or "").lower()
                            active_snapshot = _snapshot_active_processing_job()
                            cancellation_active = bool(active_snapshot.get("cancelRequested")) or ("cancel" in status_text)
                            known_cancel_noise = (
                                "ffmpeg video encoding failed with exit code 255" in full_line.lower()
                            )
                            if not cancellation_active and not known_cancel_noise:
                                await context.bot.send_message(chat_id=progress_message_obj.chat_id, text=f"Error from {stream_name}: {full_line}")
                        except Exception as e:
                            logger.warning(f"Could not send new Telegram message for error: {e}")
                current_line_buffer = ""
            else:
                current_line_buffer += char
        
        if current_line_buffer and time.time() - last_update_time >= 0.75:
            progress_info = current_line_buffer.strip()
            new_progress_text = _parse_line_progress(progress_info)
            if new_progress_text and new_progress_text != last_progress_text:
                set_processing_status(new_progress_text)
                try:
                    if progress_message_obj:
                        await progress_message_obj.edit_text(new_progress_text)
                    last_progress_text = new_progress_text
                    last_update_time = time.time()
                except Exception as e:
                    logger.warning(f"Could not edit progress message (partial {progress_type} progress): {e}")

# Use yt-dlp for video downloads instead of wget for robustness
# Prioritize true highest resolution (4K/2160p VP9/AV1 > 1440p > 1080p) and highest FPS;
# ensure_h264_codec() automatically converts VP9/AV1/10-bit streams to OpenCV-safe H.264.
YTDLP_BEST_4K_FORMAT = "bestvideo+bestaudio/best"
YTDLP_BEST_4K_SORT = "res,fps,vcodec:h264,ext:mp4:m4a"


def _resolve_ytdlp_executable() -> str:
    candidates = [
        shutil.which("yt-dlp"),
        os.path.expanduser("~/.local/bin/yt-dlp"),
        "/usr/local/bin/yt-dlp",
    ]
    for path in candidates:
        if path and os.path.isfile(path) and os.access(path, os.X_OK):
            return path
    return "yt-dlp"


def _ytdlp_subprocess_env() -> dict:
    env = os.environ.copy()
    extra_bins = [
        os.path.expanduser("~/.deno/bin"),
        os.path.expanduser("~/.bun/bin"),
        os.path.expanduser("~/.local/bin"),
        "/usr/local/bin",
    ]
    current_path = env.get("PATH", "")
    path_parts = [p for p in current_path.split(os.pathsep) if p]
    for bin_dir in reversed(extra_bins):
        if os.path.isdir(bin_dir) and bin_dir not in path_parts:
            path_parts.insert(0, bin_dir)
    env["PATH"] = os.pathsep.join(path_parts)
    return env


def _build_ytdlp_runtime_args() -> list[str]:
    """Builds --js-runtimes and optional --cookies / EJS args for modern yt-dlp YouTube extraction."""
    args: list[str] = []
    search_candidates = {
        "deno": [
            shutil.which("deno"),
            os.path.expanduser("~/.deno/bin/deno"),
            os.path.expanduser("~/.local/bin/deno"),
            "/usr/local/bin/deno",
            "/usr/bin/deno",
        ],
        "bun": [
            shutil.which("bun"),
            os.path.expanduser("~/.bun/bin/bun"),
            os.path.expanduser("~/.local/bin/bun"),
            "/usr/local/bin/bun",
        ],
        "node": [
            shutil.which("node"),
            os.path.expanduser("~/.local/bin/node"),
            "/usr/local/bin/node",
            "/usr/bin/node",
        ],
    }

    runtimes_added = 0
    for runtime_name, paths in search_candidates.items():
        found_path = next((p for p in paths if p and os.path.isfile(p) and os.access(p, os.X_OK)), None)
        if not found_path:
            continue
        # Validate runtime minimum version for yt-dlp (e.g., Node >= 22, Deno >= 2.3, Bun >= 1.2.11)
        if runtime_name == "node":
            try:
                ver_out = subprocess.check_output([found_path, "--version"], text=True, timeout=3).strip().lstrip("v")
                major = int(ver_out.split(".")[0])
                if major < 22:
                    continue
            except Exception:
                continue
        args.extend(["--js-runtimes", f"{runtime_name}:{found_path}"])
        runtimes_added += 1

    # Always keep remote EJS solver enabled as fallback if bundled/pip script needs solver updates
    args.extend(["--remote-components", "ejs:github"])

    cookies_file = (get_env("YTDLP_COOKIES_FILE", "") or "").strip()
    if not cookies_file:
        default_cookies = os.path.join(BASE_DIR, "cookies.txt")
        if os.path.isfile(default_cookies):
            cookies_file = default_cookies
    if cookies_file and os.path.isfile(cookies_file):
        args.extend(["--cookies", cookies_file])
    else:
        cookies_browser = (get_env("YTDLP_COOKIES_FROM_BROWSER", "") or "").strip()
        if cookies_browser:
            args.extend(["--cookies-from-browser", cookies_browser])

    return args


def _is_youtube_url(url: str) -> bool:
    host = (urlparse(url or "").netloc or "").lower()
    return any(domain in host for domain in ("youtube.com", "youtu.be", "youtube-nocookie.com"))


def _ytdlp_attempt_strategies(url: str) -> list[tuple[str, list[str]]]:
    """Ordered yt-dlp client/network strategies to try on YouTube 403 / extraction failures."""
    if not _is_youtube_url(url):
        return [("default", [])]
    return [
        ("default-ejs", []),
        ("ipv4-ejs", ["--force-ipv4"]),
        ("tv-websafari-ipv4", ["--force-ipv4", "--extractor-args", "youtube:player_client=tv,web_safari,web"]),
        ("mweb-tv-ipv4", ["--force-ipv4", "--extractor-args", "youtube:player_client=mweb,tv,web"]),
        ("android-vr-ios-ipv4", ["--force-ipv4", "--extractor-args", "youtube:player_client=android_vr,ios,web_embedded"]),
    ]


def _cleanup_partial_ytdlp_files(base_output_path: str):
    """Removes stale .part / .ytdl files between failed download attempts so retries start clean."""
    target_dir = os.path.dirname(base_output_path) or "."
    prefix = os.path.basename(base_output_path)
    if not os.path.isdir(target_dir):
        return
    for name in os.listdir(target_dir):
        if name.startswith(prefix) and (name.endswith(".part") or name.endswith(".ytdl")):
            try:
                os.remove(os.path.join(target_dir, name))
            except OSError:
                pass


async def download_video_async(url: str, output_dir: str, progress_message_obj=None, context=None) -> tuple[bool, str]:
    """
    Asynchronously downloads a video from a URL using yt-dlp (preferring true 4K when available)
    and tries multiple YouTube client/IPv4 strategies if extraction or download returns HTTP 403.
    Returns (success, actual_output_filepath).
    """
    try:
        os.makedirs(output_dir, exist_ok=True)
        ytdlp_bin = _resolve_ytdlp_executable()
        ytdlp_env = _ytdlp_subprocess_env()
        runtime_args = _build_ytdlp_runtime_args()
        strategies = _ytdlp_attempt_strategies(url)

        # Resolve expected output filename cleanly across strategies
        set_processing_status("Downloading: 0% (Resolving 4K streams...)")
        if progress_message_obj:
            await progress_message_obj.edit_text("Downloading: 0% (Resolving 4K streams...)")
        actual_output_filename = ""
        last_error_msg = ""
        for strategy_name, extra_flags in strategies:
            dry_run_command = [
                ytdlp_bin,
                "--no-update",
                "--simulate",
                "--get-filename",
                "-o", "%(title)s.%(ext)s",
                "-f", YTDLP_BEST_4K_FORMAT,
                "-S", YTDLP_BEST_4K_SORT,
                "--merge-output-format", "mp4",
                "--no-playlist",
                *runtime_args,
                *extra_flags,
                url
            ]
            logger.info(f"Starting yt-dlp dry-run ({strategy_name}): {' '.join(dry_run_command)}")
            dry_run_process = await asyncio.create_subprocess_exec(
                *dry_run_command,
                env=ytdlp_env,
                cwd=BASE_DIR,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                **_start_new_session_kwargs()
            )
            _register_async_process(dry_run_process, "yt-dlp-dry-run")
            try:
                stdout, stderr = await dry_run_process.communicate()
            except asyncio.CancelledError:
                await _terminate_async_process(dry_run_process, "yt-dlp-dry-run")
                raise
            finally:
                _unregister_async_process(dry_run_process)

            if dry_run_process.returncode == 0:
                raw_dry_run_output = stdout.decode('utf-8', errors='ignore').strip()
                candidate = next((line.strip() for line in raw_dry_run_output.splitlines() if line.strip()), "")
                if candidate:
                    actual_output_filename = candidate
                    break
            last_error_msg = stderr.decode('utf-8', errors='ignore').strip()
            logger.warning(f"yt-dlp dry-run ({strategy_name}) failed (code {dry_run_process.returncode}): {last_error_msg[:220]}")

        if not actual_output_filename:
            actual_output_filename = f"video_{int(time.time())}.mp4"

        # Sanitize filename and clamp length within Linux 255-byte limit
        actual_output_filename = re.sub(r'[\\/:*?"<>|]', '_', actual_output_filename)
        if not actual_output_filename.lower().endswith('.mp4'):
            actual_output_filename = os.path.splitext(actual_output_filename)[0] + '.mp4'
        stem, ext = os.path.splitext(actual_output_filename)
        max_stem_bytes = 180
        encoded_stem = stem.encode('utf-8')
        if len(encoded_stem) > max_stem_bytes:
            stem = encoded_stem[:max_stem_bytes].decode('utf-8', errors='ignore').rstrip()
            logger.warning(f"Filename stem truncated to {max_stem_bytes} bytes to avoid OS limit.")
        actual_output_filename = stem + ext
        actual_output_path = os.path.join(output_dir, actual_output_filename)

        last_returncode = 1
        for attempt_idx, (strategy_name, extra_flags) in enumerate(strategies):
            if attempt_idx > 0:
                _cleanup_partial_ytdlp_files(actual_output_path)
                if progress_message_obj:
                    await progress_message_obj.edit_text(f"Retrying download with fallback method ({strategy_name})...")
                set_processing_status(f"Retrying download ({strategy_name})...")

            command = [
                ytdlp_bin,
                "--no-update",
                "-o", actual_output_path,
                "-f", YTDLP_BEST_4K_FORMAT,
                "-S", YTDLP_BEST_4K_SORT,
                "--merge-output-format", "mp4",
                "--progress",
                "--no-playlist",
                "--output-na-placeholder", "",
                "--retries", "3",
                "--fragment-retries", "3",
                *runtime_args,
                *extra_flags,
                url
            ]
            logger.info(f"Starting yt-dlp download ({strategy_name}): {' '.join(command)}")

            process = await asyncio.create_subprocess_exec(
                *command,
                env=ytdlp_env,
                cwd=BASE_DIR,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                **_start_new_session_kwargs()
            )
            _register_async_process(process, "yt-dlp-download")

            stdout_task = asyncio.create_task(
                _stream_output_and_update_message(process.stdout, progress_message_obj, context, "yt-dlp_stdout", 'yt-dlp')
            )
            stderr_task = asyncio.create_task(
                _stream_output_and_update_message(process.stderr, progress_message_obj, context, "yt-dlp_stderr", 'yt-dlp')
            )

            try:
                last_returncode = await process.wait()
                await stdout_task
                await stderr_task
            except asyncio.CancelledError:
                await _terminate_async_process(process, "yt-dlp-download")
                stdout_task.cancel()
                stderr_task.cancel()
                raise
            finally:
                _unregister_async_process(process)

            if last_returncode == 0 and os.path.exists(actual_output_path):
                logger.info(f"yt-dlp download finished successfully ({strategy_name}). Saved to: {actual_output_path}")
                return True, actual_output_path

            # Also check if yt-dlp saved with a fallback container (e.g., .mkv/.webm) alongside stem
            stem_no_ext = os.path.splitext(actual_output_path)[0]
            for alt_ext in (".mp4", ".mkv", ".webm"):
                candidate_alt = stem_no_ext + alt_ext
                if last_returncode == 0 and os.path.exists(candidate_alt):
                    logger.info(f"yt-dlp download finished successfully ({strategy_name}). Saved to: {candidate_alt}")
                    return True, candidate_alt

            logger.warning(f"yt-dlp attempt ({strategy_name}) failed with exit code {last_returncode}.")

        logger.error(f"All yt-dlp download strategies failed (last exit code {last_returncode}).")
        if progress_message_obj:
            await progress_message_obj.edit_text(f"Download failed across all fallback methods (exit code {last_returncode}). Check server logs.")
        return False, ""

    except FileNotFoundError:
        logger.error("yt-dlp command not found. Please ensure it is installed (e.g., pip install -U 'yt-dlp[default]') and in PATH.")
        if progress_message_obj:
            await progress_message_obj.edit_text("Error: yt-dlp command not found on the server. Please install it.")
        return False, ""
    except Exception as e:
        logger.error(f"An unexpected error occurred during yt-dlp download: {e}", exc_info=True)
        if progress_message_obj:
            await progress_message_obj.edit_text(f"An unexpected error occurred during download: {e}")
        return False, ""


DEFAULT_ALLOWED_CLASSES = [
    "person", "car", "truck", "bus", "motorcycle", "bicycle", "airplane", "bird", "cat", "dog", "sheep",
    "train", "boat", "bench", "backpack", "umbrella", "handbag", "suitcase", "sports ball",
    "bottle", "wine glass", "cup", "fork", "knife", "spoon", "bowl",
    "chair", "couch", "potted plant", "bed", "dining table",
    "tv", "laptop", "mouse", "remote", "keyboard", "cell phone",
    "microwave", "refrigerator", "book", "clock", "vase", "scissors"
]


async def run_tracking_script_and_stream_output(
    input_path: str, output_path: str, progress_message_obj=None, context=None,
    roi_params: dict = None, allowed_classes: list = None, confidence_threshold: float = None,
    v5_profile: str = None
) -> bool:
    """
    Runs Project GlyphMotion v5.0 tracking script (`ot.py`) by passing arguments and streams its output.
    progress_message_obj and context are optional for web server usage.
    roi_params is a dict with ROI parameters.
    allowed_classes is a list of object names to track.
    confidence_threshold is the minimum confidence score.
    v5_profile selects GlyphMotion v5.0 profile ('flagship', 'fast', 'online', 'legacy_v45').
    """
    try:
        output_dir = os.path.dirname(os.path.abspath(output_path)) or OUTPUT_SUBDIRECTORY
        os.makedirs(output_dir, exist_ok=True)
        command = [
            sys.executable,
            "-u",
            os.path.join(BASE_DIR, "ot.py"),
            "--model", os.path.join(BASE_DIR, "models", "yolov8m.pt"),
            "--preset", "ultrafast",
            "--crf", "24",
            # Pass the full .mp4 path — ot.py already does: if not endswith('.mp4'): strip+add .mp4
            # DO NOT strip .mp4 here: titles like 'R.D._Burman' have dots that os.path.splitext
            # mistakes for an extension, silently dropping the last segment from the output filename.
            "--output_video", output_path,
            "--input_video", input_path  # Pass input video path as an argument
        ]
        if v5_profile:
            command.extend(["--v5_profile", str(v5_profile)])
        
        # Pass custom allowed classes if provided, otherwise pass tg.py defaults (including sheep)
        effective_allowed_classes = allowed_classes if allowed_classes else DEFAULT_ALLOWED_CLASSES
        command.append("--allowed_classes")
        command.extend(effective_allowed_classes)
        if allowed_classes:
            logger.info(f"Custom allowed classes: {allowed_classes}")
            
        if confidence_threshold is not None:
            command.extend(["--confidence_threshold", str(confidence_threshold)])
            logger.info(f"Custom confidence threshold: {confidence_threshold}")
        
        if roi_params and roi_params.get('roi_enabled') == 'true':
            command.extend([
                "--roi_enabled", "true",
                "--roi_x", str(roi_params.get('roi_x', '0')),
                "--roi_y", str(roi_params.get('roi_y', '0')),
                "--roi_width", str(roi_params.get('roi_width', '1')),
                "--roi_height", str(roi_params.get('roi_height', '1')),
                "--roi_show_overlay", str(roi_params.get('roi_show_overlay', 'true')),
                "--roi_overlay_opacity", str(roi_params.get('roi_overlay_opacity', '30'))
            ])
            logger.info(f"ROI enabled with params: x={roi_params.get('roi_x')}, y={roi_params.get('roi_y')}, w={roi_params.get('roi_width')}, h={roi_params.get('roi_height')}")
        
        logger.info(f"Starting tracking command: {' '.join(command)}")

        process = await asyncio.create_subprocess_exec(
            *command,
            cwd=BASE_DIR,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            **_start_new_session_kwargs()
        )
        _register_async_process(process, "ot.py")

        tracking_state = {'phase': 'tracking'}
        stdout_task = asyncio.create_task(
            _stream_output_and_update_message(process.stdout, progress_message_obj, context, "ot_stdout", 'general', tracking_state)
        )
        stderr_task = asyncio.create_task(
            _stream_output_and_update_message(process.stderr, progress_message_obj, context, "ot_stderr", 'tqdm', tracking_state)
        )

        try:
            return_code = await process.wait()
            await stdout_task
            await stderr_task
        except asyncio.CancelledError:
            await _terminate_async_process(process, "ot.py")
            stdout_task.cancel()
            stderr_task.cancel()
            raise
        finally:
            _unregister_async_process(process)

        if return_code == 0:
            logger.info("ot.py script finished successfully.")
            return True
        else:
            logger.error(f"ot.py script exited with code {return_code}.")
            if progress_message_obj:
                await progress_message_obj.edit_text(f"Processing failed with exit code {return_code}. Check logs for details.")
            return False

    except FileNotFoundError:
        logger.error("ot.py script not found. Ensure it's in the same directory or accessible via PATH.")
        if progress_message_obj:
            await progress_message_obj.edit_text("Error: Tracking script (ot.py) not found on the server.")
        return False
    except Exception as e:
        logger.error(f"An unexpected error occurred while running ot.py: {e}", exc_info=True)
        if progress_message_obj:
            await progress_message_obj.edit_text(f"An unexpected error occurred during processing: {e}")
        return False


# Unified Video Processing Function
async def process_video_unified(video_source: Union[str, MultipartField], is_file_upload: bool, progress_message_obj=None, telegram_context=None, client_ip: str = "N/A", geolocation_info: dict = None, roi_params: dict = None, original_filename: str = None, allowed_classes: list = None, confidence_threshold: float = None, on_tracking_complete: Optional[Callable[[str, str], Awaitable[None]]] = None, on_publish_complete: Optional[Callable[[Dict[str, Any]], Awaitable[None]]] = None):
    """
    Unified function to process video, upload to GDrive, and update GitHub Pages.
    progress_message_obj is the actual Telegram message object to edit (for Telegram)
    or a WebProgressReporter instance (for web).
    telegram_context is needed for sending new messages in case of errors from subprocess streams (for Telegram).
    client_ip and geolocation_info are new parameters for tracking.
    roi_params is a dict with ROI parameters from the frontend.
    original_filename is the original filename from a preview session (for cached files).
    allowed_classes is a list of strings specifying which objects to track.
    confidence_threshold is a float specifying the minimum confidence for detection.
    """
    default_geolocation_data = {
        "query": "N/A", "country": "N/A", "countryCode": "N/A", "region": "N/A",
        "regionName": "N/A", "city": "N/A", "district": "N/A", "zip": "N/A",
        "lat": "N/A", "lon": "N/A", "timezone": "N/A", "offset": "N/A",
        "currency": "N/A", "isp": "N/A", "org": "N/A", "as": "N/A",
        "asname": "N/A", "mobile": "N/A", "proxy": "N/A", "hosting": "N/A",
        "status": "unknown", "message": "No geolocation lookup performed"
    }
    if geolocation_info is None:
        geolocation_info = default_geolocation_data
    else:
        geolocation_info = {**default_geolocation_data, **geolocation_info}


    ensure_runtime_directories()

    # Reset status immediately when a new processing task starts
    set_processing_status("Initializing video processing...")

    input_filename = ""
    local_input_path = ""
    source_already_in_input_dir = False

    if not is_file_upload:
        # For URL, yt-dlp will determine the filename
        # We'll get the actual filename from the download_video_async return
        input_filename = "downloaded_video"
        local_input_path = os.path.join(INPUT_SUBDIRECTORY, input_filename)
    else:
        # Check if video_source is an already-saved path (cached preview or persisted web upload)
        if isinstance(video_source, str) and os.path.exists(video_source):
            in_input_dir = os.path.abspath(os.path.dirname(video_source)) == os.path.abspath(INPUT_SUBDIRECTORY)
            if in_input_dir:
                source_already_in_input_dir = True
                local_input_path = video_source
                input_filename = sanitize_filename_value(original_filename or os.path.basename(video_source))
                logger.info(f"Using pre-staged upload directly: {local_input_path} (display: {input_filename})")
            else:
                if original_filename:
                    input_filename = sanitize_filename_value(original_filename)
                    logger.info(f"Using original filename from preview session: {input_filename}")
                else:
                    cached_basename = os.path.basename(video_source)
                    parts = cached_basename.split('_', 1)
                    if len(parts) > 1 and len(parts[0]) == 36:
                        input_filename = parts[1]
                    else:
                        input_filename = cached_basename
                    input_filename = sanitize_filename_value(input_filename)
                    logger.info(f"Using filename extracted from path: {input_filename}")
                local_input_path = build_unique_input_path(input_filename)
        else:
            input_filename = resolve_uploaded_filename(video_source)
            local_input_path = build_unique_input_path(input_filename)

    output_filename = f"{os.path.splitext(input_filename)[0]}.mp4"  # Keep original filename base for output
    local_output_path = os.path.join(OUTPUT_SUBDIRECTORY, output_filename)


    if progress_message_obj:
        await asyncio.sleep(0.5)
        await progress_message_obj.edit_text("Starting video processing...")
        set_processing_status("Starting video processing...")

    download_success = True
    actual_download_path = ""

    if not is_file_upload:
        # Pass INPUT_SUBDIRECTORY to yt-dlp, it will create file with title and extension
        download_success, actual_download_path = await download_video_async(video_source, INPUT_SUBDIRECTORY, progress_message_obj, telegram_context)
        if download_success:
            local_input_path = actual_download_path
            input_filename = os.path.basename(local_input_path)
            output_filename = f"{os.path.splitext(input_filename)[0]}.mp4"
            local_output_path = os.path.join(OUTPUT_SUBDIRECTORY, output_filename)
    else:
        # Check if video_source is a string path (cached preview or pre-staged upload) or a MultipartField object
        if isinstance(video_source, str) and os.path.exists(video_source):
            if source_already_in_input_dir:
                logger.info(f"Upload already staged in input dir: {local_input_path}")
            else:
                # Cached file from preview session - move safely into INPUT_SUBDIRECTORY
                try:
                    os.makedirs(INPUT_SUBDIRECTORY, exist_ok=True)
                    shutil.move(video_source, local_input_path)
                    logger.info(f"Moved cached preview file to: {local_input_path}")
                except Exception as e:
                    logger.error(f"Error moving cached preview file: {e}")
                    if progress_message_obj:
                        await progress_message_obj.edit_text(f"Failed to process cached file: {e}")
                    set_processing_status(f"Failed to process cached file: {e}")
                    reset_status_after_delay()
                    return False
        else:
            # It's a MultipartField object from direct upload
            try:
                os.makedirs(INPUT_SUBDIRECTORY, exist_ok=True)
                if hasattr(video_source.file, "seek"):
                    video_source.file.seek(0)
                with open(local_input_path, 'wb') as f:
                    shutil.copyfileobj(video_source.file, f)
                logger.info(f"Uploaded file saved to: {local_input_path}")
            except Exception as e:
                logger.error(f"Error saving uploaded file: {e}")
                if progress_message_obj:
                    await progress_message_obj.edit_text(f"Failed to save uploaded file: {e}")
                set_processing_status(f"Failed to save uploaded file: {e}")
                reset_status_after_delay()  # Reset status after failure
                return False

    if not download_success:
        set_processing_status("Video download failed.")
        reset_status_after_delay()  # Reset status after failure
        return False

    # Preserve the untouched original file for accurate benchmark probing (true size/bitrate/codec/res/VMAF),
    # while transcoding only a separate working copy to H.264 if OpenCV cannot decode AV1/VP9/10-bit directly.
    original_source_path = local_input_path
    input_filename = os.path.basename(original_source_path)
    output_filename = f"{os.path.splitext(input_filename)[0]}.mp4"
    local_output_path = os.path.join(OUTPUT_SUBDIRECTORY, output_filename)

    codec_ok, processing_input_path = await ensure_h264_codec(
        original_source_path, progress_message_obj, preserve_original=True
    )
    transcoded_work_path = (
        processing_input_path
        if os.path.abspath(processing_input_path) != os.path.abspath(original_source_path)
        else None
    )

    def _cleanup_work_transcode() -> None:
        if transcoded_work_path and os.path.exists(transcoded_work_path):
            try:
                os.remove(transcoded_work_path)
                logger.info(f"Cleaned up temporary H.264 working file: {transcoded_work_path}")
            except OSError as work_cleanup_err:
                logger.warning(f"Could not remove temporary H.264 working file '{transcoded_work_path}': {work_cleanup_err}")

    if not codec_ok:
        message = "Video codec is not supported and transcoding failed. Please try a different video or format."
        logger.error(message)
        if progress_message_obj:
            await progress_message_obj.edit_text(message)
        set_processing_status(message)
        reset_status_after_delay()
        _cleanup_work_transcode()
        if os.path.exists(original_source_path):
            try:
                os.remove(original_source_path)
            except OSError:
                pass
        return False

    # Frame Restriction Check
    if FRAME_RESTRICTION_ENABLED:
        if progress_message_obj:
            await progress_message_obj.edit_text("Checking video frame count...")
            set_processing_status("Checking video frame count...")

        frame_count = await get_video_frame_count(processing_input_path)
        if frame_count is None:
            message = "Could not determine video frame count within timeout. This video may be too large or problematic for processing."
            logger.warning(message)
            if progress_message_obj:
                await progress_message_obj.edit_text(message)
            set_processing_status(message)
            reset_status_after_delay()
            _cleanup_work_transcode()
            if os.path.exists(original_source_path):
                try:
                    os.remove(original_source_path)
                    logger.info(f"Cleaned up problematic video file: {original_source_path}")
                except OSError as e:
                    logger.warning(f"Error deleting problematic video file '{original_source_path}': {e}")
            return False  # Stop processing due to ffprobe failure/timeout
        elif frame_count > FRAME_RESTRICTION_VALUE:
            message = f"Video rejected: The video has {frame_count} frames, which exceeds the limit of {FRAME_RESTRICTION_VALUE} frames. Please try a shorter video."
            logger.warning(message)
            if progress_message_obj:
                await progress_message_obj.edit_text(message)
            set_processing_status(message)
            reset_status_after_delay()
            _cleanup_work_transcode()
            if os.path.exists(original_source_path):
                try:
                    os.remove(original_source_path)
                    logger.info(f"Cleaned up rejected video file: {original_source_path}")
                except OSError as e:
                    logger.warning(f"Error deleting rejected video file '{original_source_path}': {e}")
            return False
        else:
            message = f"Video has {frame_count} frames (within limit of {FRAME_RESTRICTION_VALUE}). Proceeding with processing."
            logger.info(message)
            if progress_message_obj:
                await progress_message_obj.edit_text(message)

    if progress_message_obj:
        await progress_message_obj.edit_text("Video downloaded/saved. Starting object tracking...")
        set_processing_status("Video downloaded/saved. Starting object tracking...")
    
    # Pass the OpenCV-compatible working file for tracking, while keeping original_source_path untouched
    tracking_success = await run_tracking_script_and_stream_output(
        processing_input_path, local_output_path, progress_message_obj, telegram_context,
        roi_params=roi_params,
        allowed_classes=allowed_classes,
        confidence_threshold=confidence_threshold
    )

    if not tracking_success:
        _cleanup_work_transcode()
        cancel_snapshot = _snapshot_active_processing_job()
        if cancel_snapshot.get("cancelRequested"):
            set_processing_status("⛔ Processing cancelled. Server is ready for the next video.")
            reset_status_after_delay(4)
            return False
        set_processing_status("Object tracking failed. Check the server terminal for details.")
        reset_status_after_delay()  # Reset status after failure
        return False

    if on_tracking_complete:
        try:
            if progress_message_obj:
                await progress_message_obj.edit_text("✅ Processing complete. Sending result back to Telegram chat...")
            set_processing_status("Processing complete. Sending result to Telegram chat...")
            await on_tracking_complete(local_output_path, input_filename)
        except Exception as callback_error:
            logger.warning(f"Unable to deliver processed video back to Telegram chat: {callback_error}")

    # Prefer the original display name for GitHub metadata and commit messages.
    source_name_for_gh = original_filename or input_filename
    video_title_for_gh = os.path.splitext(os.path.basename(source_name_for_gh))[0]
    video_description_for_gh = f"Object tracking results for {input_filename}"
    
    commit_sha = None

    if USE_GITHUB_PAGES:
        if progress_message_obj:
            await progress_message_obj.edit_text("Object tracking complete! Uploading to Google Drive and updating GitHub Pages...")
            set_processing_status("Object tracking complete! Uploading to Google Drive and updating GitHub Pages...")

        # Progress callback that relays Google Drive upload progress to the frontend
        def _upload_progress_callback(percent, uploaded_mb, total_mb):
            if percent == -1:
                # Sentinel from gh.py: upload done, now committing to GitHub
                set_processing_status("Uploading: \u2705 Upload complete. Committing to GitHub Pages...")
            else:
                set_processing_status(f"Uploading: {percent}% ({uploaded_mb:.1f}/{total_mb:.1f} MB) \u2192 Google Drive")

        # update_github_pages_with_video returns success, commit SHA, and latest Drive download URL
        gh_update_success, commit_sha, drive_download_url = await update_github_pages_with_video(
            processed_video_path=local_output_path,
            original_video_title=video_title_for_gh,
            description=video_description_for_gh,
            progress_callback=_upload_progress_callback
        )
        if gh_update_success:
            if progress_message_obj:
                await progress_message_obj.edit_text("🎉 Object tracking and GitHub Pages update complete!")
            set_processing_status("🎉 Object tracking and GitHub Pages update complete!")
            logger.info("GitHub Pages update successful.")

            if is_benchmarking_enabled():
                telemetry_path = f"{local_output_path}.telemetry.json"
                with _benchmark_lock:
                    global _benchmark_in_progress
                    _benchmark_in_progress = True
                benchmark_run_id = _new_benchmark_run_id()
                _set_benchmark_progress(
                    run_id=benchmark_run_id,
                    progress_pct=1,
                    stage="queued",
                    detail="Preparing benchmark run",
                    eta_seconds=None,
                )
                benchmark_status_message = "📊 Running quality benchmark (VMAF/SSIM/PSNR)... New uploads blocked until complete."
                set_processing_status(benchmark_status_message)
                if progress_message_obj:
                    await progress_message_obj.edit_text(benchmark_status_message)

                async def _run_benchmark_background():
                    global _benchmark_in_progress
                    try:
                        last_status_key = None
                        last_status_emit_at = 0.0

                        def _benchmark_progress_callback(progress_pct: int, stage: str, detail: str = "", eta_seconds: Optional[int] = None):
                            nonlocal last_status_key, last_status_emit_at
                            _set_benchmark_progress(
                                run_id=benchmark_run_id,
                                progress_pct=progress_pct,
                                stage=stage,
                                detail=detail,
                                eta_seconds=eta_seconds,
                            )

                            eta_text = _format_eta_seconds(eta_seconds)
                            detail_suffix = f" | {detail}" if detail else ""
                            eta_suffix = f" | ETA: {eta_text}" if eta_text else ""
                            status_message = f"📊 Benchmark {progress_pct}% | Stage: {stage}{detail_suffix}{eta_suffix}"

                            # Keep ETA dynamic in payload, but avoid emitting every tiny ETA fluctuation.
                            status_key = (int(progress_pct), str(stage), str(detail))
                            now = time.monotonic()
                            is_terminal_stage = str(stage).lower() in {"complete", "failed", "cancelled"}
                            should_emit = (
                                status_key != last_status_key and (
                                    is_terminal_stage or
                                    now - last_status_emit_at >= 1.5 or
                                    progress_pct in (0, 100)
                                )
                            )

                            # Heartbeat every 8 seconds during long unchanged segments.
                            if (not should_emit) and (now - last_status_emit_at >= 8.0):
                                should_emit = True

                            if should_emit:
                                set_processing_status(status_message)
                                last_status_key = status_key
                                last_status_emit_at = now

                        stats_path = f"{local_output_path}.stats.json"
                        benchmark_result = await run_production_benchmark(
                            original_video_path=original_source_path,
                            processed_video_path=local_output_path,
                            video_title=video_title_for_gh,
                            google_drive_url=drive_download_url or "",
                            commit_sha=commit_sha,
                            telemetry_path=telemetry_path if os.path.exists(telemetry_path) else None,
                            stats_path=stats_path if os.path.exists(stats_path) else None,
                            progress_callback=_benchmark_progress_callback,
                        )

                        vmaf_value = benchmark_result.get("vmaf", benchmark_result.get("VMAF", "")) if isinstance(benchmark_result, dict) else ""
                        try:
                            update_recon_index_scores(
                                project_root=BASE_DIR,
                                video_filename=os.path.basename(original_source_path),
                                vmaf_score=vmaf_value,
                                mota_score="",
                                stage="post_process",
                            )
                        except Exception as recon_score_error:
                            logger.warning(f"Could not update recon_index scores: {recon_score_error}")

                        set_processing_status("✅ Benchmark complete. Benchmark dashboard data updated.")
                        reset_status_after_delay(5)
                    except asyncio.CancelledError:
                        set_processing_status("⛔ Benchmark cancelled. Server is ready for the next video.")
                        _set_benchmark_progress(
                            run_id=benchmark_run_id,
                            progress_pct=0,
                            stage="cancelled",
                            detail="Cancelled by user",
                            eta_seconds=None,
                        )
                        reset_status_after_delay(4)
                        raise
                    except Exception as benchmark_error:
                        logger.error(f"Production benchmark failed: {benchmark_error}", exc_info=True)
                        set_processing_status("⚠️ Benchmark failed. Core upload succeeded, check backend logs.")
                        _set_benchmark_progress(
                            run_id=benchmark_run_id,
                            progress_pct=100,
                            stage="failed",
                            detail="Benchmark error",
                            eta_seconds=None,
                        )
                        reset_status_after_delay(8)
                    finally:
                        _cleanup_work_transcode()
                        with _benchmark_lock:
                            _benchmark_in_progress = False
                        _clear_active_benchmark_task(asyncio.current_task())
                        _reset_benchmark_progress()

                benchmark_task = asyncio.get_running_loop().create_task(_run_benchmark_background())
                _set_active_benchmark_task(benchmark_task)
            
            if commit_sha:  # Only add if commit_sha is available
                owner_snapshot = _snapshot_active_processing_job()
                owner_source = str(owner_snapshot.get("ownerSource") or "").strip().lower()
                owner_client_id = str(owner_snapshot.get("ownerClientId") or "").strip()
                owner_username = str(owner_snapshot.get("ownerUsername") or "").strip()
                owner_telegram_id = ""
                if owner_client_id.startswith("tg:"):
                    candidate = owner_client_id.split(":", 1)[1].strip()
                    if candidate.isdigit():
                        owner_telegram_id = candidate

                if not owner_source:
                    owner_source = "telegram" if str(client_ip).startswith("TelegramUser:") else "web"

                tracking_entry = {
                    "timestamp": int(time.time()),
                    "videoTitle": video_title_for_gh,
                    "commitSha": commit_sha,
                    "ipAddress": client_ip,
                    "source": owner_source,
                    "ownerClientId": owner_client_id,
                    "ownerUsername": owner_username,
                    "ownerTelegramId": owner_telegram_id,
                    "googleDriveFileId": None,
                    "driveDownloadUrl": drive_download_url or "",
                    "geolocation": {  # Nested geolocation details
                        "country": geolocation_info.get('country', 'N/A'),
                        "countryCode": geolocation_info.get('countryCode', 'N/A'),
                        "region": geolocation_info.get('region', 'N/A'),
                        "regionName": geolocation_info.get('regionName', 'N/A'),
                        "city": geolocation_info.get('city', 'N/A'),
                        "district": geolocation_info.get('district', 'N/A'),
                        "zip": geolocation_info.get('zip', 'N/A'),
                        "lat": geolocation_info.get('lat', 'N/A'),
                        "lon": geolocation_info.get('lon', 'N/A'),
                        "timezone": geolocation_info.get('timezone', 'N/A'),
                        "offset": geolocation_info.get('offset', 'N/A'),
                        "currency": geolocation_info.get('currency', 'N/A'),
                        "isp": geolocation_info.get('isp', 'N/A'),
                        "org": geolocation_info.get('org', 'N/A'),
                        "as": geolocation_info.get('as', 'N/A'),
                        "asname": geolocation_info.get('asname', 'N/A'),
                        "mobile": geolocation_info.get('mobile', 'N/A'),
                        "proxy": geolocation_info.get('proxy', 'N/A'),
                        "hosting": geolocation_info.get('hosting', 'N/A'),
                        "status": geolocation_info.get('status', 'unknown'),
                        "message": geolocation_info.get('message', 'N/A')
                    }
                }
                
                with _tracking_data_lock:
                    _tracking_data.insert(0, tracking_entry)
                save_tracking_data()
                logger.info(f"Added tracking entry for video '{video_title_for_gh}' from IP {client_ip}")

            if not is_benchmarking_enabled():
                _cleanup_work_transcode()
                reset_status_after_delay()  # Reset status after success only when benchmark mode is off

            if on_publish_complete:
                try:
                    await on_publish_complete({
                        "videoTitle": video_title_for_gh,
                        "commitSha": commit_sha or "",
                        "driveDownloadUrl": drive_download_url or "",
                        "websiteUrl": PUBLIC_WEBSITE_URL,
                    })
                except Exception as publish_callback_error:
                    logger.warning(f"Failed post-publish callback: {publish_callback_error}")
            return True
        else:
            _cleanup_work_transcode()
            if progress_message_obj:
                await progress_message_obj.edit_text("⚠️ Object tracking complete, but GitHub Pages update failed. Check bot logs.")
            set_processing_status("⚠️ Object tracking complete, but GitHub Pages update failed.")
            logger.error("GitHub Pages update failed.")
            reset_status_after_delay()  # Reset status after failure
            return False
    else:
        _cleanup_work_transcode()
        if progress_message_obj:
            await progress_message_obj.edit_text(f"🎉 Object tracking complete! Output saved locally: {local_output_path}")
        set_processing_status(f"🎉 Object tracking complete! Output saved locally: {local_output_path}")
        logger.info(f"Object tracking complete. Output: {local_output_path}")
        reset_status_after_delay()  # Reset status after success
        return True
    

# Telegram Command Handlers
async def start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handles the /start command."""
    _log_telegram_incoming_message(update, handler_name="start")
    await update.message.reply_text(
        "👋 Welcome to <b>Project GlyphMotion Bot</b>!\n\n"
        "I process object-tracking videos from Telegram uploads and direct URLs.\n\n"
        "✅ <b>Accepted inputs</b>\n"
        "1) Telegram video messages\n"
        "2) Telegram documents that contain a real video stream\n"
        "3) <code>/track &lt;video_url&gt;</code> (including YouTube links)\n\n"
        "❌ Non-video files are rejected.\n\n"
        "Use <code>/checkqueue</code> anytime to see your queue position.\n"
        "Use <code>/help</code> for the full command list.",
        parse_mode='HTML'
    )


def _telegram_user_display_name(user) -> str:
    if not user:
        return "unknown"
    full_name = " ".join(part for part in [user.first_name, user.last_name] if part).strip()
    return full_name or (user.username or "unknown")


def _safe_log_preview(value: Any, max_len: int = 220) -> str:
    text = str(value or "").replace("\n", " ").replace("\r", " ").strip()
    if len(text) <= max_len:
        return text
    return text[: max_len - 3] + "..."


def _extract_telegram_message_payload(update: Update) -> Dict[str, Any]:
    msg = update.effective_message
    user = update.effective_user
    chat = update.effective_chat

    payload: Dict[str, Any] = {
        "messageId": getattr(msg, "message_id", None),
        "chatId": getattr(chat, "id", None),
        "chatType": getattr(chat, "type", None),
        "userId": getattr(user, "id", None),
        "username": getattr(user, "username", None),
        "fullName": _telegram_user_display_name(user),
        "isAdmin": bool(_is_telegram_master_admin(update)),
        "text": (getattr(msg, "text", "") or ""),
        "caption": (getattr(msg, "caption", "") or ""),
        "hasLocation": bool(getattr(msg, "location", None)),
        "video": None,
        "document": None,
        "command": "",
    }

    if msg and msg.video:
        payload["video"] = {
            "fileId": getattr(msg.video, "file_id", ""),
            "fileName": getattr(msg.video, "file_name", ""),
            "mimeType": getattr(msg.video, "mime_type", ""),
            "duration": getattr(msg.video, "duration", None),
            "fileSize": getattr(msg.video, "file_size", None),
            "width": getattr(msg.video, "width", None),
            "height": getattr(msg.video, "height", None),
        }
    if msg and msg.document:
        payload["document"] = {
            "fileId": getattr(msg.document, "file_id", ""),
            "fileName": getattr(msg.document, "file_name", ""),
            "mimeType": getattr(msg.document, "mime_type", ""),
            "fileSize": getattr(msg.document, "file_size", None),
        }

    text = payload["text"]
    if isinstance(text, str) and text.startswith("/"):
        payload["command"] = text.split()[0]

    return payload


def _append_telegram_chat_log(entry: Dict[str, Any]) -> None:
    try:
        with _telegram_chat_log_lock:
            with open(TELEGRAM_CHAT_LOG_FILE, 'a', encoding='utf-8') as log_file:
                log_file.write(json.dumps(entry, ensure_ascii=False) + "\n")
    except Exception as log_error:
        logger.warning(f"Failed writing telegram chat log file: {log_error}")


def _log_telegram_incoming_message(update: Update, handler_name: str) -> None:
    payload = _extract_telegram_message_payload(update)
    role = "ADMIN" if payload.get("isAdmin") else "USER"
    text_preview = _safe_log_preview(payload.get("text") or payload.get("caption") or "")
    has_video = bool(payload.get("video"))
    has_document = bool(payload.get("document"))
    media_kind = "video" if has_video else ("document" if has_document else "text")

    logger.info(
        f"TG_INCOMING role={role} handler={handler_name} user_id={payload.get('userId')} "
        f"username={payload.get('username') or 'N/A'} chat_id={payload.get('chatId')} media={media_kind} "
        f"text='{text_preview}'"
    )

    _append_telegram_chat_log({
        "ts": int(time.time()),
        "tsIso": datetime.datetime.now(datetime.UTC).isoformat().replace("+00:00", "Z"),
        "direction": "incoming",
        "handler": handler_name,
        "payload": payload,
    })


def _log_telegram_interaction(update: Update, action: str, media_kind: str = "", note: str = "") -> None:
    user = update.effective_user
    message = update.effective_message
    chat = update.effective_chat
    location_text = "N/A"
    if message and message.location:
        location_text = f"{message.location.latitude:.6f},{message.location.longitude:.6f}"

    user_id = getattr(user, "id", "N/A")
    username = getattr(user, "username", "") or "N/A"
    full_name = _telegram_user_display_name(user)
    chat_id = getattr(chat, "id", "N/A")
    dc_id = getattr(user, "dc_id", None) or "N/A"
    detail_suffix = f" note={note}" if note else ""

    # Telegram Bot API does not expose real user IPs to bots.
    logger.debug(
        f"TG_INTERACTION action={action} media={media_kind or 'N/A'} user_id={user_id} "
        f"name={full_name} username={username} chat_id={chat_id} dc_id={dc_id} "
        f"ip=N/A location={location_text}{detail_suffix}"
    )

    _append_telegram_chat_log({
        "ts": int(time.time()),
        "tsIso": datetime.datetime.now(datetime.UTC).isoformat().replace("+00:00", "Z"),
        "direction": "interaction",
        "action": action,
        "mediaKind": media_kind or "N/A",
        "note": note,
        "payload": _extract_telegram_message_payload(update),
    })


def _telegram_is_supported_video_document(document) -> bool:
    if not document:
        return False
    mime_type = (getattr(document, "mime_type", "") or "").lower()
    if mime_type.startswith("video/"):
        return True
    file_name = (getattr(document, "file_name", "") or "").lower()
    allowed_ext = {".mp4", ".mov", ".mkv", ".webm", ".avi", ".m4v", ".mpeg", ".mpg", ".3gp"}
    _, ext = os.path.splitext(file_name)
    return ext in allowed_ext


async def _telegram_file_contains_video_stream(local_file_path: str) -> bool:
    cmd = [
        "ffprobe", "-v", "error",
        "-select_streams", "v:0",
        "-show_entries", "stream=codec_type",
        "-of", "default=nokey=1:noprint_wrappers=1",
        local_file_path,
    ]
    process = await asyncio.create_subprocess_exec(
        *cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        **_start_new_session_kwargs()
    )
    _register_async_process(process, "ffprobe-telegram-upload")
    try:
        stdout, _ = await asyncio.wait_for(process.communicate(), timeout=FFPROBE_TIMEOUT_SECONDS)
    except asyncio.TimeoutError:
        await _terminate_async_process(process, "ffprobe-telegram-upload")
        return False
    finally:
        _unregister_async_process(process)

    if process.returncode != 0:
        return False
    stream_marker = stdout.decode("utf-8", errors="ignore").strip().lower()
    return stream_marker == "video"


async def _send_processed_video_to_telegram(message, processed_video_path: str, source_name: str) -> tuple[bool, str]:
    """Best-effort Telegram delivery for processed output.

    Returns:
      (True, "video")     when sent as video
      (True, "document")  when sent as document fallback
      (False, reason)      when Telegram delivery failed
    """
    if not message or not os.path.exists(processed_video_path):
        return False, "Processed file missing on server"

    caption = f"🎬 Processed result for: {source_name}"
    first_error = ""
    try:
        with open(processed_video_path, "rb") as video_file:
            await message.reply_video(video=video_file, caption=caption, read_timeout=180, write_timeout=180)
        return True, "video"
    except Exception as video_send_error:
        first_error = str(video_send_error or "").strip()
        logger.warning(f"reply_video failed, retrying as document: {first_error}")

    try:
        with open(processed_video_path, "rb") as doc_file:
            await message.reply_document(document=doc_file, caption=caption, read_timeout=180, write_timeout=180)
        return True, "document"
    except Exception as doc_send_error:
        second_error = str(doc_send_error or "").strip()
        logger.warning(f"reply_document fallback failed: {second_error}")
        combined = first_error or second_error or "Telegram upload failed"
        return False, combined


class TelegramProgressReporter:
    """Edits a Telegram status message with light throttling and retry handling."""

    def __init__(self, message_obj):
        self._message = message_obj
        self.chat_id = getattr(message_obj, "chat_id", None)
        self._last_text = ""
        self._last_sent_at = 0.0
        self._reply_markup = None
        self._lock = asyncio.Lock()

    def set_reply_markup(self, reply_markup) -> None:
        self._reply_markup = reply_markup

    async def edit_text(self, text: str) -> None:
        candidate = str(text or "").strip()
        if not candidate:
            return

        async with self._lock:
            now = time.time()
            is_terminal = any(
                marker in candidate.lower()
                for marker in ("complete", "failed", "cancel", "rejected", "error")
            )
            if candidate == self._last_text:
                return
            if (now - self._last_sent_at) < 0.75 and not is_terminal:
                return

            try:
                await self._message.edit_text(candidate, reply_markup=self._reply_markup)
                self._last_text = candidate
                self._last_sent_at = time.time()
            except Exception as send_error:
                # Avoid hard-failing processing on transient Telegram edit issues.
                logger.debug(f"Telegram status edit skipped: {send_error}")

    async def push_text(self, text: str) -> None:
        """Sends a fresh message in chat for key state transitions.
        Bots cannot force client-side scrolling, but new messages are the closest UX equivalent.
        """
        candidate = str(text or "").strip()
        if not candidate:
            return
        try:
            await self._message.reply_text(candidate)
        except Exception as send_error:
            logger.debug(f"Telegram transition push skipped: {send_error}")


def _telegram_cancel_keyboard(
    target_user_id: str,
    confirm: bool = False,
    source_message_id: Optional[int] = None,
) -> InlineKeyboardMarkup:
    safe_target = str(target_user_id or "")
    safe_source = ""
    try:
        if source_message_id is not None:
            safe_source = str(int(source_message_id))
    except Exception:
        safe_source = ""

    callback_suffix = f":{safe_target}:{safe_source}"
    if confirm:
        return InlineKeyboardMarkup([
            [
                InlineKeyboardButton("Confirm Cancel", callback_data=f"tg_cancel:yes{callback_suffix}"),
                InlineKeyboardButton("Keep Running", callback_data=f"tg_cancel:no{callback_suffix}"),
            ]
        ])
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("Cancel Current", callback_data=f"tg_cancel:ask{callback_suffix}")]
    ])


def _telegram_client_id(update: Update) -> str:
    user_id = getattr(update.effective_user, "id", "")
    return f"tg:{user_id}" if user_id else ""


def _telegram_username(update: Update) -> str:
    user = update.effective_user
    if not user:
        return "telegram_user"
    return _telegram_user_display_name(user)


def _telegram_queue_message(client_id: str) -> str:
    snap = _snapshot_processing_queue(requester_client_id=client_id)
    waiting = int(snap.get("waitingCount") or 0)
    active = int(snap.get("activeInFlight") or 0)
    total = int(snap.get("queueTotal") or 0)
    position = int(snap.get("requesterQueuePosition") or 0)
    ahead = int(snap.get("requesterJobsAhead") or 0)
    eta_text = _format_eta_seconds(snap.get("requesterEstimatedWaitSeconds"))
    benchmark_busy = bool(snap.get("benchmarkInProgress"))
    benchmark_eta_text = _format_eta_seconds(snap.get("benchmarkEtaSeconds"))
    benchmark_stage = str(snap.get("benchmarkStage") or "running")
    benchmark_pct = int(snap.get("benchmarkProgressPct") or 0)

    if active == 0 and waiting == 0:
        if benchmark_busy:
            bench_line = f"Benchmark running ({benchmark_stage} {benchmark_pct}%)"
            if benchmark_eta_text:
                bench_line += f". Approx wait before processing starts: {benchmark_eta_text}."
            return f"Global queue: idle for processing, but {bench_line}"
        return "Global queue: idle (0 processing, 0 waiting)."

    if position > 0:
        if position == 1:
            if benchmark_busy and active == 0:
                return (
                    f"Global queue: {active} processing, {waiting} waiting (total {total}). "
                    f"Benchmark is running ({benchmark_stage} {benchmark_pct}%). "
                    "Your video is queued and will start right after benchmark completes."
                    + (f" Estimated wait: {eta_text}." if eta_text else "")
                )
            if active == 0:
                return (
                    f"Global queue: {active} processing, {waiting} waiting (total {total}). "
                    "Your video is next and will start shortly."
                    + (f" Estimated wait: {eta_text}." if eta_text else "")
                )
            return (
                f"Global queue: {active} processing, {waiting} waiting (total {total}). "
                "Your video is being processed."
            )
        benchmark_suffix = ""
        if benchmark_busy:
            benchmark_suffix = (
                f" Benchmark running ({benchmark_stage} {benchmark_pct}%)."
                + (f" Benchmark ETA: {benchmark_eta_text}." if benchmark_eta_text else "")
            )
        return (
            f"Global queue: {active} processing, {waiting} waiting (total {total}). "
            f"Your position: {position}. "
            f"Jobs before you: {ahead}."
            + (f" Estimated wait: {eta_text}." if eta_text else "")
            + benchmark_suffix
        )

    if benchmark_busy:
        return (
            f"Global queue: {active} processing, {waiting} waiting (total {total}). "
            f"Benchmark running ({benchmark_stage} {benchmark_pct}%)."
            + (f" Benchmark ETA: {benchmark_eta_text}." if benchmark_eta_text else "")
        )
    return f"Global queue: {active} processing, {waiting} waiting (total {total})."


async def _telegram_live_queue_status_updater(
    progress_reporter: TelegramProgressReporter,
    client_id: str,
    job_id: str,
) -> None:
    """Keeps queued Telegram status messages live until this request starts processing.

    Designed to be low-load: only pushes edits when queue state meaningfully changes,
    with adaptive sleep intervals and sparse heartbeats.
    """
    started_at = time.time()
    last_signature = ""
    last_emit_at = 0.0
    last_mode = ""

    while (time.time() - started_at) < 1800:
        queue_snapshot = _snapshot_processing_queue(requester_client_id=client_id)
        active_snapshot = _snapshot_active_processing_job()
        active_owner_client = (active_snapshot.get("ownerClientId") or "").strip()
        active_job_id = (active_snapshot.get("jobId") or "").strip()
        requester_position = int(queue_snapshot.get("requesterQueuePosition") or 0)
        waiting_count = int(queue_snapshot.get("waitingCount") or 0)
        active_in_flight = int(queue_snapshot.get("activeInFlight") or 0)
        eta_seconds = int(queue_snapshot.get("requesterEstimatedWaitSeconds") or 0)
        benchmark_busy = bool(queue_snapshot.get("benchmarkInProgress"))
        # 15s bucketing prevents unnecessary edits due to tiny ETA fluctuations.
        eta_bucket = eta_seconds // 10

        signature = f"{active_in_flight}|{waiting_count}|{requester_position}|{active_job_id}|{eta_bucket}|{int(benchmark_busy)}"
        should_emit = signature != last_signature or (time.time() - last_emit_at) >= 20.0

        mode = "processing" if (active_snapshot.get("isActive") and active_owner_client == client_id and active_job_id == job_id) else ("benchmark_wait" if (benchmark_busy and requester_position > 0 and active_in_flight == 0) else "queued")
        if mode != last_mode:
            if mode == "benchmark_wait":
                await progress_reporter.push_text("Queue update: benchmark is running now. Your video will start immediately after benchmark completion.")
            elif mode == "processing":
                await progress_reporter.push_text("Queue update: your video has started processing now.")
            last_mode = mode

        if active_snapshot.get("isActive") and active_owner_client == client_id and active_job_id == job_id:
            if should_emit:
                await progress_reporter.edit_text(f"Queued status update\nJob ID: {job_id}\n{_telegram_queue_message(client_id)}")
            break

        if requester_position <= 0 and active_job_id != job_id:
            break

        if should_emit:
            await progress_reporter.edit_text(
                f"Queued status update\nJob ID: {job_id}\n{_telegram_queue_message(client_id)}"
            )
            last_signature = signature
            last_emit_at = time.time()

        # Near-realtime cadence.
        sleep_seconds = 1.0
        await asyncio.sleep(sleep_seconds)


def _is_telegram_master_admin(update: Update) -> bool:
    user = update.effective_user
    if not user:
        return False
    user_id = int(getattr(user, "id", 0) or 0)
    if user_id and user_id in MASTER_ADMIN_USER_IDS:
        return True
    username = (getattr(user, "username", "") or "").strip()
    return bool(username and username in MASTER_ADMIN_USERNAMES)


async def admin_active_job_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    _log_telegram_incoming_message(update, handler_name="admin_active_job")
    if not _is_telegram_master_admin(update):
        await update.message.reply_text("Admin-only command.")
        return

    active = _snapshot_active_processing_job()
    if not active.get("isActive"):
        await update.message.reply_text("No active job.")
        return

    msg = (
        f"active_job: {active.get('jobId')}\n"
        f"owner: {active.get('ownerUsername') or 'unknown'}\n"
        f"source: {active.get('ownerSource') or 'unknown'}\n"
        f"owner_ip: {active.get('ownerClientIp') or 'N/A'}\n"
        f"cancel_requested: {bool(active.get('cancelRequested'))}"
    )
    await update.message.reply_text(msg)


def _can_telegram_cancel_active_job(active_job_snapshot: Dict[str, Any], telegram_client_id: str, is_admin: bool) -> bool:
    if not active_job_snapshot.get("isActive"):
        return False
    # Telegram /cancelcurrent only applies to Telegram-origin active jobs.
    if (active_job_snapshot.get("ownerSource") or "") != "telegram":
        return False
    if is_admin:
        return True
    owner_client_id = (active_job_snapshot.get("ownerClientId") or "").strip()
    requester_client_id = (telegram_client_id or "").strip()
    return bool(owner_client_id and requester_client_id and owner_client_id == requester_client_id)


async def _enqueue_telegram_processing_job(
    *,
    update: Update,
    context: ContextTypes.DEFAULT_TYPE,
    processing_coroutine,
    operation_name: str,
    progress_reporter: TelegramProgressReporter,
) -> tuple[bool, str]:
    loop = asyncio.get_running_loop()
    client_id = _telegram_client_id(update)
    job_id, _, schedule_error = _schedule_processing_job(
        loop,
        processing_coroutine,
        operation_name,
        owner_client_id=client_id,
        owner_username=_telegram_username(update),
        owner_is_admin=False,
        owner_source="telegram",
    )
    if schedule_error:
        return False, schedule_error

    requester_user_id = str(getattr(update.effective_user, "id", "") or "")
    source_message_id = getattr(progress_reporter._message, "message_id", None)
    progress_reporter.set_reply_markup(
        _telegram_cancel_keyboard(
            requester_user_id,
            confirm=False,
            source_message_id=source_message_id,
        )
    )
    queue_message = _telegram_queue_message(client_id)
    await progress_reporter.edit_text(f"Accepted and queued. Job ID: {job_id}\n{queue_message}")
    asyncio.create_task(_telegram_live_queue_status_updater(progress_reporter, client_id, str(job_id)))
    return True, job_id


def _cancel_current_telegram_job_for_requester(update: Update) -> tuple[bool, str]:
    active_job = _snapshot_active_processing_job()
    requester_client_id = _telegram_client_id(update)
    requester_is_admin = _is_telegram_master_admin(update)

    if not active_job.get("isActive"):
        return False, "No active processing task is running right now."

    owner_source = (active_job.get("ownerSource") or "").strip().lower()
    owner_name = (active_job.get("ownerUsername") or "unknown").strip()
    active_job_id = active_job.get("jobId") or "unknown"

    if owner_source != "telegram":
        return False, "Active task is from web. /cancelcurrent only controls Telegram tasks."

    if not _can_telegram_cancel_active_job(active_job, requester_client_id, requester_is_admin):
        return False, (
            f"Active Telegram task belongs to {owner_name} (job {active_job_id}). "
            "Only the owner or a Telegram master admin can cancel it."
        )

    cancel_result = _cancel_processing_job(active_job_id)
    if not cancel_result.get("ok"):
        return False, f"Could not cancel active Telegram task (job {active_job_id}). It may have already completed."

    return True, (
        f"Cancel signal sent for Telegram task {active_job_id} owned by {owner_name}. "
        "Next queued task will start automatically."
    )


async def telegram_cancel_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not query:
        return

    await query.answer()
    data = str(query.data or "")
    parts = data.split(":")
    if len(parts) < 3 or parts[0] != "tg_cancel":
        return

    action = parts[1]
    target_user_id = parts[2]
    source_message_id = None
    try:
        source_message_id = int(parts[3]) if len(parts) > 3 and parts[3] else None
    except Exception:
        source_message_id = None
    requester_user_id = str(getattr(update.effective_user, "id", "") or "")
    requester_is_admin = _is_telegram_master_admin(update)

    if (target_user_id and requester_user_id != target_user_id) and not requester_is_admin:
        await query.answer("Not allowed for this message.", show_alert=True)
        return

    if action == "ask":
        if source_message_id is None:
            source_message_id = getattr(query.message, "message_id", None)
        await query.message.reply_text(
            "Confirm cancellation?",
            reply_markup=_telegram_cancel_keyboard(
                target_user_id,
                confirm=True,
                source_message_id=source_message_id,
            )
        )
        return
    if action == "no":
        await query.edit_message_reply_markup(
            reply_markup=_telegram_cancel_keyboard(
                target_user_id,
                confirm=False,
                source_message_id=source_message_id,
            )
        )
        return
    if action != "yes":
        return

    ok, message = _cancel_current_telegram_job_for_requester(update)

    if ok and source_message_id and getattr(query.message, "chat_id", None):
        try:
            await context.bot.edit_message_reply_markup(
                chat_id=query.message.chat_id,
                message_id=source_message_id,
                reply_markup=None,
            )
        except Exception as clear_original_error:
            logger.debug(f"Could not clear original Telegram cancel button: {clear_original_error}")

    await query.edit_message_reply_markup(reply_markup=None)
    await query.message.reply_text(message)


async def _process_telegram_video_message(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    message = update.effective_message
    if not message:
        return

    media_kind = ""
    file_id = ""
    proposed_filename = ""

    if message.video:
        media_kind = "video"
        file_id = message.video.file_id
        proposed_filename = message.video.file_name or f"telegram_video_{message.message_id}.mp4"
    elif message.document:
        if not _telegram_is_supported_video_document(message.document):
            _log_telegram_interaction(update, action="rejected", media_kind="document", note="non_video_document")
            await message.reply_text(
                "❌ Rejected. Only Telegram video messages or documents containing real video files are allowed."
            )
            return
        media_kind = "video_document"
        file_id = message.document.file_id
        proposed_filename = message.document.file_name or f"telegram_video_document_{message.message_id}.mp4"
    else:
        _log_telegram_interaction(update, action="rejected", media_kind="attachment", note="unsupported_type")
        await message.reply_text(
            "❌ Unsupported attachment. Send only a Telegram video or a video document."
        )
        return

    _log_telegram_interaction(update, action="accepted", media_kind=media_kind)
    progress_message = await message.reply_text("✅ Video accepted. Downloading from Telegram...")
    progress_reporter = TelegramProgressReporter(progress_message)

    try:
        tg_file = await context.bot.get_file(file_id)
    except Exception as get_file_error:
        error_text = str(get_file_error or "")
        logger.error(f"Failed to fetch Telegram file metadata: {error_text}")
        if "too big" in error_text.lower():
            await progress_reporter.edit_text(
                "❌ Telegram returned: File is too big.\n"
                "This upload could not be fetched through current Bot API limits.\n"
                "Use /track with a direct video URL, or upload a smaller/compressed file.\n"
                "For large uploads (up to 2GB), run this bot against a local Telegram Bot API server."
            )
        else:
            await progress_reporter.edit_text("❌ Failed to retrieve your file from Telegram. Please try again.")
        return

    # Improve filename quality when Telegram message metadata lacks the original name.
    if proposed_filename.startswith("telegram_video_") or proposed_filename.startswith("telegram_video_document_"):
        remote_path = str(getattr(tg_file, "file_path", "") or "").strip()
        remote_base = os.path.basename(remote_path) if remote_path else ""
        if remote_base and "." in remote_base:
            proposed_filename = remote_base

    safe_filename = sanitize_filename_value(proposed_filename, fallback_prefix=f"telegram_{message.message_id}")
    if not os.path.splitext(safe_filename)[1]:
        safe_filename = f"{safe_filename}.mp4"
    local_input_path = os.path.join(INPUT_SUBDIRECTORY, safe_filename)

    try:
        await tg_file.download_to_drive(custom_path=local_input_path)
    except Exception as download_error:
        logger.error(f"Failed downloading Telegram upload: {download_error}")
        await progress_reporter.edit_text("❌ Failed to download your upload. Please retry.")
        return

    if not await _telegram_file_contains_video_stream(local_input_path):
        _log_telegram_interaction(update, action="rejected", media_kind=media_kind, note="ffprobe_no_video_stream")
        try:
            os.remove(local_input_path)
        except OSError:
            pass
        await progress_reporter.edit_text(
            "❌ Rejected. The uploaded file does not contain a valid video stream."
        )
        return

    user_id = getattr(update.effective_user, "id", "unknown")
    geolocation_info = {}
    if message.location:
        geolocation_info = {
            "status": "success",
            "message": "User-shared Telegram location",
            "lat": message.location.latitude,
            "lon": message.location.longitude,
        }

    async def _notify_tracking_complete(processed_video_path: str, original_input_name: str) -> None:
        delivered, delivery_mode_or_reason = await _send_processed_video_to_telegram(message, processed_video_path, original_input_name)
        if delivered:
            await message.reply_text(
                f"Your processed video is ready. It will be available on the website soon as well: {PUBLIC_WEBSITE_URL}",
                disable_web_page_preview=True,
            )
            return

        reason_text = str(delivery_mode_or_reason or "Telegram upload failed").lower()
        size_hint = ""
        if "too big" in reason_text or "file is too big" in reason_text or "entity too large" in reason_text:
            size_hint = " (likely Telegram file-size limit)"

        await message.reply_text(
            "⚠️ Processing completed, but I could not send the processed file directly in Telegram"
            f"{size_hint}.\n"
            f"It will still be published to the website: {PUBLIC_WEBSITE_URL}\n"
            "Tip: for larger Telegram file delivery, run the bot with local Bot API mode.",
            disable_web_page_preview=True,
        )

    async def _notify_publish_complete(payload: Dict[str, Any]) -> None:
        # Tracking completion message already includes website hint/link.
        return

    async def _run_telegram_processing_job() -> None:
        processing_ok = await process_video_unified(
            local_input_path,
            True,
            progress_reporter,
            context,
            client_ip=f"TelegramUser:{user_id}",
            geolocation_info=geolocation_info,
            original_filename=safe_filename,
            on_tracking_complete=_notify_tracking_complete,
            on_publish_complete=_notify_publish_complete,
        )
        if not processing_ok:
            await message.reply_text("⚠️ Processing could not be completed. Please check your file and try again.")
        else:
            _log_telegram_interaction(update, action="completed", media_kind=media_kind)

    enqueue_ok, enqueue_info = await _enqueue_telegram_processing_job(
        update=update,
        context=context,
        processing_coroutine=_run_telegram_processing_job(),
        operation_name="telegram_uploaded_video",
        progress_reporter=progress_reporter,
    )
    if not enqueue_ok:
        await progress_reporter.edit_text(f"❌ Could not queue your upload: {enqueue_info}")

async def track_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handles the /track command to initiate video processing."""
    _log_telegram_incoming_message(update, handler_name="track_command")
    if len(context.args) == 1:
        video_url = context.args[0]
        url_host = (urlparse(video_url).hostname or "").lower()
        is_youtube_url = ("youtube.com" in url_host) or ("youtu.be" in url_host)
        yt_delivery_failed = False
        yt_delivery_failure_reason = ""
        _log_telegram_interaction(update, action="accepted", media_kind="url", note="track_command")
        initial_message = await update.message.reply_text(f"🔗 Received your video link: `{video_url}`\n\n"
                                        "🚀 Starting the download process now. Please wait...",
                                        parse_mode='Markdown')
        progress_reporter = TelegramProgressReporter(initial_message)

        async def _notify_tracking_complete(processed_video_path: str, original_input_name: str) -> None:
            nonlocal yt_delivery_failed, yt_delivery_failure_reason
            delivered, delivery_mode_or_reason = await _send_processed_video_to_telegram(update.message, processed_video_path, original_input_name)
            if delivered:
                yt_delivery_failed = False
                yt_delivery_failure_reason = ""
                await update.message.reply_text(
                    f"Your processed video is ready. It will be available on the website soon as well: {PUBLIC_WEBSITE_URL}",
                    disable_web_page_preview=True,
                )
                return

            yt_delivery_failed = True
            yt_delivery_failure_reason = str(delivery_mode_or_reason or "").strip()
            reason_text = str(delivery_mode_or_reason or "Telegram upload failed").lower()
            size_hint = ""
            if "too big" in reason_text or "file is too big" in reason_text or "entity too large" in reason_text:
                size_hint = " (likely Telegram file-size limit)"

            await update.message.reply_text(
                "⚠️ Processing completed, but I could not send the processed file directly in Telegram"
                f"{size_hint}.\n"
                f"It will still be published to the website: {PUBLIC_WEBSITE_URL}\n"
                "Tip: for larger Telegram file delivery, run the bot with local Bot API mode.",
                disable_web_page_preview=True,
            )

        async def _notify_publish_complete(payload: Dict[str, Any]) -> None:
            # Only for YouTube URL jobs: if Telegram file delivery failed, provide direct Drive link after publish.
            if not is_youtube_url or not yt_delivery_failed:
                return

            drive_link = str(payload.get("driveDownloadUrl") or "").strip()
            website_link = str(payload.get("websiteUrl") or PUBLIC_WEBSITE_URL).strip()
            reason_text = yt_delivery_failure_reason or "Telegram delivery failed"

            if drive_link:
                await update.message.reply_text(
                    "📎 Telegram could not send your processed YouTube file directly. "
                    f"Reason: {reason_text}\n"
                    f"Direct Drive file: {drive_link}",
                    disable_web_page_preview=True,
                )
                return

            await update.message.reply_text(
                "📎 Telegram could not send your processed YouTube file directly, and direct Drive link was unavailable.\n"
                f"Please check the website: {website_link}",
                disable_web_page_preview=True,
            )

        async def _run_telegram_url_job() -> None:
            await process_video_unified(
                video_url,
                False,
                progress_reporter,
                context,
                client_ip=f"TelegramUser:{getattr(update.effective_user, 'id', 'unknown')}",
                geolocation_info={},
                on_tracking_complete=_notify_tracking_complete,
                on_publish_complete=_notify_publish_complete,
            )

        enqueue_ok, enqueue_info = await _enqueue_telegram_processing_job(
            update=update,
            context=context,
            processing_coroutine=_run_telegram_url_job(),
            operation_name="telegram_track_url",
            progress_reporter=progress_reporter,
        )
        if not enqueue_ok:
            await progress_reporter.edit_text(f"❌ Could not queue URL job: {enqueue_info}")
    else:
        await update.message.reply_text(
            "❌ Invalid usage. Please provide a video link.\n"
            "Example: `/track https://example.com/your_video.mp4`\n\n"
            "Need help? Use the /help command.",
            parse_mode='Markdown'
        )


async def check_queue_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Returns global queue state and current user's queue position."""
    _log_telegram_incoming_message(update, handler_name="check_queue")
    client_id = _telegram_client_id(update)
    queue_message = _telegram_queue_message(client_id)
    await update.message.reply_text(queue_message)


def _read_runtime_snapshot() -> Dict[str, str]:
    cpu_label = "N/A"
    mem_label = "N/A"
    workers_label = "N/A"

    try:
        load1, load5, _ = os.getloadavg()
        cpu_count = max(1, int(os.cpu_count() or 1))
        util_est = min(100.0, max(0.0, (load1 / cpu_count) * 100.0))
        cpu_label = f"~{util_est:.1f}% (load1={load1:.2f}, load5={load5:.2f}, cores={cpu_count})"
    except Exception:
        pass

    try:
        mem_info: Dict[str, int] = {}
        with open('/proc/meminfo', 'r', encoding='utf-8') as mem_file:
            for line in mem_file:
                parts = line.split(':', 1)
                if len(parts) != 2:
                    continue
                key = parts[0].strip()
                raw_val = parts[1].strip().split(' ')[0]
                if raw_val.isdigit():
                    mem_info[key] = int(raw_val)

        total_kb = mem_info.get('MemTotal', 0)
        avail_kb = mem_info.get('MemAvailable', 0)
        if total_kb > 0 and avail_kb >= 0:
            used_kb = max(0, total_kb - avail_kb)
            used_pct = (used_kb / total_kb) * 100.0
            total_gb = total_kb / (1024 * 1024)
            used_gb = used_kb / (1024 * 1024)
            mem_label = f"{used_pct:.1f}% ({used_gb:.1f}/{total_gb:.1f} GB)"
    except Exception:
        pass

    try:
        active_proc = len(_snapshot_async_processes())
        with _processing_queue_lock:
            waiting_jobs = len(_processing_request_queue)
        active_job = _snapshot_active_processing_job()
        workers_label = f"active_job={1 if active_job.get('isActive') else 0}, async_proc={active_proc}, queue_waiting={waiting_jobs}"
    except Exception:
        pass

    return {
        "cpu": cpu_label,
        "memory": mem_label,
        "workers": workers_label,
    }


def _telegram_runtime_ping_message(update: Update) -> str:
    client_id = _telegram_client_id(update)
    queue = _snapshot_processing_queue(requester_client_id=client_id)
    uptime_seconds = 0
    current_status = "off"
    with _uptime_data_lock:
        _repair_uptime_data_locked()
        current_status = _sanitize_uptime_status(_uptime_data.get("currentStatus"))
        sessions = _uptime_data.get("sessions", [])
        if isinstance(sessions, list):
            for session in reversed(sessions):
                if isinstance(session, dict) and session.get("endTs") is None:
                    start_ts = float(session.get("startTs") or 0)
                    if start_ts > 0:
                        uptime_seconds = max(0, int(time.time() - start_ts))
                    break

    active_job = _snapshot_active_processing_job()
    state = "online" if current_status == "on" else "offline"
    position = int(queue.get("requesterQueuePosition") or 0)
    waiting = int(queue.get("waitingCount") or 0)
    queue_total = int(queue.get("queueTotal") or 0)
    avg_job_seconds = _average_processing_duration_seconds()
    estimated_drain_seconds = max(0, queue_total * max(1, avg_job_seconds))
    estimated_drain_text = _format_eta_seconds(estimated_drain_seconds) or "soon"
    eta = _format_eta_seconds(queue.get("requesterEstimatedWaitSeconds"))
    uptime_text = _format_eta_seconds(uptime_seconds) or "0s"

    if position > 0:
        queue_line = f"queue: position {position}, waiting {waiting}" + (f", eta {eta}" if eta else "")
    else:
        queue_line = f"queue: waiting {waiting}"

    active_line = "none"
    if active_job.get("isActive"):
        active_line = f"{active_job.get('jobId')} ({active_job.get('ownerSource') or 'unknown'})"

    runtime_snapshot = _read_runtime_snapshot()
    cpu_line = runtime_snapshot.get("cpu", "N/A")
    mem_line = runtime_snapshot.get("memory", "N/A")
    worker_line = runtime_snapshot.get("workers", "N/A")
    power_snapshot = get_uptime_payload().get("powerData", {})
    power_latest = power_snapshot.get("latest", {}) if isinstance(power_snapshot, dict) else {}
    ac_text = "unknown"
    if power_latest.get("acOnline") is True:
        ac_text = "online"
    elif power_latest.get("acOnline") is False:
        ac_text = "offline"
    battery_text = "N/A"
    if power_latest.get("batteryPercent") is not None:
        battery_text = f"{int(round(float(power_latest.get('batteryPercent'))))}%"
    power_line = f"power: {ac_text} | battery {battery_text} | source {power_latest.get('source') or 'unknown'}"

    safe_state = html.escape(state)
    safe_uptime = html.escape(uptime_text)
    safe_queue_line = html.escape(queue_line)
    safe_active_line = html.escape(active_line)
    safe_drain = html.escape(estimated_drain_text)
    safe_cpu = html.escape(cpu_line)
    safe_mem = html.escape(mem_line)
    safe_workers = html.escape(worker_line)
    safe_power = html.escape(power_line)

    return (
        f"📡 <b>GlyphMotion Runtime</b>\n"
        f"• <b>Status:</b> <code>{safe_state}</code>\n"
        f"• <b>Uptime:</b> <code>{safe_uptime}</code>\n"
        f"• <b>Queue:</b> <code>{safe_queue_line}</code>\n"
        f"• <b>Queue Drain ETA:</b> <code>{safe_drain}</code>\n"
        f"• <b>Active Job:</b> <code>{safe_active_line}</code>\n"
        f"• <b>CPU:</b> <code>{safe_cpu}</code>\n"
        f"• <b>Memory:</b> <code>{safe_mem}</code>\n"
        f"• <b>Workers:</b> <code>{safe_workers}</code>\n"
        f"• <b>Power:</b> <code>{safe_power}</code>"
    )


def _format_power_metric(value: Any, scale: float = 1.0, suffix: str = "") -> str:
    try:
        numeric = float(value)
    except Exception:
        return "N/A"
    if scale and scale != 1.0:
        numeric = numeric / scale
    if abs(numeric) >= 100 or numeric.is_integer():
        return f"{numeric:.0f}{suffix}"
    return f"{numeric:.2f}{suffix}"


def _format_ist_timestamp(ts: float) -> str:
    try:
        numeric = float(ts)
    except Exception:
        return "N/A"
    if numeric <= 0:
        return "N/A"
    try:
        ist_zone = datetime.timezone(datetime.timedelta(hours=5, minutes=30))
        return datetime.datetime.fromtimestamp(numeric, tz=ist_zone).strftime("%b %d, %Y %I:%M:%S %p IST")
    except Exception:
        return "N/A"


def _telegram_power_status_message(update: Update) -> str:
    payload = get_uptime_payload().get("powerData", {})
    latest = payload.get("latest", {}) if isinstance(payload, dict) else {}
    events = payload.get("events", []) if isinstance(payload, dict) else []
    sessions = payload.get("sessions", []) if isinstance(payload, dict) else []

    state = str(payload.get("currentStatus") or "unknown").upper()
    ac_online = latest.get("acOnline", None)
    battery_status = str(latest.get("batteryStatus") or payload.get("batteryStatus") or "unknown")
    battery_percent = latest.get("batteryPercent", None)
    voltage_uv = latest.get("voltageNowUv", None)
    current_ua = latest.get("currentNowUa", None)
    source = str(latest.get("source") or "unknown")
    last_change_ts = float(payload.get("lastChangedAt") or payload.get("updatedAt") or 0)
    last_event = events[-1] if isinstance(events, list) and events else None
    last_event_reason = str(last_event.get("reason") or "") if isinstance(last_event, dict) else ""
    last_event_time = float(last_event.get("ts") or 0) if isinstance(last_event, dict) else 0

    ac_text = "unknown"
    if ac_online is True:
        ac_text = "online"
    elif ac_online is False:
        ac_text = "offline"

    battery_text = "N/A"
    if battery_percent is not None:
        battery_text = f"{int(round(float(battery_percent)))}%"

    voltage_text = _format_power_metric(voltage_uv, 1_000_000.0, "V")
    current_text = _format_power_metric(current_ua, 1_000_000.0, "A")

    last_change_text = _format_ist_timestamp(last_change_ts) if last_change_ts > 0 else "—"
    last_event_text = f"{last_event_reason or 'unknown'} @ {_format_ist_timestamp(last_event_time)}" if last_event_time > 0 else "N/A"

    outage_count = sum(1 for event in events if isinstance(event, dict) and str(event.get("status") or "").lower() == "off")
    uptime_sessions = len(sessions) if isinstance(sessions, list) else 0

    return (
        "🔌 <b>Power Status</b>\n"
        f"• <b>AC:</b> <code>{html.escape(ac_text)}</code>\n"
        f"• <b>Battery:</b> <code>{html.escape(battery_text)}</code> | <b>State:</b> <code>{html.escape(battery_status)}</code>\n"
        f"• <b>Voltage:</b> <code>{html.escape(voltage_text)}</code> | <b>Current:</b> <code>{html.escape(current_text)}</code>\n"
        f"• <b>State:</b> <code>{html.escape(state)}</code>\n"
        f"• <b>Last change:</b> <code>{html.escape(last_change_text)}</code>\n"
        f"• <b>Last event:</b> <code>{html.escape(last_event_text)}</code>\n"
        f"• <b>Samples:</b> <code>{len(payload.get('samples', []) or [])}</code> | <b>Sessions:</b> <code>{uptime_sessions}</code> | <b>Outage events:</b> <code>{outage_count}</code>\n"
        f"• <b>Telemetry source:</b> <code>{html.escape(source)}</code>"
    )


def _telegram_myjob_message(update: Update) -> str:
    client_id = _telegram_client_id(update)
    queue = _snapshot_processing_queue(requester_client_id=client_id)
    active = _snapshot_active_processing_job()

    position = int(queue.get("requesterQueuePosition") or 0)
    ahead = int(queue.get("requesterJobsAhead") or 0)
    waiting = int(queue.get("waitingCount") or 0)
    eta = _format_eta_seconds(queue.get("requesterEstimatedWaitSeconds")) or "soon"
    active_source = (active.get("ownerSource") or "").strip().lower()
    active_owner = (active.get("ownerUsername") or "unknown").strip()

    if position <= 0:
        return (
            "🎯 <b>Your Job Status</b>\n"
            f"• <b>State:</b> <code>no active/queued job found</code>\n"
            f"• <b>Global waiting:</b> <code>{waiting}</code>\n"
            "Tip: send a video or use <code>/track &lt;url&gt;</code>."
        )

    if position == 1 and active.get("isActive"):
        return (
            "🎯 <b>Your Job Status</b>\n"
            "• <b>State:</b> <code>processing now</code>\n"
            f"• <b>Global waiting:</b> <code>{waiting}</code>\n"
            f"• <b>Current owner:</b> <code>{active_owner}</code> ({active_source or 'unknown'})"
        )

    return (
        "🎯 <b>Your Job Status</b>\n"
        f"• <b>State:</b> <code>queued</code>\n"
        f"• <b>Position:</b> <code>{position}</code>\n"
        f"• <b>Jobs ahead:</b> <code>{ahead}</code>\n"
        f"• <b>Estimated wait:</b> <code>{eta}</code>"
    )


def _telegram_admin_stats_message(update: Update) -> str:
    queue = _snapshot_processing_queue(requester_client_id=_telegram_client_id(update))
    active = _snapshot_active_processing_job()
    with _benchmark_lock:
        bench_on = bool(_benchmark_in_progress)
        bench_stage = str(_benchmark_progress.get("stage") or "idle")
        bench_pct = int(_benchmark_progress.get("progressPct") or 0)
    power_payload = get_uptime_payload().get("powerData", {})
    power_latest = power_payload.get("latest", {}) if isinstance(power_payload, dict) else {}
    power_state = str(power_payload.get("currentStatus") or "unknown")
    ac_state = "unknown"
    if power_latest.get("acOnline") is True:
        ac_state = "online"
    elif power_latest.get("acOnline") is False:
        ac_state = "offline"

    waiting = int(queue.get("waitingCount") or 0)
    total = int(queue.get("queueTotal") or 0)
    active_line = "none"
    if active.get("isActive"):
        active_line = (
            f"{active.get('jobId')} | {active.get('ownerUsername') or 'unknown'} | "
            f"{active.get('ownerSource') or 'unknown'}"
        )

    return (
        "🛠️ <b>Admin Runtime Snapshot</b>\n"
        f"• <b>Queue total:</b> <code>{total}</code>\n"
        f"• <b>Waiting:</b> <code>{waiting}</code>\n"
        f"• <b>Active:</b> <code>{active_line}</code>\n"
        f"• <b>Benchmark:</b> <code>{'running' if bench_on else 'idle'}</code>"
        + (f" (<code>{bench_stage} {bench_pct}%</code>)" if bench_on else "")
        + f"\n• <b>Power:</b> <code>{html.escape(power_state)}</code> | <code>{html.escape(ac_state)}</code>"
    )


async def power_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Returns a detailed live power telemetry snapshot."""
    _log_telegram_incoming_message(update, handler_name="power")
    await update.message.reply_text(_telegram_power_status_message(update), parse_mode='HTML')


def _load_latest_benchmark_record() -> Optional[Dict[str, Any]]:
    benchmark_path = 'benchmark_data.json'
    if not os.path.exists(benchmark_path):
        return None
    try:
        with open(benchmark_path, 'r', encoding='utf-8') as benchmark_file:
            payload = json.load(benchmark_file)
        if isinstance(payload, dict):
            records = payload.get('records')
            if isinstance(records, list) and records:
                first = records[0]
                return first if isinstance(first, dict) else None
    except Exception as benchmark_read_error:
        logger.warning(f"Could not read latest benchmark record: {benchmark_read_error}")
    return None


def _first_present_number(record: Dict[str, Any], keys: list[str]) -> Optional[float]:
    for key in keys:
        if key not in record:
            continue
        value = record.get(key)
        try:
            return float(value)
        except Exception:
            continue
    return None


def _format_metric_value(value: Optional[float], decimals: int = 3) -> str:
    if value is None:
        return "N/A"
    return f"{value:.{decimals}f}"


def _normalize_title_key(value: Any) -> str:
    return re.sub(r'[^a-z0-9]+', '', str(value or '').strip().lower())


def _load_benchmark_records() -> list[Dict[str, Any]]:
    benchmark_path = 'benchmark_data.json'
    if not os.path.exists(benchmark_path):
        return []
    try:
        with open(benchmark_path, 'r', encoding='utf-8') as benchmark_file:
            payload = json.load(benchmark_file)
        if isinstance(payload, dict):
            records = payload.get('records')
            if isinstance(records, list):
                return [r for r in records if isinstance(r, dict)]
    except Exception as benchmark_read_error:
        logger.warning(f"Could not read benchmark records: {benchmark_read_error}")
    return []


def _find_matching_benchmark_record(commit_sha: str, title: str) -> Optional[Dict[str, Any]]:
    records = _load_benchmark_records()
    if not records:
        return None

    wanted_commit = str(commit_sha or '').strip()
    if wanted_commit:
        for record in records:
            record_commit = str(record.get('commit_sha') or '').strip()
            if record_commit and record_commit == wanted_commit:
                return record

    wanted_title_key = _normalize_title_key(title)
    if wanted_title_key:
        for record in records:
            record_title = str(record.get('video_title') or '')
            if _normalize_title_key(record_title) == wanted_title_key:
                return record

    return records[0] if records else None


def _latest_video_message() -> str:
    with _tracking_data_lock:
        latest = _tracking_data[0] if _tracking_data else None
    if not isinstance(latest, dict):
        return "No processed videos found yet."

    title = str(latest.get('videoTitle') or 'unknown')
    commit_sha = str(latest.get('commitSha') or '')
    short_sha = commit_sha[:10] if commit_sha else 'N/A'
    ts = int(latest.get('timestamp') or 0)
    when = datetime.datetime.fromtimestamp(ts, tz=datetime.timezone.utc).isoformat() if ts > 0 else "N/A"
    drive_url = str(latest.get('driveDownloadUrl') or "")
    drive_line = f"\n• <b>Drive:</b> <a href=\"{html.escape(drive_url)}\">open</a>" if drive_url else ""

    benchmark_record = _find_matching_benchmark_record(commit_sha, title)
    benchmark_lines = "\n• <b>Latest benchmark:</b> <code>not found yet</code>"
    if isinstance(benchmark_record, dict):
        vmaf = _first_present_number(benchmark_record, ["vmaf", "VMAF"])
        ssim = _first_present_number(benchmark_record, ["ssim", "SSIM"])
        psnr = _first_present_number(benchmark_record, ["psnr", "PSNR"])
        pipeline_fps = _first_present_number(benchmark_record, ["avg_fps", "Avg_Pipeline_FPS"])
        latency_ms = _first_present_number(benchmark_record, ["avg_inference_latency_ms", "avg_latency_ms", "Avg_Latency_ms"])
        comp_ratio = _first_present_number(benchmark_record, ["compression_ratio", "Compression_Ratio"])
        peak_vram = _first_present_number(benchmark_record, ["peak_vram_mb", "Peak_VRAM_MB"])
        benchmark_lines = (
            "\n• <b>Latest benchmark:</b>"
            f"\n  - VMAF: <code>{_format_metric_value(vmaf, 3)}</code>"
            f"\n  - SSIM: <code>{_format_metric_value(ssim, 4)}</code>"
            f"\n  - PSNR: <code>{_format_metric_value(psnr, 3)} dB</code>"
            f"\n  - Avg Pipeline FPS: <code>{_format_metric_value(pipeline_fps, 2)}</code>"
            f"\n  - Inference Latency: <code>{_format_metric_value(latency_ms, 2)} ms</code>"
            f"\n  - Compression Ratio: <code>{_format_metric_value(comp_ratio, 3)}x</code>"
            f"\n  - Peak GPU VRAM: <code>{_format_metric_value(peak_vram, 1)} MB</code>"
        )

    return (
        "🎬 <b>Latest Processed Video</b>\n"
        f"• <b>Title:</b> <code>{html.escape(title)}</code>\n"
        f"• <b>Commit:</b> <code>{html.escape(short_sha)}</code>\n"
        f"• <b>Time (UTC):</b> <code>{html.escape(when)}</code>"
        f"{drive_line}"
        f"{benchmark_lines}"
    )


def _limits_message() -> str:
    return (
        "📏 <b>Input Rules & Limits</b>\n"
        "• Telegram accepts: <code>video</code> and <code>video documents</code> only\n"
        f"• Frame restriction: <code>{'ON' if FRAME_RESTRICTION_ENABLED else 'OFF'}</code>"
        + (f" (max <code>{int(FRAME_RESTRICTION_VALUE)}</code> frames)" if FRAME_RESTRICTION_ENABLED else "")
        + "\n"
        "• If Telegram returns <code>File is too big</code>, use <code>/track &lt;direct_video_url&gt;</code>\n"
        "• For larger Telegram media support (up to 2GB), use a local Telegram Bot API server\n"
        "• Processed video is sent in Telegram first, then published to website"
    )


def _benchmark_message() -> str:
    benchmark_path = 'benchmark_data.json'
    if not os.path.exists(benchmark_path):
        return "No benchmark records found yet."

    try:
        with open(benchmark_path, 'r', encoding='utf-8') as benchmark_file:
            payload = json.load(benchmark_file)
    except Exception as benchmark_read_error:
        logger.warning(f"Could not read benchmark_data.json: {benchmark_read_error}")
        return "Could not read benchmark data right now."

    if not isinstance(payload, dict):
        return "Benchmark data format is invalid."

    aggregates = payload.get("aggregates") if isinstance(payload.get("aggregates"), dict) else {}
    record_count = int(payload.get("recordCount") or 0)
    generated_at = str(payload.get("generatedAt") or "N/A")

    def _agg_avg(field: str) -> Optional[float]:
        slot = aggregates.get(field)
        if not isinstance(slot, dict):
            return None
        value = slot.get("avg")
        try:
            return float(value)
        except Exception:
            return None

    vmaf = _agg_avg("vmaf") or _agg_avg("VMAF")
    ssim = _agg_avg("ssim") or _agg_avg("SSIM")
    psnr = _agg_avg("psnr") or _agg_avg("PSNR")
    avg_jitter = _agg_avg("latency_jitter_ms") or _agg_avg("Latency_Jitter_ms")
    avg_pipeline_fps = _agg_avg("avg_fps") or _agg_avg("Avg_Pipeline_FPS")
    avg_inf_ms = _agg_avg("avg_inference_latency_ms") or _agg_avg("avg_latency_ms")
    avg_comp = _agg_avg("compression_ratio") or _agg_avg("Compression_Ratio")

    return (
        "📊 <b>Overall Benchmark (Dashboard Aggregate)</b>\n"
        f"• <b>Generated:</b> <code>{html.escape(generated_at)}</code>\n"
        f"• <b>Records:</b> <code>{record_count}</code>\n"
        f"• <b>VMAF avg:</b> <code>{_format_metric_value(vmaf, 3)}</code>\n"
        f"• <b>SSIM avg:</b> <code>{_format_metric_value(ssim, 4)}</code>\n"
        f"• <b>PSNR avg:</b> <code>{_format_metric_value(psnr, 3)} dB</code>\n"
        f"• <b>Avg Pipeline FPS:</b> <code>{_format_metric_value(avg_pipeline_fps, 2)}</code>\n"
        f"• <b>Avg Inference Latency:</b> <code>{_format_metric_value(avg_inf_ms, 2)} ms</code>\n"
        f"• <b>Avg Latency Jitter:</b> <code>{_format_metric_value(avg_jitter, 2)} ms</code>\n"
        f"• <b>Avg Compression Ratio:</b> <code>{_format_metric_value(avg_comp, 3)}x</code>"
    )


def _extract_telegram_id_from_tracking_entry(entry: Dict[str, Any]) -> str:
    owner_telegram_id = str(entry.get("ownerTelegramId") or "").strip()
    if owner_telegram_id.isdigit():
        return owner_telegram_id

    owner_client_id = str(entry.get("ownerClientId") or "").strip()
    if owner_client_id.startswith("tg:"):
        candidate = owner_client_id.split(":", 1)[1].strip()
        if candidate.isdigit():
            return candidate

    ip_address = str(entry.get("ipAddress") or "").strip()
    if ip_address.startswith("TelegramUser:"):
        candidate = ip_address.split(":", 1)[1].strip()
        if candidate.isdigit():
            return candidate

    return ""


def _load_telegram_user_directory(max_lines: int = 20000) -> Dict[str, Dict[str, str]]:
    users: Dict[str, Dict[str, str]] = {}
    if not os.path.exists(TELEGRAM_CHAT_LOG_FILE):
        return users

    try:
        with open(TELEGRAM_CHAT_LOG_FILE, 'r', encoding='utf-8') as log_file:
            recent_lines = log_file.readlines()[-max_lines:]
    except Exception as read_error:
        logger.warning(f"Could not read Telegram chat log file for user directory: {read_error}")
        return users

    for raw_line in recent_lines:
        raw_line = raw_line.strip()
        if not raw_line:
            continue
        try:
            item = json.loads(raw_line)
        except Exception:
            continue
        payload = item.get("payload") if isinstance(item, dict) else None
        if not isinstance(payload, dict):
            continue

        user_id_raw = payload.get("userId")
        if user_id_raw is None:
            continue
        user_id = str(user_id_raw).strip()
        if not user_id:
            continue

        username = str(payload.get("username") or "").strip()
        full_name = str(payload.get("fullName") or "").strip()
        users[user_id] = {
            "username": username,
            "fullName": full_name,
        }

    return users


def _collect_telegram_processed_groups() -> list[Dict[str, Any]]:
    with _tracking_data_lock:
        tracking_snapshot = list(_tracking_data)

    user_directory = _load_telegram_user_directory()
    grouped: Dict[str, Dict[str, Any]] = {}

    for entry in tracking_snapshot:
        if not isinstance(entry, dict):
            continue

        source = str(entry.get("source") or "").strip().lower()
        if not source:
            source = "telegram" if str(entry.get("ipAddress") or "").startswith("TelegramUser:") else "web"
        if source != "telegram":
            continue

        video_title = str(entry.get("videoTitle") or "unknown")
        ts = int(entry.get("timestamp") or 0)

        tg_id = _extract_telegram_id_from_tracking_entry(entry)
        directory_item = user_directory.get(tg_id, {}) if tg_id else {}
        username = str(directory_item.get("username") or "").strip()
        full_name = str(directory_item.get("fullName") or entry.get("ownerUsername") or "").strip() or "unknown"

        profile_link = ""
        if username:
            profile_link = f"https://t.me/{username}"
        elif tg_id:
            profile_link = f"tg://user?id={tg_id}"

        actor_key = f"telegram:{tg_id or full_name}"
        actor_label = full_name
        actor_meta = {
            "source": "telegram",
            "telegramId": tg_id or "N/A",
            "username": username or "N/A",
            "profileLink": profile_link or "N/A",
        }

        slot = grouped.get(actor_key)
        if not slot:
            slot = {
                "label": actor_label,
                "meta": actor_meta,
                "videos": [],
            }
            grouped[actor_key] = slot

        slot["videos"].append({
            "title": video_title,
            "timestamp": ts,
        })

    return sorted(
        grouped.values(),
        key=lambda g: max((v.get("timestamp") or 0) for v in g.get("videos", [])),
        reverse=True,
    )


def _processedby_keyboard(current_page: int, total_pages: int) -> InlineKeyboardMarkup:
    prev_target = current_page - 1 if current_page > 0 else current_page
    next_target = current_page + 1 if current_page < (total_pages - 1) else current_page

    return InlineKeyboardMarkup([
        [
            InlineKeyboardButton("Previous", callback_data=f"processedby:{prev_target}"),
            InlineKeyboardButton(f"{current_page + 1}/{total_pages}", callback_data="processedby:noop"),
            InlineKeyboardButton("Next", callback_data=f"processedby:{next_target}"),
        ]
    ])


def _admin_processed_by_message(page: int = 0, page_size: int = 2) -> tuple[str, Optional[InlineKeyboardMarkup]]:
    ordered_groups = _collect_telegram_processed_groups()

    if not ordered_groups:
        return "No Telegram-processed videos found yet.", None

    total = len(ordered_groups)
    total_pages = max(1, (total + page_size - 1) // page_size)
    page_index = max(0, min(page, total_pages - 1))
    start = page_index * page_size
    end = start + page_size
    page_groups = ordered_groups[start:end]

    lines = [
        "👤 <b>Telegram Processed Videos by User</b>",
        f"Page <code>{page_index + 1}/{total_pages}</code> • Users <code>{start + 1}-{min(end, total)}</code> of <code>{total}</code>",
    ]
    per_actor_video_limit = 2
    for index, group in enumerate(page_groups, start=start + 1):
        meta = group.get("meta", {})
        videos = sorted(group.get("videos", []), key=lambda v: int(v.get("timestamp") or 0), reverse=True)
        latest_ts = int(videos[0].get("timestamp") or 0) if videos else 0
        latest_iso = datetime.datetime.fromtimestamp(latest_ts, tz=datetime.timezone.utc).isoformat() if latest_ts > 0 else "N/A"

        lines.append(
            f"\n<b>{index}. {html.escape(str(group.get('label') or 'unknown'))}</b>"
        )
        lines.append(f"• source: <code>{html.escape(str(meta.get('source') or 'unknown'))}</code>")
        lines.append(f"• telegram_id: <code>{html.escape(str(meta.get('telegramId') or 'N/A'))}</code>")
        lines.append(f"• username: <code>{html.escape(str(meta.get('username') or 'N/A'))}</code>")
        profile_link = str(meta.get('profileLink') or 'N/A')
        if profile_link.startswith("http"):
            lines.append(f"• profile: <a href=\"{html.escape(profile_link)}\">open</a>")
        else:
            lines.append(f"• profile: <code>{html.escape(profile_link)}</code>")
        lines.append(f"• videos_processed: <code>{len(videos)}</code>")
        lines.append(f"• latest_utc: <code>{html.escape(latest_iso)}</code>")
        if videos:
            shown = videos[:per_actor_video_limit]
            for video in shown:
                title = _safe_log_preview(str(video.get('title') or 'unknown'), max_len=90)
                lines.append(f"  - {html.escape(title)}")
            if len(videos) > per_actor_video_limit:
                lines.append(f"  - ... and {len(videos) - per_actor_video_limit} more")

    message = "\n".join(lines)
    if len(message) > 3800:
        message = message[:3780] + "\n... (truncated)"
    return message, _processedby_keyboard(page_index, total_pages)


async def ping_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Returns online status, queue status and uptime snapshot."""
    _log_telegram_incoming_message(update, handler_name="ping")
    await update.message.reply_text(_telegram_runtime_ping_message(update), parse_mode='HTML')


async def myjob_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Returns requester-specific active/queue status."""
    _log_telegram_incoming_message(update, handler_name="myjob")
    await update.message.reply_text(_telegram_myjob_message(update), parse_mode='HTML')


async def limits_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Shows Telegram input limits and guidance."""
    _log_telegram_incoming_message(update, handler_name="limits")
    await update.message.reply_text(_limits_message(), parse_mode='HTML')


async def latest_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Shows latest processed/published video metadata + latest benchmark metrics."""
    _log_telegram_incoming_message(update, handler_name="latest")
    await update.message.reply_text(_latest_video_message(), parse_mode='HTML', disable_web_page_preview=True)


async def admin_stats_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Returns compact runtime stats for Telegram master admins."""
    _log_telegram_incoming_message(update, handler_name="adminstats")
    if not _is_telegram_master_admin(update):
        await update.message.reply_text("Admin-only command.")
        return
    await update.message.reply_text(_telegram_admin_stats_message(update), parse_mode='HTML')


async def benchmark_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Returns latest benchmark metrics for admins."""
    _log_telegram_incoming_message(update, handler_name="benchmark")
    if not _is_telegram_master_admin(update):
        await update.message.reply_text("Admin-only command.")
        return
    await update.message.reply_text(_benchmark_message(), parse_mode='HTML')


async def processed_by_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Shows admin report of who processed which videos by source/user."""
    _log_telegram_incoming_message(update, handler_name="processedby")
    if not _is_telegram_master_admin(update):
        await update.message.reply_text("Admin-only command.")
        return
    message, keyboard = _admin_processed_by_message(page=0)
    await update.message.reply_text(
        message,
        parse_mode='HTML',
        disable_web_page_preview=True,
        reply_markup=keyboard,
    )


async def processed_by_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handles previous/next pagination for /processedby report."""
    query = update.callback_query
    if not query:
        return

    await query.answer()
    if not _is_telegram_master_admin(update):
        await query.answer("Admin-only action.", show_alert=True)
        return

    payload = str(query.data or "")
    parts = payload.split(":", 1)
    if len(parts) != 2 or parts[0] != "processedby":
        return

    token = parts[1].strip().lower()
    if token == "noop":
        return

    try:
        page = int(token)
    except Exception:
        page = 0

    message, keyboard = _admin_processed_by_message(page=page)
    await query.edit_message_text(
        message,
        parse_mode='HTML',
        disable_web_page_preview=True,
        reply_markup=keyboard,
    )


async def cancel_current_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Cancels currently running Telegram processing task for owner or Telegram master admin."""
    _log_telegram_incoming_message(update, handler_name="cancel_current")
    ok, message = _cancel_current_telegram_job_for_requester(update)
    await update.message.reply_text(message)

async def help_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handles the /help command."""
    _log_telegram_incoming_message(update, handler_name="help")
    help_text = (
        "💡 <b>Here's how to use me:</b>\n"
        "➡️ Send a <b>Telegram video</b> directly in chat, or send a <b>video document</b>.\n"
        "➡️ <code>/track &lt;video_url&gt;</code>: Provide a direct video URL, including YouTube links.\n"
        "➡️ <code>/checkqueue</code>: Show current queue and your position.\n"
        "➡️ <code>/myjob</code>: Show your current job state (processing/queued/idle).\n"
        "➡️ <code>/ping</code>: Show live bot status, queue and uptime.\n"
        "➡️ <code>/power</code>: Show live AC/battery/voltage/current telemetry.\n"
        "➡️ <code>/latest</code>: Show latest processed/published video details + latest benchmark metrics.\n"
        "➡️ <code>/limits</code>: Show upload rules and size guidance.\n"
        "➡️ <code>/cancelcurrent</code>: Cancel the current Telegram task (owner or Telegram master admin only).\n"
        "➡️ <code>/activejob</code> (admin): Show active processing owner/source details.\n"
        "➡️ <code>/adminstats</code> (admin): Show queue/active/benchmark runtime summary.\n"
        "➡️ <code>/benchmark</code> (admin): Show overall benchmark aggregates (dashboard-level).\n"
        "➡️ <code>/processedby</code> (admin): Telegram-only processed-by list with Previous/Next pages.\n"
        "I validate that uploads contain a true video stream, process the file, send the processed result back in chat, and then publish it to the website.\n"
        "<b>For example:</b>\n"
        "<code>/track https://www.youtube.com/watch?v=dQw4w9WgXcQ</code>\n"
        "Only video inputs are accepted. Non-video files are rejected."
    )
    await update.message.reply_text(
        help_text,
        parse_mode='HTML'
    )

async def unknown_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handles unknown commands."""
    _log_telegram_incoming_message(update, handler_name="unknown_command")
    await update.message.reply_text(
        "🤔 Sorry, I don't understand that command.\n"
        "Please use /help to see the available commands."
    )

async def handle_non_command_message(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Routes non-command messages: accept only Telegram video/video-document, reject other attachments."""
    message = update.effective_message
    if not message:
        return

    _log_telegram_incoming_message(update, handler_name="non_command")

    if message.video or message.document:
        await _process_telegram_video_message(update, context)
        return

    if message.effective_attachment:
        _log_telegram_interaction(update, action="rejected", media_kind="attachment", note="unsupported_attachment")
        await message.reply_text(
            "❌ Unsupported file type. Send only Telegram videos or video documents."
        )
        return

    await message.reply_text(
        "👋 Send a Telegram video (or video document) to start processing.\n"
        "Use /help for full usage details or /checkqueue to view queue status."
    )


# Local Web Server

# Security: Allowed API routes whitelist
# Only these exact paths (and their expected methods) are served.
# EVERYTHING else is rejected with 403. No file serving AT ALL.
_ALLOWED_API_ROUTES: set[str] = {
    # Public GET endpoints
    '/status',
    '/get_ad_settings',
    # SSE event streams (GET)
    '/events/status',
    '/events/admin_auth',
    '/events/admin_tracker_data',
    '/events/admin_uptime_data',
    # Auth-protected GET endpoints
    '/admin_tracker_data',
    '/admin_uptime_data',
    '/benchmark_data',
    '/benchmark_settings',
    '/benchmark_data.csv',
    '/benchmark_data.json',
    # POST endpoints
    '/admin_uptime_reconcile',
    '/admin_tracker_land',
    '/login',
    '/logout',
    '/logout_all_admins',
    '/verify_token',
    '/update_credentials',
    '/process_web_video',
    '/cancel_video_processing',
    '/delete_video',
    '/get_github_commit_info',
    '/toggle_ads',
    '/upload_chunk',
    '/complete_chunked_upload',
    '/finalize_chunked_upload',
    '/generate_roi_preview',
    '/get_video_preview',
    '/cancel_preview',
    '/toggle_benchmark',
    '/cancel_benchmark',
    '/rerun_benchmark',
    '/update_ad_settings',
    '/benchmark_data/delete_records',
}

# Dangerous file extensions that scanners probe for — block immediately.
_BLOCKED_EXTENSIONS: set[str] = {
    '.env', '.py', '.pyc', '.pyo', '.json', '.yml', '.yaml', '.toml', '.cfg',
    '.ini', '.conf', '.config', '.sh', '.bash', '.zsh', '.bat', '.cmd', '.ps1',
    '.sql', '.db', '.sqlite', '.sqlite3', '.csv', '.tsv', '.log', '.bak',
    '.key', '.pem', '.crt', '.cer', '.p12', '.pfx', '.jks', '.keystore',
    '.htaccess', '.htpasswd', '.npmrc', '.dockerignore', '.docker',
    '.git', '.gitignore', '.gitmodules', '.gitattributes',
    '.svn', '.hg', '.bzr',
    '.zip', '.tar', '.gz', '.bz2', '.xz', '.7z', '.rar',
    '.pt', '.pth', '.onnx', '.pb', '.h5', '.hdf5', '.pkl', '.pickle',
    '.mp4', '.mkv', '.avi', '.mov', '.webm', '.flv',
    '.jpg', '.jpeg', '.png', '.gif', '.bmp', '.svg', '.ico', '.webp',
    '.woff', '.woff2', '.ttf', '.otf', '.eot',
    '.html', '.htm', '.css', '.js', '.jsx', '.ts', '.tsx', '.map',
    '.xml', '.rss', '.atom', '.wsdl', '.xsd',
    '.txt', '.md', '.rst', '.tex', '.pdf', '.docx', '.doc', '.xlsx',
    '.php', '.asp', '.aspx', '.jsp', '.cgi', '.pl', '.rb', '.go',
    '.c', '.cpp', '.h', '.java', '.class', '.jar', '.war',
}

# Reconnaissance / scanner paths commonly probed by bots and attackers.
_BLOCKED_PATHS: set[str] = {
    '/.env', '/.env.bak', '/.env.local', '/.env.production', '/.env.development',
    '/.env.example', '/.env.sample', '/.env.old', '/.env.backup',
    '/.git', '/.git/config', '/.git/HEAD', '/.git/index',
    '/.gitignore', '/.gitmodules',
    '/.svn', '/.svn/entries', '/.svn/wc.db',
    '/.hg', '/.bzr',
    '/.well-known', '/.well-known/security.txt',
    '/.htaccess', '/.htpasswd',
    '/.npmrc', '/.yarnrc', '/.bowerrc',
    '/.dockerignore', '/.docker',
    '/wp-admin', '/wp-login.php', '/wp-config.php', '/wp-content',
    '/xmlrpc.php', '/wp-includes',
    '/admin', '/administrator', '/phpmyadmin', '/pma',
    '/config.yml', '/config.yaml', '/config.json', '/config.php',
    '/package.json', '/package-lock.json', '/yarn.lock',
    '/composer.json', '/composer.lock',
    '/requirements.txt', '/Pipfile', '/Pipfile.lock',
    '/Gemfile', '/Gemfile.lock',
    '/Makefile', '/Dockerfile', '/docker-compose.yml',
    '/server-status', '/server-info',
    '/.DS_Store', '/Thumbs.db', '/desktop.ini',
    '/favicon.ico', '/sitemap.xml',
    '/robots.txt',
    '/debug', '/trace', '/phpinfo.php', '/info.php',
    '/console', '/shell', '/cmd', '/exec',
    '/backup', '/backups', '/dump', '/dumps',
    '/api', '/api/v1', '/api/v2',
    '/actuator', '/actuator/health', '/actuator/env',
    '/graphql', '/graphiql',
    '/swagger', '/swagger-ui', '/swagger.json', '/openapi.json',
    '/__pycache__',
    '/recon.py', '/tg.py', '/gh.py', '/benchmark.py', '/pipeline_delta.py',
    '/ot.py', '/ot_benchmark.py', '/ot_raw.py',
    '/admin_auth.py', '/admin_hash_gen.py', '/env_config.py',
    '/web_server_public.py', '/recon_chart.py', '/recon_integration.py',
    '/production_benchmark.py', '/extended_benchmark.py',
    '/comparitive_research_benchmark.py',
    '/client_secret.json', '/token.json', '/ad_settings.json', '/videos.json',
    '/manifest.json', '/service-worker.js',
    '/tracking/tracking_data.json', '/tracking/uptime_data.json',
    '/benchmark_results.zip', '/research_master_results.zip',
    '/ffmpeg-static.tar.xz', '/ffmpeg_local.tar.gz',
    '/input.mp4', '/input1.mp4', '/benchmark.mp4',
    '/CNAME', '/README.md', '/stdlib.txt',
    '/glyphmotion_paper.txt',
}

# Allowed CORS origins — production frontends only
_ALLOWED_ORIGINS: set[str] = {
    'https://projectglyphmotion.github.io',
    'https://projectglyphmotion.studio',
    'https://www.projectglyphmotion.studio',
    'https://backend.projectglyphmotion.studio',
}


def _is_localhost_origin(origin: str) -> bool:
    """Check if origin is any form of localhost (any port)."""
    if not origin:
        return False
    # Accept any http://localhost:* or http://127.0.0.1:*
    return origin.startswith('http://localhost:') or origin.startswith('http://127.0.0.1:')


def _is_request_blocked(request_path: str) -> bool:
    """Comprehensive security gate. Returns True if this request should be REJECTED."""
    # Normalize path
    clean_path = request_path.rstrip('/')
    if not clean_path:
        clean_path = '/'
    lower_path = clean_path.lower()

    if '..' in request_path or '\\' in request_path:
        logger.warning(f"SECURITY BLOCK: Path traversal attempt: {request_path}")
        return True

    if '\x00' in request_path or '%00' in request_path.lower():
        logger.warning(f"SECURITY BLOCK: Null byte injection attempt: {request_path}")
        return True

    if lower_path in {p.lower() for p in _BLOCKED_PATHS}:
        logger.warning(f"SECURITY BLOCK: Blocked path accessed: {request_path}")
        return True

    path_parts = clean_path.split('/')
    for part in path_parts:
        if part.startswith('.') and part not in ('', '.'):
            logger.warning(f"SECURITY BLOCK: Dotfile/dotfolder access: {request_path}")
            return True

    # 5. Block any request with a file extension (no legitimate API endpoint has one)
    # Exception: /benchmark_data.csv and /benchmark_data.json are whitelisted API routes
    if clean_path in _ALLOWED_API_ROUTES:
        return False  # Explicitly allowed

    # Check for file extension in the last path component
    last_segment = path_parts[-1] if path_parts else ''
    if '.' in last_segment:
        ext = '.' + last_segment.rsplit('.', 1)[-1].lower()
        if ext in _BLOCKED_EXTENSIONS:
            logger.warning(f"SECURITY BLOCK: File extension scanning: {request_path} (ext: {ext})")
            return True
        # Even if extension isn't in our blocked list, block it if it's not a whitelisted route
        logger.warning(f"SECURITY BLOCK: Unknown file extension access: {request_path} (ext: {ext})")
        return True

    # 6. Block if not a whitelisted API route
    if clean_path not in _ALLOWED_API_ROUTES:
        logger.warning(f"SECURITY BLOCK: Unknown route accessed: {request_path}")
        return True

    return False


class LocalAPIHandler(http.server.BaseHTTPRequestHandler):
    """Pure API handler. Inherits BaseHTTPRequestHandler — NO file serving capability whatsoever."""

    # We intentionally use the default HTTP/1.0 protocol_version (inherited from BaseHTTPRequestHandler).
    # The original tg_original.py also used HTTP/1.0 (via SimpleHTTPRequestHandler).
    # HTTP/1.0 is critical for SSE: the proxy knows the streaming response ends when the
    # connection closes, preventing buffering issues that freeze progress updates.
    # All regular API responses include Content-Length for proper framing regardless.

    def log_message(self, format, *args):
        logger.debug(f"Web Server: {format % args}")

    def log_request(self, code='-', size='-'):
        """
        Log an arbitrary request, but filter out frequent /status checks
        and simplify the log message.
        """
        request_path = urlparse(self.path).path

        # Filter out high-frequency health/status/event and polling endpoints to reduce log verbosity.
        if request_path in (
            '/status',
            '/events/status',
            '/events/admin_tracker_data',
            '/events/admin_auth',
            '/events/admin_uptime_data',
            '/admin_tracker_data',
            '/admin_uptime_data',
            '/admin_tracker_land',
            '/cancel_video_processing',
        ) and (self.command == 'GET' or self.command == 'HEAD' or self.command == 'POST' or self.command == 'OPTIONS'):
            return

        # Chunk uploads and token verifications are high-frequency; suppress per-request lines to avoid log spam.
        if request_path in ('/upload_chunk', '/verify_token') and self.command == 'POST':
            return

        # Log other requests with a simplified format
        logger.info(f"Incoming Request: {self.command} {self.path}")

    # Only these HTTP methods are allowed. Everything else is immediately rejected.
    _ALLOWED_METHODS = {'GET', 'POST', 'HEAD', 'OPTIONS'}

    def handle_one_request(self):
        """Handle a single HTTP request.
        This is overridden to add the general request logging and method whitelisting.
        """
        try:
            self.raw_requestline = self.rfile.readline(65537)
            if not self.raw_requestline:
                self.close_connection = True
                return
            if not self.parse_request():
                # An error code has been sent, just exit
                return
            
            # SECURITY: Reject non-whitelisted HTTP methods immediately
            if self.command not in self._ALLOWED_METHODS:
                logger.warning(f"SECURITY BLOCK: Rejected HTTP method {self.command} from {self.client_address[0]} for {self.path}")
                self.send_error(405, "Method Not Allowed")
                return

            mname = 'do_' + self.command
            if not hasattr(self, mname):
                self.send_error(
                    405, "Method Not Allowed")
                return
            method = getattr(self, mname)
            method()
            self.wfile.flush()  # actually send the response if not already done.
        except socket.timeout as e:
            self.log_error("Request timed out: %r", e)
            self.close_connection = True
            return
        except Exception as e:
            logger.error(f"CRITICAL: Unhandled exception in request handler: {e}", exc_info=True)
            self.close_connection = True
            return

    def _get_request_origin(self) -> str:
        """Returns the Origin header from the request."""
        return (self.headers.get('Origin') or '').strip()

    def _set_cors_headers(self, extra_vary: str | None = None):
        origin = self._get_request_origin()
        
        # 1. "null" = file:// protocol from browser
        # 2. Empty string = no Origin header
        # 3. http://localhost:* or http://127.0.0.1:* = any localhost port
        is_file_protocol = origin == "null" or origin == ""
        is_localhost_any_port = _is_localhost_origin(origin)
        is_production = origin in _ALLOWED_ORIGINS
        vary_header = f"Origin, {extra_vary}" if extra_vary else "Origin"
        
        if is_file_protocol or is_localhost_any_port or is_production:
            # For file:// (origin="null") or localhost, allow access
            if is_file_protocol:
                # file:// requests can't send credentials anyway, so * is safe
                self.send_header('Access-Control-Allow-Origin', '*')
                log_type = 'file://'
            elif is_localhost_any_port:
                # For localhost, reflect the origin
                self.send_header('Access-Control-Allow-Origin', origin)
                log_type = 'localhost'
            else:
                # Production origin
                self.send_header('Access-Control-Allow-Origin', origin)
                log_type = 'production'
            
            self.send_header('Vary', vary_header)
            logger.debug(f"[CORS] Allowed - Origin: {origin or 'file://'}, Type: {log_type}")
        else:
            # Unknown origin - fall back to primary frontend
            self.send_header('Access-Control-Allow-Origin', 'https://projectglyphmotion.github.io')
            self.send_header('Vary', vary_header)
            logger.warning(f"[CORS] Blocked - Unknown origin: {origin}")
        
        self.send_header('Access-Control-Allow-Methods', 'POST, GET, OPTIONS, HEAD')
        self.send_header('Access-Control-Allow-Headers', 'Content-Type, X-Forwarded-For, Authorization, X-Client-Id')
        self.send_header('Access-Control-Max-Age', '86400')

    def _send_blocked_response(self, request_path: str):
        """Sends a standardized 403 Forbidden response for all blocked requests."""
        try:
            response_body = json.dumps({
                "error": "Forbidden",
                "message": "Access denied. This endpoint does not serve files."
            }).encode('utf-8')
            self.send_response(403)
            self.send_header('Content-type', 'application/json')
            self.send_header('Content-Length', str(len(response_body)))
            self.send_header('Cache-Control', 'no-store')
            self._set_cors_headers()
            # Security headers to prevent information leakage
            self.send_header('X-Content-Type-Options', 'nosniff')
            self.send_header('X-Frame-Options', 'DENY')
            self.send_header('X-Robots-Tag', 'noindex, nofollow, nosnippet, noarchive')
            self.send_header('Content-Security-Policy', "default-src 'none'")
            self.end_headers()
            self.wfile.write(response_body)
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception:
            pass

    def _validate_request_security(self, request_path: str) -> bool:
        """Master security gate. Returns True if the request is safe to proceed.
        Returns False and sends 403 if the request should be blocked."""
        if _is_request_blocked(request_path):
            self._send_blocked_response(request_path)
            return False
        return True

    def do_OPTIONS(self):
        request_path = urlparse(self.path).path
        # Even OPTIONS requests are validated against the security gate
        if _is_request_blocked(request_path):
            self._send_blocked_response(request_path)
            return
        self.send_response(200)
        self._set_cors_headers()
        self.send_header('Content-Length', '0')
        self.end_headers()
        logger.debug("Handled OPTIONS preflight request.")

    def _client_accepts_gzip(self) -> bool:
        accept_encoding = (self.headers.get('Accept-Encoding') or '').lower()
        return any(part.split(';')[0].strip() == 'gzip' for part in accept_encoding.split(','))

    # Renamed _send_response to send_api_response to avoid conflict and be more explicit
    def send_api_response(self, status_code, data):
        """Sends a JSON response with appropriate headers and optional gzip compression."""
        try:
            response_body = json.dumps(data, ensure_ascii=False).encode('utf-8')
            use_gzip = False
            if len(response_body) >= 512 and self._client_accepts_gzip():
                compressed = gzip.compress(response_body, compresslevel=5)
                if len(compressed) < len(response_body):
                    response_body = compressed
                    use_gzip = True
            self.send_response(status_code)
            self.send_header('Content-type', 'application/json')
            if use_gzip:
                self.send_header('Content-Encoding', 'gzip')
            self.send_header('Content-Length', str(len(response_body)))
            self.send_header('Cache-Control', 'no-store, no-cache, must-revalidate, max-age=0')
            self.send_header('Pragma', 'no-cache')
            self.send_header('Expires', '0')
            self._set_cors_headers(extra_vary='Accept-Encoding')  # Set CORS headers for all responses
            # Security headers on every response
            self.send_header('X-Content-Type-Options', 'nosniff')
            self.send_header('X-Frame-Options', 'DENY')
            self.send_header('X-Robots-Tag', 'noindex, nofollow, nosnippet, noarchive')
            self.end_headers()
            self.wfile.write(response_body)
        except BrokenPipeError:
            logger.warning("Client disconnected before response could be sent (broken pipe)")
        except ConnectionResetError:
            logger.warning("Client connection reset before response could be sent")
        except Exception as e:
            logger.warning(f"Error sending response: {e}")

    def do_HEAD(self):
        """Handle HEAD requests — ONLY for /status. Everything else is blocked."""
        request_path = urlparse(self.path).path
        # Security gate: block all unauthorized paths
        if not self._validate_request_security(request_path):
            return
        if request_path == '/status':
            self.send_response(200)
            self.send_header('Content-Length', '0')
            self.send_header('Cache-Control', 'no-store, no-cache, must-revalidate, max-age=0')
            self.send_header('Pragma', 'no-cache')
            self.send_header('Expires', '0')
            self._set_cors_headers()
            self.end_headers()
            logger.debug("Handled HEAD request for /status.")
        else:
            # HARD BLOCK: No file serving. No fallback. 403 for everything else.
            self._send_blocked_response(request_path)

    def _send_sse_event(self, event_name: str, data: dict):
        """Sends one SSE event to the connected client."""
        event_payload = json.dumps(data, ensure_ascii=False)
        self.wfile.write(f"event: {event_name}\n".encode('utf-8'))
        self.wfile.write(f"data: {event_payload}\n\n".encode('utf-8'))
        self.wfile.flush()

    def _get_client_id(self) -> str:
        header_value = self.headers.get('X-Client-Id', '')
        query_params = parse_qs(urlparse(self.path).query)
        query_value = query_params.get('client_id', [''])[0]
        resolved = _sanitize_client_id(header_value or query_value)
        if resolved:
            return resolved

        # Client id remains preferred; IP fallback is used separately for ownership continuity.
        return ""

    def _decode_optional_admin_payload(self) -> dict | None:
        token = self._get_auth_token()
        if not token:
            return None
        payload = self._decode_jwt(token)
        if not payload:
            return None
        username = payload.get('username')
        if username not in ADMIN_CREDENTIALS:
            return None
        return payload

    def _get_request_actor(self) -> dict:
        admin_payload = self._decode_optional_admin_payload()
        username = admin_payload.get('username') if admin_payload else ''
        client_ip = get_client_ip(self)
        return {
            "clientId": self._get_client_id(),
            "clientIp": client_ip,
            "isAdmin": bool(admin_payload),
            "username": username or "",
        }

    def _stream_status_events(self):
        """Streams realtime status updates using Server-Sent Events."""
        self.close_connection = True  # Release thread after stream ends, prevents keep-alive thread accumulation
        self.send_response(200)
        self.send_header('Content-type', 'text/event-stream')
        self.send_header('Cache-Control', 'no-cache, no-transform')
        self.send_header('Connection', 'keep-alive')
        self._set_cors_headers()
        self.end_headers()

        logger.debug("SSE status stream connected")

        requester = self._get_request_actor()

        last_seen_counter = -1
        last_heartbeat = time.time()

        try:
            while True:
                payload = get_status_payload(requester)
                current_counter = payload.get("statusCounter", -1)

                if current_counter != last_seen_counter:
                    self._send_sse_event("status", payload)
                    last_seen_counter = current_counter

                now = time.time()
                if now - last_heartbeat >= 20:
                    self._send_sse_event("heartbeat", {"ts": int(now)})
                    last_heartbeat = now

                time.sleep(0.5)
        except (BrokenPipeError, ConnectionResetError):
            logger.debug("SSE status stream disconnected")
        except Exception as e:
            logger.warning(f"SSE stream error: {e}")

    def _stream_admin_tracker_events(self, admin_username: str):
        """Streams realtime admin tracker updates using Server-Sent Events."""
        query_params = parse_qs(urlparse(self.path).query)
        skip_initial = query_params.get('skip_initial', ['0'])[0] == '1'

        self.close_connection = True
        self.send_response(200)
        self.send_header('Content-type', 'text/event-stream')
        self.send_header('Cache-Control', 'no-cache, no-transform')
        self.send_header('Connection', 'keep-alive')
        self._set_cors_headers()
        self.end_headers()

        logger.debug(f"SSE admin tracker stream connected for admin: {admin_username} (skip_initial={skip_initial})")

        last_signature = None
        last_heartbeat = time.time()

        try:
            while True:
                with _tracking_data_lock:
                    raw_tracking_json = json.dumps(_tracking_data, ensure_ascii=False)
                current_signature = hashlib.sha256(raw_tracking_json.encode('utf-8')).hexdigest()

                if last_signature is None and skip_initial:
                    last_signature = current_signature
                elif current_signature != last_signature:
                    payload = {"trackingData": json.loads(raw_tracking_json)}
                    self._send_sse_event("trackingData", payload)
                    last_signature = current_signature

                now = time.time()
                if now - last_heartbeat >= 20:
                    self._send_sse_event("heartbeat", {"ts": int(now)})
                    last_heartbeat = now

                time.sleep(0.75)
        except (BrokenPipeError, ConnectionResetError):
            logger.debug(f"SSE admin tracker stream disconnected for admin: {admin_username}")
        except Exception as e:
            logger.warning(f"SSE admin tracker stream error for {admin_username}: {e}")

    def _stream_admin_uptime_events(self, admin_username: str):
        """Streams realtime admin uptime updates using Server-Sent Events."""
        query_params = parse_qs(urlparse(self.path).query)
        skip_initial = query_params.get('skip_initial', ['0'])[0] == '1'
        dedup = query_params.get('dedup', ['0'])[0] == '1'

        self.close_connection = True
        self.send_response(200)
        self.send_header('Content-type', 'text/event-stream')
        self.send_header('Cache-Control', 'no-cache, no-transform')
        self.send_header('Connection', 'keep-alive')
        self._set_cors_headers()
        self.end_headers()

        logger.debug(f"SSE admin uptime stream connected for admin: {admin_username} (skip_initial={skip_initial}, dedup={dedup})")

        last_signature = None
        last_heartbeat = time.time()

        try:
            while True:
                with _uptime_data_lock:
                    _repair_uptime_data_locked()
                    _repair_power_data_locked()
                    current_signature = _build_uptime_signature(_uptime_data)

                if last_signature is None and skip_initial:
                    last_signature = current_signature
                elif current_signature != last_signature:
                    payload = get_uptime_payload(include_power_duplicate=not dedup)
                    self._send_sse_event("uptimeData", payload)
                    last_signature = current_signature

                now = time.time()
                if now - last_heartbeat >= 20:
                    self._send_sse_event("heartbeat", {"ts": int(now)})
                    last_heartbeat = now

                time.sleep(0.75)
        except (BrokenPipeError, ConnectionResetError):
            logger.debug(f"SSE admin uptime stream disconnected for admin: {admin_username}")
        except Exception as e:
            logger.warning(f"SSE admin uptime stream error for {admin_username}: {e}")

    def _stream_admin_auth_events(self):
        """Streams realtime auth validation events for admin clients."""
        self.close_connection = True
        self.send_response(200)
        self.send_header('Content-type', 'text/event-stream')
        self.send_header('Cache-Control', 'no-cache, no-transform')
        self.send_header('Connection', 'keep-alive')
        self._set_cors_headers()
        self.end_headers()

        token = self._get_auth_token()
        if not token:
            self._send_sse_event("authRevoked", {"reason": "missing_token"})
            return

        initial_payload = self._decode_jwt(token)
        if not initial_payload or initial_payload.get('username') not in ADMIN_CREDENTIALS:
            self._send_sse_event("authRevoked", {"reason": "invalid_or_expired_token"})
            return

        admin_username = initial_payload.get('username', 'unknown')
        logger.debug(f"SSE admin auth stream connected for admin: {admin_username}")

        last_heartbeat = time.time()

        try:
            while True:
                active_payload = self._decode_jwt(token)
                if not active_payload or active_payload.get('username') not in ADMIN_CREDENTIALS:
                    self._send_sse_event("authRevoked", {"reason": "session_invalidated"})
                    logger.info(f"SSE admin auth revoked for admin: {admin_username}")
                    break

                now = time.time()
                if now - last_heartbeat >= 15:
                    self._send_sse_event("authHeartbeat", {"ts": int(now)})
                    last_heartbeat = now

                time.sleep(1.0)
        except (BrokenPipeError, ConnectionResetError):
            logger.debug(f"SSE admin auth stream disconnected for admin: {admin_username}")
        except Exception as e:
            logger.warning(f"SSE admin auth stream error for {admin_username}: {e}")

    def _get_auth_token(self):
        """Extracts JWT from Authorization header or SSE query string token."""
        auth_header = self.headers.get('Authorization')
        if auth_header and auth_header.startswith('Bearer '):
            return auth_header.split(' ')[1]

        query_params = parse_qs(urlparse(self.path).query)
        token_from_query = query_params.get('token', [None])[0]
        if token_from_query:
            return token_from_query

        return None

    def _decode_jwt(self, token: str) -> dict | None:
        """Decodes and validates a JWT."""
        with _token_invalidation_lock:
            if token in _invalidated_tokens:
                logger.warning(f"Attempted to use invalidated token: {token[:10]}...")
                return None
        try:
            # Verify the token with the secret key
            decoded_token = jwt.decode(token, JWT_SECRET_KEY, algorithms=["HS256"])
            # Check for expiry if enabled
            if SESSION_TIMEOUT_ENABLED and decoded_token.get('exp'):
                if datetime.datetime.fromtimestamp(decoded_token['exp']) < datetime.datetime.now():
                    logger.warning(f"Expired token used for user: {decoded_token.get('username')}")
                    invalidate_token(token)
                    return None
            return decoded_token
        except jwt.ExpiredSignatureError:
            logger.warning("Expired JWT.")
            invalidate_token(token)
            return None
        except jwt.InvalidTokenError as e:
            logger.debug(f"Invalid JWT: {e}")
            return None
        except Exception as e:
            logger.debug(f"Unexpected error decoding JWT: {e}")
            return None

    def _authenticate_request(self) -> dict | None:
        """
        Authenticates a request by checking for a valid JWT.
        Returns the decoded payload if valid, None otherwise.
        """
        token = self._get_auth_token()
        if not token:
            # Use self.send_api_response for consistency
            self.send_api_response(401, {"message": "Authorization token missing."})
            return None
        
        payload = self._decode_jwt(token)
        if not payload:
            # Use self.send_api_response for consistency
            self.send_api_response(401, {"message": "Invalid or expired token."})
            return None
        
        # Optionally, check if the username exists in ADMIN_CREDENTIALS for extra security
        if payload.get('username') not in ADMIN_CREDENTIALS:
            logger.warning(f"Attempted login with non-existent username in token: {payload.get('username')}")
            # Use self.send_api_response for consistency
            self.send_api_response(401, {"message": "Invalid token (user not found)."})
            return None

        return payload

    def _authenticate_sse_request(self) -> dict | None:
        """
        Authenticates SSE requests using the same JWT validation path,
        returning None and sending 401 headers when invalid.
        """
        token = self._get_auth_token()
        if not token:
            self.send_response(401)
            self._set_cors_headers()
            self.end_headers()
            return None

        payload = self._decode_jwt(token)
        if not payload:
            self.send_response(401)
            self._set_cors_headers()
            self.end_headers()
            return None

        if payload.get('username') not in ADMIN_CREDENTIALS:
            logger.warning(f"Attempted SSE access with non-existent username in token: {payload.get('username')}")
            self.send_response(401)
            self._set_cors_headers()
            self.end_headers()
            return None

        return payload

    def _authorize_master_admin(self, admin_payload: dict) -> bool:
        """Checks if the authenticated admin is a master admin."""
        if admin_payload.get('username') not in MASTER_ADMIN_USERNAMES:
            self.send_api_response(403, {"message": "Forbidden: Only a master admin can perform this action."})
            logger.warning(f"Unauthorized master admin action attempt by '{admin_payload.get('username')}'")
            return False
        return True


    def do_POST(self):
        global _ADS_ENABLED_GLOBALLY, _SHOW_ADS_TO_ADMINS

        # Security gate
        request_path = urlparse(self.path).path
        if not self._validate_request_security(request_path):
            return

        if self.path == '/verify_token':
            try:
                content_length = int(self.headers.get('Content-Length', 0))
                post_body = self.rfile.read(content_length) if content_length > 0 else b'{}'
                payload = json.loads(post_body.decode('utf-8') or '{}')
                token = payload.get('token') or self._get_auth_token()
                if not token:
                    self.send_api_response(400, {"valid": False, "error": "No token provided"})
                    return
                decoded = self._decode_jwt(token)
                if decoded and decoded.get('username') in ADMIN_CREDENTIALS:
                    self.send_api_response(200, {"valid": True, "username": decoded.get('username')})
                else:
                    self.send_api_response(200, {"valid": False, "error": "Invalid or expired token"})
            except Exception as e:
                logger.error(f"Error in /verify_token: {e}")
                self.send_api_response(500, {"valid": False, "error": str(e)})
            return

        if self.path == '/admin_uptime_reconcile':
            admin_payload = self._authenticate_request()
            if not admin_payload:
                return

            try:
                content_length = int(self.headers.get('Content-Length', 0))
                post_body = self.rfile.read(content_length) if content_length > 0 else b'{}'
                payload = json.loads(post_body.decode('utf-8') or '{}')
            except json.JSONDecodeError:
                self.send_api_response(400, {"message": "Invalid JSON payload."})
                return

            raw_segments = payload.get('segments', [])
            if not isinstance(raw_segments, list):
                self.send_api_response(400, {"message": "'segments' must be an array."})
                return

            now_ts = float(time.time())
            appended_events = 0
            accepted_segments = 0

            with _uptime_data_lock:
                for item in raw_segments[:300]:
                    if not isinstance(item, dict):
                        continue
                    try:
                        off_ts = float(item.get('offTs', 0) or 0)
                        on_ts = float(item.get('onTs', 0) or 0)
                    except Exception:
                        continue

                    if off_ts <= 0 or on_ts <= 0 or on_ts <= off_ts:
                        continue

                    # Reject extreme clock skew / unrealistic segments.
                    if on_ts > now_ts + 120:
                        continue
                    if (on_ts - off_ts) > (90 * 24 * 3600):
                        continue

                    accepted_segments += 1
                    if _append_uptime_event_if_missing_locked(
                        status='off',
                        reason='frontend_sse_disconnect',
                        event_ts=off_ts,
                    ):
                        appended_events += 1
                    if _append_uptime_event_if_missing_locked(
                        status='on',
                        reason='frontend_sse_reconnect',
                        event_ts=on_ts,
                    ):
                        appended_events += 1

                if appended_events > 0:
                    _repair_uptime_data_locked(now_ts=now_ts)
                    _save_uptime_data_locked()
                uptime_snapshot = _safe_uptime_snapshot_locked()

            self.send_api_response(200, {
                "ok": True,
                "acceptedSegments": accepted_segments,
                "appendedEvents": appended_events,
                "uptimeData": uptime_snapshot,
            })
            return

        if self.path == '/admin_tracker_land':
            admin_payload = self._authenticate_request()
            if not admin_payload:
                return
            try:
                content_length = int(self.headers.get('Content-Length', 0))
                post_body = self.rfile.read(content_length) if content_length > 0 else b'{}'
                payload = json.loads(post_body.decode('utf-8') or '{}')
            except json.JSONDecodeError:
                self.send_api_response(400, {"message": "Invalid JSON payload."})
                return

            session_id = str(payload.get('sessionId', '')).strip()
            if not session_id:
                self.send_api_response(400, {"message": "sessionId is required."})
                return

            source_ip = self.client_address[0] if self.client_address else 'unknown-ip'
            _record_admin_tracker_landing_once(
                session_id=session_id,
                admin_username=admin_payload.get('username', 'unknown'),
                source_ip=source_ip,
            )
            self.send_api_response(200, {"ok": True})
            return

        if self.path == '/upload_chunk':
            try:
                form, form_error = parse_multipart_form(self)
                if form_error:
                    self.send_api_response(400, {"success": False, "message": form_error})
                    return

                upload_id = sanitize_chunk_upload_id(form['upload_id'].value if 'upload_id' in form else '')
                if not upload_id:
                    self.send_api_response(400, {"success": False, "message": "Invalid or missing upload_id."})
                    return

                if 'chunk' not in form or getattr(form['chunk'], 'file', None) is None:
                    self.send_api_response(400, {"success": False, "message": "Missing chunk file payload."})
                    return

                try:
                    chunk_index = int(form['chunk_index'].value)
                    total_chunks = int(form['total_chunks'].value)
                except Exception:
                    self.send_api_response(400, {"success": False, "message": "Invalid chunk index metadata."})
                    return

                if chunk_index < 0 or total_chunks <= 0 or chunk_index >= total_chunks:
                    self.send_api_response(400, {"success": False, "message": "Chunk index out of bounds."})
                    return

                raw_filename = form['original_filename'].value if 'original_filename' in form else ''
                original_filename = sanitize_filename_value(raw_filename, fallback_prefix="chunk_upload")

                upload_dir = os.path.join(CHUNK_UPLOAD_SUBDIRECTORY, upload_id)
                os.makedirs(upload_dir, exist_ok=True)

                chunk_path = os.path.join(upload_dir, f"chunk_{chunk_index:06d}.part")
                chunk_field = form['chunk']
                if hasattr(chunk_field.file, 'seek'):
                    chunk_field.file.seek(0)
                with open(chunk_path, 'wb') as chunk_out:
                    shutil.copyfileobj(chunk_field.file, chunk_out)

                metadata_path = os.path.join(upload_dir, 'metadata.json')
                metadata = {
                    "upload_id": upload_id,
                    "original_filename": original_filename,
                    "total_chunks": total_chunks,
                    "updated_at": time.time()
                }
                with open(metadata_path, 'w', encoding='utf-8') as metadata_file:
                    json.dump(metadata, metadata_file)

                received_chunks = len([name for name in os.listdir(upload_dir) if name.startswith('chunk_') and name.endswith('.part')])
                percent = int((received_chunks / max(total_chunks, 1)) * 100)
                set_processing_status(f"Uploading: chunks {received_chunks}/{total_chunks} ({percent}%)")
                self.send_api_response(200, {
                    "success": True,
                    "upload_id": upload_id,
                    "chunk_index": chunk_index,
                    "total_chunks": total_chunks,
                    "received_chunks": received_chunks
                })
            except Exception as e:
                logger.error(f"Error handling chunk upload: {e}", exc_info=True)
                self.send_api_response(500, {"success": False, "message": f"Chunk upload failed: {e}"})
            return

        if self.path == '/complete_chunked_upload':
            try:
                with _benchmark_lock:
                    if _benchmark_in_progress:
                        self.send_api_response(429, {
                            "message": "📊 Running quality benchmark (VMAF/SSIM/PSNR)... New uploads blocked until complete.",
                            "benchmarkInProgress": True
                        })
                        return

                content_length = int(self.headers.get('Content-Length', 0))
                raw_body = self.rfile.read(content_length) if content_length > 0 else b'{}'
                payload = json.loads(raw_body.decode('utf-8') or '{}')

                upload_id = sanitize_chunk_upload_id(payload.get('upload_id', ''))
                if not upload_id:
                    self.send_api_response(400, {"success": False, "message": "Invalid or missing upload_id."})
                    return

                upload_dir = os.path.join(CHUNK_UPLOAD_SUBDIRECTORY, upload_id)
                metadata_path = os.path.join(upload_dir, 'metadata.json')
                if not os.path.isdir(upload_dir) or not os.path.exists(metadata_path):
                    self.send_api_response(404, {"success": False, "message": "Upload session not found or expired."})
                    return

                with open(metadata_path, 'r', encoding='utf-8') as metadata_file:
                    metadata = json.load(metadata_file)

                total_chunks = int(metadata.get('total_chunks', 0))
                if total_chunks <= 0:
                    self.send_api_response(400, {"success": False, "message": "Invalid upload metadata."})
                    return

                missing_chunks = []
                for i in range(total_chunks):
                    if not os.path.exists(os.path.join(upload_dir, f"chunk_{i:06d}.part")):
                        missing_chunks.append(i)
                if missing_chunks:
                    self.send_api_response(400, {
                        "success": False,
                        "message": f"Upload incomplete: missing {len(missing_chunks)} chunk(s).",
                        "missingChunks": missing_chunks[:10]
                    })
                    return

                original_filename = sanitize_filename_value(metadata.get('original_filename', ''), fallback_prefix="chunk_upload")
                assembled_input_path = os.path.join(INPUT_SUBDIRECTORY, original_filename)
                assembled_input_dir = os.path.dirname(assembled_input_path) or INPUT_SUBDIRECTORY
                os.makedirs(assembled_input_dir, exist_ok=True)
                if os.path.exists(assembled_input_path):
                    stem, ext = os.path.splitext(original_filename)
                    assembled_input_path = os.path.join(INPUT_SUBDIRECTORY, f"{stem}_{int(time.time())}{ext or '.mp4'}")

                with open(assembled_input_path, 'wb') as assembled_file:
                    for i in range(total_chunks):
                        chunk_path = os.path.join(upload_dir, f"chunk_{i:06d}.part")
                        with open(chunk_path, 'rb') as chunk_file:
                            shutil.copyfileobj(chunk_file, assembled_file)

                try:
                    shutil.rmtree(upload_dir)
                except Exception as cleanup_error:
                    logger.warning(f"Could not clean chunk upload dir {upload_dir}: {cleanup_error}")

                client_ip = get_client_ip(self)
                geolocation_info = get_geolocation_data(client_ip)
                requester = self._get_request_actor()

                if not requester.get("isAdmin") and not requester.get("clientId"):
                    self.send_api_response(400, {
                        "success": False,
                        "message": "Missing client identity. Refresh the page and retry.",
                    })
                    return

                roi_params = None
                if str(payload.get('roi_enabled', '')).lower() == 'true':
                    roi_params = {
                        'roi_enabled': 'true',
                        'roi_x': str(payload.get('roi_x', '0')),
                        'roi_y': str(payload.get('roi_y', '0')),
                        'roi_width': str(payload.get('roi_width', '1')),
                        'roi_height': str(payload.get('roi_height', '1')),
                        'roi_show_overlay': 'false',
                        'roi_overlay_opacity': '0'
                    }

                allowed_classes = None
                allowed_classes_raw = payload.get('allowed_classes')
                if isinstance(allowed_classes_raw, list):
                    allowed_classes = [str(item).strip() for item in allowed_classes_raw if str(item).strip()]
                elif isinstance(allowed_classes_raw, str) and allowed_classes_raw.strip():
                    allowed_classes = [c.strip() for c in allowed_classes_raw.split(',') if c.strip()]

                confidence_threshold = None
                if payload.get('confidence_threshold') is not None:
                    try:
                        conf_val = float(payload.get('confidence_threshold'))
                        if 0.0 < conf_val < 1.0:
                            confidence_threshold = conf_val
                    except (ValueError, TypeError):
                        pass

                class WebProgressReporter:
                    async def edit_text(self, message):
                        set_processing_status(message)

                main_loop = self.server.main_asyncio_loop
                job_id, _, schedule_error = _schedule_processing_job(
                    main_loop,
                    process_video_unified(
                        assembled_input_path,
                        is_file_upload=True,
                        progress_message_obj=WebProgressReporter(),
                        telegram_context=None,
                        client_ip=client_ip,
                        geolocation_info=geolocation_info,
                        roi_params=roi_params,
                        original_filename=original_filename,
                        allowed_classes=allowed_classes,
                        confidence_threshold=confidence_threshold
                    ),
                    "complete_chunked_upload",
                    owner_client_id=requester.get("clientId", ""),
                    owner_client_ip=requester.get("clientIp", ""),
                    owner_username=requester.get("username", ""),
                    owner_is_admin=requester.get("isAdmin", False),
                    owner_source="web",
                )

                if schedule_error:
                    if os.path.exists(assembled_input_path):
                        try:
                            os.remove(assembled_input_path)
                        except OSError:
                            pass
                    self.send_api_response(500, {
                        "success": False,
                        "message": schedule_error,
                    })
                    return

                queue_snapshot = _snapshot_processing_queue(
                    requester_client_id=requester.get("clientId", ""),
                    requester_client_ip=requester.get("clientIp", ""),
                )
                requester_position = int(queue_snapshot.get("requesterQueuePosition") or 0)
                queued = requester_position > 1
                queue_message = queue_snapshot.get("queueStatusLine") or ""

                self.send_api_response(200, {
                    "success": True,
                    "message": (
                        f"Chunked upload accepted. {queue_message}"
                        if queue_message else
                        "Chunked upload accepted and processing initiated."
                    ),
                    "jobId": job_id,
                    "queued": queued,
                    "queuePosition": requester_position,
                    "queueWaitingCount": queue_snapshot.get("waitingCount", 0),
                    "queueEstimatedWaitSeconds": queue_snapshot.get("requesterEstimatedWaitSeconds", 0),
                })
            except json.JSONDecodeError:
                self.send_api_response(400, {"success": False, "message": "Invalid JSON payload."})
            except Exception as e:
                logger.error(f"Error finalizing chunked upload: {e}", exc_info=True)
                self.send_api_response(500, {"success": False, "message": f"Failed to finalize chunked upload: {e}"})
            return

        if self.path == '/process_web_video':
            try:
                with _benchmark_lock:
                    if _benchmark_in_progress:
                        self.send_api_response(429, {
                            "message": "📊 Running quality benchmark (VMAF/SSIM/PSNR)... New uploads blocked until complete.",
                            "benchmarkInProgress": True
                        })
                        return

                client_ip = get_client_ip(self)
                geolocation_info = get_geolocation_data(client_ip)
                requester = self._get_request_actor()

                if not requester.get("isAdmin") and not requester.get("clientId"):
                    self.send_api_response(400, {
                        "message": "Missing client identity. Refresh the page and retry."
                    })
                    return

                logger.info(f"Request from IP: {client_ip}, Geo: {geolocation_info}")

                form, form_error = parse_multipart_form(self)
                if form_error:
                    self.send_api_response(400, {"message": form_error})
                    return
                
                video_url = None
                video_file = None
                preview_session_id = None
                cached_video_path = None
                cached_original_filename = None  # Store original filename from preview session

                # Check for preview session first (video already downloaded/uploaded)
                if 'preview_session_id' in form:
                    preview_session_id = form['preview_session_id'].value
                    session = get_preview_session(preview_session_id)
                    if session and os.path.exists(session['video_path']):
                        cached_video_path = session['video_path']
                        cached_original_filename = session.get('original_filename')
                        mark_preview_session_used(preview_session_id)
                        logger.info(f"Using cached preview video: {cached_video_path} (original: {cached_original_filename})")
                    else:
                        logger.warning(f"Preview session {preview_session_id} not found or expired, falling back to regular upload/url")

                # Only require video_url or video_file if we don't have a cached video from preview session.
                # Prefer file when both fields are present (many forms always send an empty video_url).
                if not cached_video_path:
                    if 'video_file' in form:
                        video_file = form['video_file']
                        if getattr(video_file, 'file', None) is not None:
                            logger.info(f"Received uploaded file from web: {getattr(video_file, 'filename', '') or '<unnamed upload>'}")
                        else:
                            video_file = None

                    if video_file is None and 'video_url' in form:
                        video_url = (form['video_url'].value or "").strip()
                        if video_url:
                            logger.info(f"Received video URL from web: {video_url}")

                    if video_file is None and not video_url:
                        if preview_session_id:
                            self.send_api_response(400, {"message": "Preview session expired. Please re-attach the video or refresh ROI preview."})
                        else:
                            self.send_api_response(400, {"message": "No video URL or file provided."})
                        return
                else:
                    # For cached videos, check if fallback URL/file is provided
                    if 'video_url' in form:
                        video_url = form['video_url'].value
                        logger.info(f"Received fallback video URL (not used, using cached): {video_url}")
                    elif 'video_file' in form:
                        video_file = form['video_file']
                        logger.info(f"Received fallback video file (not used, using cached): {getattr(video_file, 'filename', 'unknown')}")

                roi_params = None
                if 'roi_enabled' in form and form['roi_enabled'].value.lower() == 'true':
                    roi_params = {
                        'roi_enabled': 'true',
                        'roi_x': form['roi_x'].value if 'roi_x' in form else '0',
                        'roi_y': form['roi_y'].value if 'roi_y' in form else '0',
                        'roi_width': form['roi_width'].value if 'roi_width' in form else '1',
                        'roi_height': form['roi_height'].value if 'roi_height' in form else '1',
                        'roi_show_overlay': 'false',  # Disabled - no overlay in output
                        'roi_overlay_opacity': '0'
                    }
                    logger.info(f"ROI enabled: x={roi_params['roi_x']}, y={roi_params['roi_y']}, "
                               f"w={roi_params['roi_width']}, h={roi_params['roi_height']}")

                allowed_classes = None
                if 'allowed_classes' in form:
                    # Expecting comma-separated string e.g. "person,car,dog"
                    classes_str = form['allowed_classes'].value
                    if classes_str:
                         allowed_classes = [c.strip() for c in classes_str.split(',') if c.strip()]
                         logger.info(f"Custom allowed classes from web: {allowed_classes}")

                confidence_threshold = None
                if 'confidence_threshold' in form:
                    try:
                        conf_val = float(form['confidence_threshold'].value)
                        # Basic validation
                        if 0.0 < conf_val < 1.0:
                            confidence_threshold = conf_val
                            logger.info(f"Custom confidence threshold from web: {confidence_threshold}")
                    except ValueError:
                        logger.warning("Invalid confidence_threshold value provided.")

                class WebProgressReporter:
                    """A dummy reporter for web progress that updates the global status."""
                    async def edit_text(self, message):
                        set_processing_status(message)

                web_progress_reporter_instance = WebProgressReporter()

                main_loop = self.server.main_asyncio_loop
                
                # Determine the video source and whether it's a file upload
                is_file_upload = False
                video_source = None
                
                if cached_video_path:
                    # Use the cached video from preview session
                    video_source = cached_video_path
                    is_file_upload = True  # Treat cached file as a file upload
                    logger.info(f"Processing with cached video: {cached_video_path}")
                elif video_file is not None and getattr(video_file, 'file', None) is not None:
                    video_source = persist_uploaded_field_to_input(video_file, fallback_prefix="web_upload")
                    is_file_upload = True
                else:
                    video_source = video_url

                original_upload_filename = None
                if video_file is not None:
                    original_upload_filename = (getattr(video_file, 'filename', '') or '').strip() or None
                if cached_original_filename:
                    original_upload_filename = cached_original_filename

                job_id, _, schedule_error = _schedule_processing_job(
                    main_loop,
                    process_video_unified(
                        video_source,
                        is_file_upload=is_file_upload,
                        progress_message_obj=web_progress_reporter_instance,
                        telegram_context=None,
                        client_ip=client_ip,  # Pass client IP
                        geolocation_info=geolocation_info,  # Pass geolocation info
                        roi_params=roi_params,  # Pass ROI parameters
                        original_filename=original_upload_filename,
                        allowed_classes=allowed_classes,
                        confidence_threshold=confidence_threshold
                    ),
                    "process_web_video",
                    owner_client_id=requester.get("clientId", ""),
                    owner_client_ip=requester.get("clientIp", ""),
                    owner_username=requester.get("username", ""),
                    owner_is_admin=requester.get("isAdmin", False),
                    owner_source="web",
                )

                if schedule_error:
                    if not cached_video_path and isinstance(video_source, str) and os.path.exists(video_source):
                        try:
                            os.remove(video_source)
                        except OSError:
                            pass
                    self.send_api_response(500, {
                        "message": schedule_error,
                    })
                    return

                queue_snapshot = _snapshot_processing_queue(
                    requester_client_id=requester.get("clientId", ""),
                    requester_client_ip=requester.get("clientIp", ""),
                )
                requester_position = int(queue_snapshot.get("requesterQueuePosition") or 0)
                queued = requester_position > 1
                queue_message = queue_snapshot.get("queueStatusLine") or ""

                self.send_api_response(200, {
                    "message": (
                        f"Request accepted. {queue_message}"
                        if queue_message else
                        "Processing initiated. Check GitHub Pages for updates."
                    ),
                    "jobId": job_id,
                    "queued": queued,
                    "queuePosition": requester_position,
                    "queueWaitingCount": queue_snapshot.get("waitingCount", 0),
                    "queueEstimatedWaitSeconds": queue_snapshot.get("requesterEstimatedWaitSeconds", 0),
                })

            except Exception as e:
                logger.error(f"Error handling web video processing: {e}", exc_info=True)
                self.send_api_response(500, {"message": f"Server error: {e}"})
        
        elif self.path == '/get_video_preview':
            # Endpoint to get a preview frame for ROI selection
            # Works with both uploaded files and URLs
            try:
                os.makedirs(PREVIEW_SUBDIRECTORY, exist_ok=True)
                form, form_error = parse_multipart_form(self)
                if form_error:
                    self.send_api_response(400, {"success": False, "message": form_error})
                    return
                
                video_url = None
                video_file = None
                preview_session_id = None
                
                if 'preview_session_id' in form:
                    preview_session_id = form['preview_session_id'].value
                    session = get_preview_session(preview_session_id)
                    if session and os.path.exists(session['video_path']):
                        # Session exists, extract frame from existing video
                        video_path = session['video_path']
                        frame_path = os.path.join(PREVIEW_SUBDIRECTORY, f"{preview_session_id}_frame.jpg")
                        
                        if extract_video_frame(video_path, frame_path):
                            with open(frame_path, 'rb') as f:
                                frame_data = base64.b64encode(f.read()).decode('utf-8')
                            os.remove(frame_path)
                            
                            self.send_api_response(200, {
                                "success": True,
                                "preview_session_id": preview_session_id,
                                "frame": f"data:image/jpeg;base64,{frame_data}",
                                "message": "Preview frame extracted successfully"
                            })
                        else:
                            self.send_api_response(500, {"success": False, "message": "Failed to extract frame from video"})
                        return
                    else:
                        # Session expired or invalid, need new upload/download
                        pass
                
                if 'video_file' in form:
                    video_file = form['video_file']
                    if getattr(video_file, 'file', None) is not None:
                        logger.info(f"Preview request for uploaded file: {getattr(video_file, 'filename', '') or '<unnamed upload>'}")
                    else:
                        video_file = None

                if video_file is None and 'video_url' in form:
                    video_url = (form['video_url'].value or "").strip()
                    if video_url:
                        logger.info(f"Preview request for URL: {video_url}")

                if video_file is None and not video_url:
                    self.send_api_response(400, {"success": False, "message": "No video URL or file provided."})
                    return
                
                # Generate a new session ID
                new_session_id = str(uuid.uuid4())
                video_title = None  # Will store the video title from yt-dlp (only for URLs)
                
                if video_file is not None and getattr(video_file, 'file', None) is not None:
                    input_filename = resolve_uploaded_filename(video_file, fallback_prefix="preview_upload")
                    # Use session ID in filename to make it unique
                    safe_filename = f"{new_session_id}_{input_filename}"
                    local_video_path = os.path.join(PREVIEW_SUBDIRECTORY, safe_filename)
                    
                    try:
                        os.makedirs(PREVIEW_SUBDIRECTORY, exist_ok=True)
                        if hasattr(video_file.file, "seek"):
                            video_file.file.seek(0)
                        with open(local_video_path, 'wb') as f:
                            shutil.copyfileobj(video_file.file, f)
                        logger.info(f"Preview file saved to: {local_video_path}")
                    except Exception as e:
                        logger.error(f"Error saving preview file: {e}")
                        self.send_api_response(500, {"success": False, "message": f"Failed to save uploaded file: {e}"})
                        return
                else:
                    local_video_path = os.path.join(PREVIEW_SUBDIRECTORY, f"{new_session_id}_downloaded")
                    
                    try:
                        ytdlp_bin = _resolve_ytdlp_executable()
                        ytdlp_env = _ytdlp_subprocess_env()
                        runtime_args = _build_ytdlp_runtime_args()
                        strategies = _ytdlp_attempt_strategies(video_url)

                        # Try to get the video title for a cleaner filename
                        title_cmd = [
                            ytdlp_bin,
                            "--no-update",
                            "--no-playlist",
                            "--print", "title",
                            "--no-warnings",
                            *runtime_args,
                            video_url
                        ]
                        title_result = subprocess.run(title_cmd, capture_output=True, text=True, timeout=30, env=ytdlp_env, cwd=BASE_DIR)
                        if title_result.returncode == 0 and title_result.stdout.strip():
                            video_title = title_result.stdout.strip().splitlines()[0].strip()
                            video_title = re.sub(r'[\\/:*?"<>|]', '_', video_title)[:100]
                            logger.info(f"Got video title from yt-dlp: {video_title}")

                        # Download highest available quality (4K when available) across fallback client strategies
                        result = None
                        downloaded_files = []
                        for strategy_name, extra_flags in strategies:
                            _cleanup_partial_ytdlp_files(local_video_path)
                            download_cmd = [
                                ytdlp_bin,
                                "--no-update",
                                "--no-playlist",
                                "-f", YTDLP_BEST_4K_FORMAT,
                                "-S", YTDLP_BEST_4K_SORT,
                                "--merge-output-format", "mp4",
                                "-o", f"{local_video_path}.%(ext)s",
                                "--retries", "3",
                                "--fragment-retries", "3",
                                *runtime_args,
                                *extra_flags,
                                video_url
                            ]
                            logger.info(f"Downloading video for preview ({strategy_name}): {' '.join(download_cmd)}")
                            result = subprocess.run(download_cmd, capture_output=True, text=True, timeout=300, env=ytdlp_env, cwd=BASE_DIR)
                            if result.returncode == 0:
                                downloaded_files = [
                                    f for f in os.listdir(PREVIEW_SUBDIRECTORY)
                                    if f.startswith(f"{new_session_id}_downloaded")
                                    and not f.endswith('.part')
                                    and not f.endswith('.ytdl')
                                ]
                                if downloaded_files:
                                    break
                            logger.warning(f"Preview yt-dlp ({strategy_name}) failed: {(result.stderr or '')[:220]}")

                        if not downloaded_files:
                            err_text = (result.stderr if result else '') or 'Download failed across fallback strategies.'
                            logger.error(f"yt-dlp preview failed: {err_text}")
                            self.send_api_response(400, {"success": False, "message": f"Failed to download video: {err_text[:200]}"})
                            return

                        local_video_path = os.path.join(PREVIEW_SUBDIRECTORY, downloaded_files[0])
                        logger.info(f"Video downloaded for preview: {local_video_path}")
                        
                    except subprocess.TimeoutExpired:
                        self.send_api_response(408, {"success": False, "message": "Video download timed out. Try a shorter video."})
                        return
                    except Exception as e:
                        logger.error(f"Error downloading video: {e}")
                        self.send_api_response(500, {"success": False, "message": f"Failed to download video: {e}"})
                        return
                
                original_fn = None
                if video_file is not None:
                    # File upload - preserve original name when present; fallback if multipart filename is missing.
                    original_fn = resolve_uploaded_filename(video_file, fallback_prefix="preview_upload")
                elif video_url:
                    # URL download - use video_title from yt-dlp if available, otherwise extract from URL
                    if video_title:
                        # Use the video title we got from yt-dlp (already sanitized)
                        original_fn = f"{video_title}.mp4"
                        logger.info(f"Using yt-dlp video title for filename: {original_fn}")
                    else:
                        # Fallback: extract filename from URL or use a sanitized version
                        # urlparse, unquote, parse_qs already imported at module level
                        parsed_url = urlparse(video_url)
                        url_path = unquote(parsed_url.path)
                        url_filename = os.path.basename(url_path)
                        
                        # Try to extract YouTube video ID from various URL formats
                        youtube_video_id = None
                        hostname = parsed_url.netloc.lower()
                        
                        if 'youtube.com' in hostname or 'youtu.be' in hostname:
                            if 'youtu.be' in hostname:
                                # Short URL format: youtu.be/VIDEO_ID
                                youtube_video_id = url_path.strip('/')
                            elif '/watch' in url_path:
                                # Standard watch URL: youtube.com/watch?v=VIDEO_ID
                                query_params = parse_qs(parsed_url.query)
                                youtube_video_id = query_params.get('v', [None])[0]
                            elif '/embed/' in url_path or '/v/' in url_path:
                                # Embed URL: youtube.com/embed/VIDEO_ID or /v/VIDEO_ID
                                youtube_video_id = url_path.split('/')[-1]
                            elif '/shorts/' in url_path:
                                # Shorts URL: youtube.com/shorts/VIDEO_ID
                                youtube_video_id = url_path.split('/shorts/')[-1].split('?')[0]
                            
                            if youtube_video_id:
                                youtube_video_id = youtube_video_id.split('?')[0].split('&')[0]
                                original_fn = f"youtube_{youtube_video_id}.mp4"
                                logger.info(f"Extracted YouTube video ID: {youtube_video_id}")
                        
                        # If not YouTube or couldn't extract ID, use generic fallback
                        if not original_fn:
                            if url_filename and '.' in url_filename:
                                original_fn = url_filename
                            else:
                                # Fallback: use the domain + timestamp as filename
                                original_fn = f"{parsed_url.netloc.replace('.', '_')}_{int(time.time())}.mp4"
                        logger.info(f"Extracted original filename from URL: {original_fn}")
                session_id = create_preview_session(local_video_path, original_fn)
                
                frame_path = os.path.join(PREVIEW_SUBDIRECTORY, f"{session_id}_frame.jpg")
                
                if extract_video_frame(local_video_path, frame_path):
                    with open(frame_path, 'rb') as f:
                        frame_data = base64.b64encode(f.read()).decode('utf-8')
                    os.remove(frame_path)
                    
                    self.send_api_response(200, {
                        "success": True,
                        "preview_session_id": session_id,
                        "frame": f"data:image/jpeg;base64,{frame_data}",
                        "message": "Preview frame extracted successfully"
                    })
                else:
                    if os.path.exists(local_video_path):
                        os.remove(local_video_path)
                    remove_preview_session(session_id)
                    self.send_api_response(500, {"success": False, "message": "Failed to extract frame from video"})
                    
            except Exception as e:
                logger.error(f"Error handling video preview: {e}", exc_info=True)
                self.send_api_response(500, {"success": False, "message": f"Server error: {e}"})
        
        elif self.path == '/cancel_preview':
            # Endpoint to cancel a preview session and clean up the file
            try:
                content_length = int(self.headers['Content-Length'])
                post_body = self.rfile.read(content_length)
                data = json.loads(post_body.decode('utf-8'))
                session_id = data.get('preview_session_id')
                
                if not session_id:
                    self.send_api_response(400, {"success": False, "message": "preview_session_id is required"})
                    return
                
                session = get_preview_session(session_id)
                if session:
                    video_path = session['video_path']
                    if os.path.exists(video_path):
                        os.remove(video_path)
                        logger.info(f"Cancelled preview, deleted: {video_path}")
                    remove_preview_session(session_id)
                    self.send_api_response(200, {"success": True, "message": "Preview cancelled and cleaned up"})
                else:
                    self.send_api_response(404, {"success": False, "message": "Preview session not found"})
                    
            except Exception as e:
                logger.error(f"Error cancelling preview: {e}", exc_info=True)
                self.send_api_response(500, {"success": False, "message": f"Server error: {e}"})

        elif self.path == '/cancel_video_processing':
            # Cancels active processing and benchmark tasks while keeping server runtime alive.
            try:
                content_length = int(self.headers.get('Content-Length', 0))
                post_body = self.rfile.read(content_length) if content_length > 0 else b'{}'
                data = json.loads(post_body.decode('utf-8') or '{}')
                requested_job_id = (data.get('job_id') or "").strip() or None

                active_job_snapshot = _snapshot_active_processing_job()
                requester = self._get_request_actor()
                tracked_before = _snapshot_async_processes()
                logger.info(
                    f"Cancel requested by client. requested_job_id={requested_job_id}, "
                    f"active_job={active_job_snapshot.get('jobId')}, active={active_job_snapshot.get('isActive')}"
                )
                logger.debug(
                    "Tracked subprocesses before cancel: "
                    + ", ".join(
                        [f"{item.get('label')} pid={item.get('pid')}" for item in tracked_before]
                    ) if tracked_before else "Tracked subprocesses before cancel: <none>"
                )

                if active_job_snapshot.get("isActive") and not _can_requester_cancel_active_job(active_job_snapshot, requester):
                    logger.warning(
                        "Cancel denied: requester is not owner/admin. "
                        f"requester_client_id={requester.get('clientId')}, requester_admin={requester.get('isAdmin')}, "
                        f"owner_client_id={active_job_snapshot.get('ownerClientId')}, owner_admin={active_job_snapshot.get('ownerIsAdmin')}"
                    )
                    self.send_api_response(403, {
                        "success": False,
                        "message": "Only the job owner or an admin can cancel this processing job.",
                        "processingActive": True,
                        "activeProcessingJobId": active_job_snapshot.get("jobId", ""),
                        "canCancelActiveJob": False,
                    })
                    return

                emergency_kills = _emergency_kill_registered_processes_sync()

                processing_cancel = _cancel_processing_job(requested_job_id)

                benchmark_cancelled = _cancel_active_benchmark_task(self.server.main_asyncio_loop)

                terminated_subprocesses_sync = _terminate_registered_async_processes_sync()

                terminate_future = asyncio.run_coroutine_threadsafe(
                    _terminate_all_registered_async_processes(),
                    self.server.main_asyncio_loop
                )
                terminated_subprocesses_async = 0
                try:
                    terminated_subprocesses_async = int(terminate_future.result(timeout=4))
                except Exception as terminate_error:
                    logger.warning(f"Subprocess termination wait failed during cancel: {terminate_error}")
                terminated_subprocesses = max(terminated_subprocesses_sync, terminated_subprocesses_async)
                tracked_after = _snapshot_async_processes()
                fallback_family_kills = 0
                if tracked_after:
                    fallback_family_kills = _force_kill_registered_process_families_sync()
                    tracked_after = _snapshot_async_processes()
                logger.debug(
                    "Tracked subprocesses after cancel: "
                    + ", ".join(
                        [f"{item.get('label')} pid={item.get('pid')}" for item in tracked_after]
                    ) if tracked_after else "Tracked subprocesses after cancel: <none>"
                )
                if fallback_family_kills:
                    terminated_subprocesses = max(terminated_subprocesses, fallback_family_kills)
                if emergency_kills:
                    terminated_subprocesses = max(terminated_subprocesses, emergency_kills)

                summary_job_id = processing_cancel.get("jobId") or active_job_snapshot.get("jobId") or requested_job_id or "unknown"
                logger.info(
                    f"[AISC] CANCEL OK | job={summary_job_id} | stopped={terminated_subprocesses} | ready=1"
                )

                if not processing_cancel.get("ok") and not benchmark_cancelled:
                    self.send_api_response(404, {
                        "success": False,
                        "message": "No active processing or benchmark job found.",
                        "terminatedSubprocesses": terminated_subprocesses,
                    })
                    return

                self.send_api_response(200, {
                    "success": True,
                    "message": f"Processing cancelled for job {summary_job_id}. System is ready for the next video.",
                    "processing": processing_cancel,
                    "benchmarkCancelled": benchmark_cancelled,
                    "terminatedSubprocesses": terminated_subprocesses,
                })
            except json.JSONDecodeError:
                self.send_api_response(400, {"success": False, "message": "Invalid JSON payload."})
            except Exception as e:
                logger.error(f"Error cancelling active processing: {e}", exc_info=True)
                self.send_api_response(500, {"success": False, "message": f"Server error: {e}"})
        
        elif self.path == '/delete_video':  # New endpoint for video deletion (protected)
            admin_payload = self._authenticate_request()
            if not admin_payload: return  # _authenticate_request already sent response

            try:
                content_length = int(self.headers['Content-Length'])
                post_body = self.rfile.read(content_length)
                data = json.loads(post_body.decode('utf-8'))
                file_id = data.get('googleDriveFileId')
                commit_sha = data.get('commitSha')
                video_title = data.get('videoTitle')
                video_timestamp = data.get('videoTimestamp')

                if not any([file_id, commit_sha, video_title]):
                    self.send_api_response(400, {"message": "At least one identifier is required for deletion (googleDriveFileId, commitSha, or videoTitle)."})
                    return

                logger.info(
                    f"Received delete request from admin '{admin_payload.get('username')}': "
                    f"file_id={file_id}, commit_sha={commit_sha}, title={video_title}, timestamp={video_timestamp}"
                )
                
                class WebProgressReporter:
                    async def edit_text(self, message):
                        set_processing_status(message)

                status_ref = file_id or commit_sha or video_title or "unknown"
                queue_position = _enqueue_delete_request({
                    "file_id": file_id,
                    "commit_sha": commit_sha,
                    "video_title": video_title,
                    "video_timestamp": video_timestamp,
                    "status_ref": status_ref,
                    "reporter": WebProgressReporter(),
                })

                set_processing_status(
                    f"Queued deletion for video reference: {status_ref} (queue position {queue_position})."
                )

                main_loop = self.server.main_asyncio_loop
                if _try_start_delete_worker():
                    delete_future = asyncio.run_coroutine_threadsafe(
                        self._process_delete_queue(),
                        main_loop
                    )
                    delete_future.add_done_callback(lambda future: _log_scheduled_future_error(future, "delete_video_queue_worker"))

                self.send_api_response(
                    200,
                    {
                        "message": f"Deletion queued for video reference: {status_ref}.",
                        "queuePosition": queue_position,
                    }
                )

            except json.JSONDecodeError:
                self.send_api_response(400, {"message": "Invalid JSON payload."})
            except Exception as e:
                logger.error(f"Error handling video deletion: {e}", exc_info=True)
                self.send_api_response(500, {"message": f"Server error during deletion: {e}"})
        elif self.path == '/benchmark_data/delete_records':
            admin_payload = self._authenticate_request()
            if not admin_payload:
                return

            try:
                with _benchmark_lock:
                    if _benchmark_in_progress:
                        self.send_api_response(409, {
                            "message": "Cannot delete benchmark records while benchmark run is in progress.",
                            "benchmarkInProgress": True
                        })
                        return

                content_length = int(self.headers.get('Content-Length', 0))
                post_body = self.rfile.read(content_length) if content_length > 0 else b'{}'
                data = json.loads(post_body.decode('utf-8') or '{}')

                raw_indices = data.get('recordIndices')
                if not isinstance(raw_indices, list) or not raw_indices:
                    self.send_api_response(400, {"message": "'recordIndices' must be a non-empty array."})
                    return

                sanitized_indices = []
                for value in raw_indices:
                    try:
                        idx = int(value)
                    except (TypeError, ValueError):
                        continue
                    if idx >= 0:
                        sanitized_indices.append(idx)
                unique_indices = sorted(set(sanitized_indices))

                if not unique_indices:
                    self.send_api_response(400, {"message": "No valid record indices provided for deletion."})
                    return

                records = []
                if os.path.exists('benchmark_data.json'):
                    with open('benchmark_data.json', 'r', encoding='utf-8') as benchmark_file:
                        loaded = json.load(benchmark_file)
                    if isinstance(loaded, dict) and isinstance(loaded.get('records'), list):
                        records = loaded.get('records', [])
                    elif isinstance(loaded, list):
                        records = loaded

                if not records:
                    self.send_api_response(404, {"message": "No benchmark records available to delete."})
                    return

                max_index = len(records) - 1
                valid_indices = [idx for idx in unique_indices if idx <= max_index]
                if not valid_indices:
                    self.send_api_response(400, {"message": "Selected record indices are out of bounds."})
                    return

                index_set = set(valid_indices)
                remaining_records = [record for i, record in enumerate(records) if i not in index_set]
                deleted_count = len(records) - len(remaining_records)

                if deleted_count <= 0:
                    self.send_api_response(400, {"message": "No benchmark records were deleted."})
                    return

                _save_json_and_csv(remaining_records)

                logger.info(
                    f"Deleted {deleted_count} benchmark record(s) by admin '{admin_payload.get('username')}'. "
                    f"Indices: {valid_indices}"
                )
                self.send_api_response(200, {
                    "message": f"Deleted {deleted_count} benchmark record(s).",
                    "deletedCount": deleted_count,
                    "deletedIndices": valid_indices,
                    "remainingCount": len(remaining_records)
                })
            except json.JSONDecodeError:
                self.send_api_response(400, {"message": "Invalid JSON payload."})
            except Exception as e:
                logger.error(f"Error deleting benchmark records: {e}", exc_info=True)
                self.send_api_response(500, {"message": f"Server error deleting benchmark records: {e}"})
        elif self.path == '/benchmark_settings':
            admin_payload = self._authenticate_request()
            if not admin_payload:
                return

            try:
                content_length = int(self.headers.get('Content-Length', 0))
                post_body = self.rfile.read(content_length) if content_length > 0 else b'{}'
                data = json.loads(post_body.decode('utf-8') or '{}')

                if 'enabled' not in data:
                    self.send_api_response(400, {"message": "'enabled' boolean is required."})
                    return

                requested_state = bool(data.get('enabled'))
                updated_state = set_benchmarking_enabled(requested_state)
                logger.info(
                    f"Benchmarking runtime flag updated by admin '{admin_payload.get('username')}' -> {updated_state}"
                )
                self.send_api_response(200, {
                    "message": f"Benchmarking {'enabled' if updated_state else 'disabled'}.",
                    "benchmarkingEnabled": updated_state,
                    "benchmarkInProgress": _benchmark_in_progress,
                    "benchmarkProgress": dict(_benchmark_progress)
                })
            except json.JSONDecodeError:
                self.send_api_response(400, {"message": "Invalid JSON payload."})
            except Exception as e:
                logger.error(f"Error updating benchmark settings: {e}", exc_info=True)
                self.send_api_response(500, {"message": f"Server error updating benchmark settings: {e}"})
        elif self.path == '/get_github_commit_info':  # New endpoint for GitHub commit info (protected)
            admin_payload = self._authenticate_request()
            if not admin_payload: return  # _authenticate_request already sent response

            try:
                content_length = int(self.headers.get('Content-Length', 0))
                post_body = self.rfile.read(content_length) if content_length > 0 else b'{}'
                data = json.loads(post_body.decode('utf-8') or '{}')
                commit_sha = data.get('commitSha')

                if not commit_sha:
                    self.send_api_response(400, {"message": "commitSha is required."})
                    return
                
                logger.info(f"Received request for commit info for SHA: {commit_sha} from admin: {admin_payload.get('username')}")
                
                commit_details = get_commit_details(commit_sha)

                if commit_details:
                    self.send_api_response(200, {"message": "Commit details fetched successfully.", "commitInfo": commit_details})
                else:
                    self.send_api_response(404, {"message": f"Could not find commit details for SHA: {commit_sha}. Ensure the SHA is correct and the GitHub token has appropriate permissions."})
                
            except json.JSONDecodeError:
                self.send_api_response(400, {"message": "Invalid JSON payload."})
            except Exception as e:
                logger.error(f"Error handling GitHub commit info request: {e}", exc_info=True)
                self.send_api_response(500, {"message": f"Server error fetching commit info: {e}"})
        elif self.path == '/login':  # New endpoint for admin login
            try:
                content_length = int(self.headers['Content-Length'])
                post_body = self.rfile.read(content_length)
                data = json.loads(post_body.decode('utf-8'))
                username = data.get('username')
                password = data.get('password')

                if not username or not password:
                    self.send_api_response(400, {"message": "Username and password are required."})
                    return

                if authenticate_admin(username, password):
                    is_master_admin = username in MASTER_ADMIN_USERNAMES
                    expiry = get_session_expiry_time()
                    payload = {
                        'username': username,
                        'isMasterAdmin': is_master_admin,
                        'exp': expiry if expiry > 0 else None,  # Set exp only if timeout is enabled
                        'iat': datetime.datetime.now(datetime.timezone.utc)
                    }
                    if not SESSION_TIMEOUT_ENABLED:
                         del payload['exp']  # Remove exp if session timeout is disabled

                    token = jwt.encode(payload, JWT_SECRET_KEY, algorithm="HS256")
                    logger.info(f"Admin '{username}' logged in successfully.")
                    self.send_api_response(200, {
                        "message": "Login successful.",
                        "token": token,
                        "username": username,
                        "isMasterAdmin": is_master_admin,
                        "sessionTimeoutEnabled": SESSION_TIMEOUT_ENABLED,
                        "sessionDurationDays": SESSION_DURATION_DAYS
                    })
                else:
                    logger.warning(f"Failed login attempt for username: {username}")
                    self.send_api_response(401, {"message": "Invalid username or password."})
            except json.JSONDecodeError:
                self.send_api_response(400, {"message": "Invalid JSON payload."})
            except Exception as e:
                logger.error(f"Error during login: {e}", exc_info=True)
                self.send_api_response(500, {"message": f"Server error during login: {e}"})
        elif self.path == '/logout':  # New endpoint for logout
            token = self._get_auth_token()
            if token:
                invalidate_token(token)
                logger.info(f"Token {token[:10]}... invalidated for logout.")
                
                # Notify the Vault server to revoke this token immediately
                try:
                    import urllib.request
                    vault_port = os.environ.get("VAULT_PORT", "5100")
                    url = f"http://127.0.0.1:{vault_port}/internal/revoke_token"
                    payload = json.dumps({"token": token}).encode('utf-8')
                    req = urllib.request.Request(
                        url, 
                        data=payload, 
                        headers={'Content-Type': 'application/json'},
                        method='POST'
                    )
                    with urllib.request.urlopen(req, timeout=1.0) as resp:
                        pass
                except Exception as ex:
                    logger.debug(f"Vault server notification failed on token revocation: {ex}")

                self.send_api_response(200, {"message": "Logged out successfully."})
            else:
                self.send_api_response(400, {"message": "No token provided for logout."})
        elif self.path == '/logout_all_admins':  # New endpoint for master admin to logout all
            admin_payload = self._authenticate_request()
            if not admin_payload: return

            if self._authorize_master_admin(admin_payload):
                clear_all_sessions()  # Invalidate all sessions
                logger.info(f"Master admin '{admin_payload.get('username')}' triggered logout of all sessions.")
                
                # Notify the Vault server to revoke all sessions immediately
                try:
                    import urllib.request
                    vault_port = os.environ.get("VAULT_PORT", "5100")
                    url = f"http://127.0.0.1:{vault_port}/internal/revoke_all"
                    req = urllib.request.Request(url, method='POST')
                    with urllib.request.urlopen(req, timeout=1.0) as resp:
                        pass
                except Exception as ex:
                    logger.debug(f"Vault server notification failed on global revocation: {ex}")

                self.send_api_response(200, {"message": "All admin sessions have been invalidated."})
        elif self.path == '/update_credentials':  # New endpoint for admin password update (protected)
            admin_payload = self._authenticate_request()
            if not admin_payload: return  # _authenticate_request already sent response

            try:
                content_length = int(self.headers['Content-Length'])
                post_body = self.rfile.read(content_length)
                data = json.loads(post_body.decode('utf-8'))
                
                current_password = data.get('current_password')
                new_password = data.get('new_password')
                
                username = admin_payload.get('username')

                if not current_password or not new_password:
                    self.send_api_response(400, {"message": "Current password and new password are required."})
                    return

                # Verify current password using the stored hash
                stored_hash = ADMIN_CREDENTIALS.get(username)
                if not stored_hash or not verify_password(stored_hash, current_password):
                    logger.warning(f"Failed password update attempt for '{username}': Invalid current password.")
                    self.send_api_response(401, {"message": "Invalid current password."})
                    return

                # The comment will now reflect the new plaintext password
                comment_text = f"bcrypt hash for '{new_password}'"
                self.server.main_asyncio_loop.run_in_executor(
                    None,  # Use default thread pool
                    update_admin_credential_in_file,
                    username, new_password, comment_text
                )
                
                # Invalidate the current token after password change for security
                token_to_invalidate = self._get_auth_token();
                if token_to_invalidate:
                    invalidate_token(token_to_invalidate)

                logger.info(f"Admin '{username}' successfully updated their password.")
                self.send_api_response(200, {"message": "Password updated successfully. Please log in again with your new password."})

            except json.JSONDecodeError:
                self.send_api_response(400, {"message": "Invalid JSON payload."})
            except Exception as e:
                logger.error(f"Error handling password update: {e}", exc_info=True)
                self.send_api_response(500, {"message": f"Server error during password update: {e}"})
        elif self.path == '/update_ad_settings':  # New endpoint for updating ad settings (master admin only)
            admin_payload = self._authenticate_request()
            if not admin_payload: return

            if not self._authorize_master_admin(admin_payload): return

            try:
                content_length = int(self.headers['Content-Length'])
                post_body = self.rfile.read(content_length)
                data = json.loads(post_body.decode('utf-8'))
                
                new_ads_enabled_globally = data.get('ads_enabled_globally')
                new_show_ads_to_admins = data.get('show_ads_to_admins')

                if new_ads_enabled_globally is None or new_show_ads_to_admins is None:
                    self.send_api_response(400, {"message": "Both 'ads_enabled_globally' and 'show_ads_to_admins' are required."})
                    return
                
                _ADS_ENABLED_GLOBALLY = bool(new_ads_enabled_globally)
                _SHOW_ADS_TO_ADMINS = bool(new_show_ads_to_admins)
                save_ad_settings()  # Persist changes to file

                logger.info(f"Ad settings updated by master admin '{admin_payload.get('username')}': Globally Enabled={_ADS_ENABLED_GLOBALLY}, Show to Admins={_SHOW_ADS_TO_ADMINS}")
                self.send_api_response(200, {"message": "Ad settings updated successfully.", "ads_enabled_globally": _ADS_ENABLED_GLOBALLY, "show_ads_to_admins": _SHOW_ADS_TO_ADMINS})

            except json.JSONDecodeError:
                self.send_api_response(400, {"message": "Invalid JSON payload."})
            except Exception as e:
                logger.error(f"Error updating ad settings: {e}", exc_info=True)
                self.send_api_response(500, {"message": f"Server error updating ad settings: {e}"})
        else:
            self.send_api_response(404, {"message": "Not Found"})

    async def _perform_delete_operation(self, file_id: str, progress_reporter, commit_sha: str = None, video_title: str = None, video_timestamp: int = None, reset_status_when_done: bool = True):
        """Helper to run the deletion in the asyncio loop."""
        try:
            success = await delete_video_from_drive_and_github(
                file_id=file_id,
                commit_sha=commit_sha,
                video_title=video_title,
                video_timestamp=video_timestamp,
            )
            status_ref = file_id or commit_sha or video_title or "unknown"
            if success:
                await progress_reporter.edit_text(f"Successfully deleted video with reference: {status_ref}.")
                with _tracking_data_lock:
                    global _tracking_data
                    def _is_match(entry):
                        if file_id and entry.get('googleDriveFileId') == file_id:
                            return True
                        if commit_sha and entry.get('commitSha') == commit_sha:
                            return True
                        if video_title and entry.get('title') == video_title:
                            if video_timestamp is None:
                                return True
                            try:
                                return int(entry.get('timestamp')) == int(video_timestamp)
                            except Exception:
                                return False
                        return False

                    _tracking_data = [entry for entry in _tracking_data if not _is_match(entry)]
                    save_tracking_data()
                logger.info(f"Deletion process completed successfully for reference {status_ref}.")
            else:
                await progress_reporter.edit_text(f"Failed to delete video with reference: {status_ref}. Check server logs.")
                logger.error(f"Deletion process failed for reference {status_ref}.")
        except Exception as e:
            await progress_reporter.edit_text(f"An unexpected error occurred during deletion: {e}")
            logger.error(f"Unhandled exception during deletion for {file_id or commit_sha or video_title}: {e}", exc_info=True)
        finally:
            if reset_status_when_done:
                # We use a short delay here to avoid status flicker in polling UIs.
                reset_status_after_delay(2)

    async def _process_delete_queue(self):
        """Sequentially processes queued delete jobs to avoid concurrent Drive/GitHub mutation races."""
        processed_count = 0
        try:
            while True:
                with _delete_queue_lock:
                    if not _delete_request_queue:
                        break
                    job = _delete_request_queue.pop(0)
                    remaining = len(_delete_request_queue)

                status_ref = job.get("status_ref") or job.get("file_id") or job.get("commit_sha") or job.get("video_title") or "unknown"
                set_processing_status(
                    f"Deletion queue running: {status_ref} ({remaining} remaining after this)."
                )

                await self._perform_delete_operation(
                    job.get("file_id"),
                    job.get("reporter"),
                    commit_sha=job.get("commit_sha"),
                    video_title=job.get("video_title"),
                    video_timestamp=job.get("video_timestamp"),
                    reset_status_when_done=False,
                )
                processed_count += 1
        except Exception as queue_error:
            logger.error(f"Unhandled exception in delete queue worker: {queue_error}", exc_info=True)
        finally:
            _stop_delete_worker()
            # If new jobs arrived while we were shutting down, spin a new worker immediately.
            with _delete_queue_lock:
                has_pending = bool(_delete_request_queue)

            if has_pending and _try_start_delete_worker():
                follow_up = asyncio.run_coroutine_threadsafe(
                    self._process_delete_queue(),
                    self.server.main_asyncio_loop
                )
                follow_up.add_done_callback(lambda future: _log_scheduled_future_error(future, "delete_video_queue_worker_followup"))
                return

            set_processing_status(None)
            logger.info(f"Delete queue drained. Processed {processed_count} job(s). Global status reset to None.")


    def do_GET(self):
        request_path = urlparse(self.path).path

        # Security gate
        # Block ALL unauthorized paths before any processing.
        if not self._validate_request_security(request_path):
            return

        if request_path == '/status':
            self.send_api_response(200, get_status_payload(self._get_request_actor()))
        elif request_path == '/events/status':
            self._stream_status_events()
        elif request_path == '/events/admin_auth':
            self._stream_admin_auth_events()
        elif request_path == '/events/admin_tracker_data':
            admin_payload = self._authenticate_sse_request()
            if not admin_payload:
                return

            self._stream_admin_tracker_events(admin_payload.get('username', 'unknown'))
        elif request_path == '/events/admin_uptime_data':
            admin_payload = self._authenticate_sse_request()
            if not admin_payload:
                return

            self._stream_admin_uptime_events(admin_payload.get('username', 'unknown'))
        elif request_path == '/admin_tracker_data':  # New endpoint for admin tracker data (protected)
            admin_payload = self._authenticate_request()
            if not admin_payload: return  # _authenticate_request already sent response

            query_params = parse_qs(urlparse(self.path).query)
            compact = query_params.get('compact', ['0'])[0] == '1'
            with _tracking_data_lock:
                tracking_snapshot = json.loads(json.dumps(_tracking_data, ensure_ascii=False))
            if compact:
                self.send_api_response(200, {"trackingData": tracking_snapshot})
            else:
                uptime_snapshot = get_uptime_payload(include_power_duplicate=False).get("uptimeData", {})
                self.send_api_response(200, {"trackingData": tracking_snapshot, "uptimeData": uptime_snapshot})
        elif request_path == '/admin_uptime_data':
            admin_payload = self._authenticate_request()
            if not admin_payload:
                return
            query_params = parse_qs(urlparse(self.path).query)
            dedup = query_params.get('dedup', ['0'])[0] == '1'
            self.send_api_response(200, get_uptime_payload(include_power_duplicate=not dedup))
        elif request_path == '/benchmark_data':
            admin_payload = self._authenticate_request()
            if not admin_payload:
                return

            benchmark_payload = {
                "generatedAt": None,
                "recordCount": 0,
                "records": [],
                "aggregates": {}
            }

            try:
                if os.path.exists('benchmark_data.json'):
                    with open('benchmark_data.json', 'r', encoding='utf-8') as benchmark_file:
                        loaded = json.load(benchmark_file)
                    if isinstance(loaded, dict):
                        benchmark_payload = {
                            "generatedAt": loaded.get("generatedAt"),
                            "recordCount": int(loaded.get("recordCount", len(loaded.get("records", [])) if isinstance(loaded.get("records"), list) else 0)),
                            "records": loaded.get("records", []) if isinstance(loaded.get("records"), list) else [],
                            "aggregates": loaded.get("aggregates", {}) if isinstance(loaded.get("aggregates"), dict) else {}
                        }
                    elif isinstance(loaded, list):
                        benchmark_payload["records"] = loaded
                        benchmark_payload["recordCount"] = len(loaded)
                benchmark_payload["benchmarkInProgress"] = _benchmark_in_progress
                benchmark_payload["benchmarkingEnabled"] = is_benchmarking_enabled()
                benchmark_payload["benchmarkProgress"] = dict(_benchmark_progress)
                self.send_api_response(200, benchmark_payload)
            except Exception as benchmark_read_error:
                logger.error(f"Failed serving benchmark data: {benchmark_read_error}", exc_info=True)
                self.send_api_response(500, {
                    "message": "Failed to load benchmark data.",
                    "benchmarkInProgress": _benchmark_in_progress,
                    "benchmarkingEnabled": is_benchmarking_enabled(),
                    "benchmarkProgress": dict(_benchmark_progress)
                })
        elif request_path == '/benchmark_settings':
            admin_payload = self._authenticate_request()
            if not admin_payload:
                return

            self.send_api_response(200, {
                "benchmarkingEnabled": is_benchmarking_enabled(),
                "benchmarkInProgress": _benchmark_in_progress,
                "benchmarkProgress": dict(_benchmark_progress)
            })
        elif request_path == '/benchmark_data.csv':
            admin_payload = self._authenticate_request()
            if not admin_payload:
                return

            csv_path = 'benchmark_data.csv'
            if not os.path.exists(csv_path):
                self.send_api_response(404, {"message": "Benchmark CSV not found."})
                return

            try:
                with open(csv_path, 'rb') as csv_file:
                    csv_bytes = csv_file.read()

                self.send_response(200)
                self.send_header('Content-type', 'text/csv; charset=utf-8')
                self.send_header('Content-Disposition', 'attachment; filename="benchmark_data.csv"')
                self.send_header('Cache-Control', 'no-store, no-cache, must-revalidate, max-age=0')
                self.send_header('Pragma', 'no-cache')
                self.send_header('Expires', '0')
                self._set_cors_headers()
                self.end_headers()
                self.wfile.write(csv_bytes)
                logger.info(f"Served protected /benchmark_data.csv to admin: {admin_payload.get('username')}")
            except Exception as csv_error:
                logger.error(f"Failed serving benchmark CSV: {csv_error}", exc_info=True)
                self.send_api_response(500, {"message": "Failed to load benchmark CSV."})
        elif request_path == '/benchmark_data.json':
            admin_payload = self._authenticate_request()
            if not admin_payload:
                return

            json_path = 'benchmark_data.json'
            if not os.path.exists(json_path):
                self.send_api_response(404, {"message": "Benchmark JSON not found."})
                return

            try:
                with open(json_path, 'r', encoding='utf-8') as benchmark_json_file:
                    benchmark_json_payload = json.load(benchmark_json_file)
                self.send_api_response(200, benchmark_json_payload)
                logger.info(f"Served protected /benchmark_data.json to admin: {admin_payload.get('username')}")
            except Exception as benchmark_json_error:
                logger.error(f"Failed serving benchmark JSON: {benchmark_json_error}", exc_info=True)
                self.send_api_response(500, {"message": "Failed to load benchmark JSON."})
        elif request_path == '/get_ad_settings':  # New endpoint for getting ad settings
            # This endpoint is public, no authentication needed
            self.send_api_response(200, {
                "ads_enabled_globally": _ADS_ENABLED_GLOBALLY,
                "show_ads_to_admins": _SHOW_ADS_TO_ADMINS
            })
            logger.info("Served /get_ad_settings")
        else:
            # HARD BLOCK: No file serving whatsoever. Pure API server.
            # This is the critical security fix — never fall through to any file serving.
            logger.warning(f"SECURITY: Blocked unrecognized GET route: {request_path}")
            self._send_blocked_response(request_path)


class ThreadedHTTPServer(socketserver.ThreadingMixIn, http.server.HTTPServer):
    """
    A threaded HTTP server that also stores a reference to the main asyncio loop.
    """
    daemon_threads = True  # threads die when main process exits, prevents memory leak from SSE keep-alive threads
    block_on_close = False  # Don't block shutdown waiting for threads

    def __init__(self, server_address, RequestHandlerClass, main_asyncio_loop):
        super().__init__(server_address, RequestHandlerClass)
        self.main_asyncio_loop = main_asyncio_loop


def run_web_server(port, main_loop):
    """Runs the local HTTP server in a separate thread."""
    with ThreadedHTTPServer(("", port), LocalAPIHandler, main_loop) as httpd:
        logger.info(f"Local Web Server serving at port {port}")
        httpd.serve_forever()


# Telegram Bot Network Resilience Helpers & Runner
_dns_refresh_lock = threading.Lock()
_dns_last_refreshed_at = 0.0
_libc_res_init_fn = None
_libc_res_init_probed = False


def _refresh_linux_dns_resolver(min_interval_seconds: float = 0.5) -> bool:
    """Force glibc inside this long-lived process to reload /etc/resolv.conf after DNS/interface changes."""
    global _dns_last_refreshed_at, _libc_res_init_fn, _libc_res_init_probed
    now = time.monotonic()
    with _dns_refresh_lock:
        if now - _dns_last_refreshed_at < min_interval_seconds:
            return False
        _dns_last_refreshed_at = now
        if not _libc_res_init_probed:
            _libc_res_init_probed = True
            if os.name == "posix":
                try:
                    libc = ctypes.CDLL("libc.so.6")
                    _libc_res_init_fn = getattr(libc, "__res_init", None) or getattr(libc, "res_init", None)
                except Exception:
                    _libc_res_init_fn = None
        if _libc_res_init_fn is None:
            return False
        try:
            _libc_res_init_fn()
            return True
        except Exception:
            return False


def _get_outbound_ipv4() -> Optional[str]:
    """Return local source IPv4 used by the kernel routing table (zero packets sent), or None when offline."""
    sock = None
    try:
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sock.settimeout(0.2)
        sock.connect(("1.1.1.1", 53))
        ip = sock.getsockname()[0]
        return ip if ip and not ip.startswith("127.") else None
    except OSError:
        return None
    finally:
        if sock is not None:
            try:
                sock.close()
            except Exception:
                pass


def _probe_telegram_endpoint(host: str, port: int, timeout: float = 2.0) -> bool:
    """Check whether DNS resolution + TCP handshake to Telegram API endpoint succeed cleanly."""
    _refresh_linux_dns_resolver(min_interval_seconds=0.5)
    try:
        with socket.create_connection((host, port), timeout=timeout):
            return True
    except OSError:
        return False


def _resolve_telegram_probe_target() -> tuple[str, int]:
    """Resolve host/port from TELEGRAM_BOT_API_BASE_URL or default Telegram Bot API."""
    base_url = TELEGRAM_BOT_API_BASE_URL or "https://api.telegram.org"
    parsed = urlparse(base_url if "://" in base_url else f"https://{base_url}")
    host = parsed.hostname or "api.telegram.org"
    port = parsed.port or (80 if parsed.scheme == "http" else 443)
    return host, port


def _telegram_keepalive_socket_options() -> list[tuple[int, int, int]]:
    """Build aggressive TCP keepalive + user timeout socket options so switched-interface sockets fail fast."""
    opts: list[tuple[int, int, int]] = []
    if hasattr(socket, "SOL_SOCKET") and hasattr(socket, "SO_KEEPALIVE"):
        opts.append((socket.SOL_SOCKET, socket.SO_KEEPALIVE, 1))
    if hasattr(socket, "IPPROTO_TCP"):
        if hasattr(socket, "TCP_KEEPIDLE"):
            opts.append((socket.IPPROTO_TCP, socket.TCP_KEEPIDLE, 5))
        if hasattr(socket, "TCP_KEEPINTVL"):
            opts.append((socket.IPPROTO_TCP, socket.TCP_KEEPINTVL, 3))
        if hasattr(socket, "TCP_KEEPCNT"):
            opts.append((socket.IPPROTO_TCP, socket.TCP_KEEPCNT, 3))
        if hasattr(socket, "TCP_USER_TIMEOUT"):
            opts.append((socket.IPPROTO_TCP, socket.TCP_USER_TIMEOUT, 12000))
    return opts


if _TELEGRAM_AVAILABLE and HTTPXRequest is not None and httpx is not None:
    class ResilientHTTPXRequest(HTTPXRequest):
        """HTTPXRequest that drops stale/dead keepalive pools across WiFi/Eth changes and refreshes glibc DNS."""

        def __init__(
            self,
            *args,
            retry_connect_once: bool = True,
            on_success: Optional[Callable[[], None]] = None,
            on_network_error: Optional[Callable[[Exception], None]] = None,
            **kwargs,
        ):
            super().__init__(*args, **kwargs)
            self._retry_connect_once = retry_connect_once
            self._on_success = on_success
            self._on_network_error = on_network_error
            self._recycle_lock: Optional[asyncio.Lock] = None
            self._inflight_tasks: set = set()
            self._client_generation: int = 0

        @staticmethod
        def _consume_aborted_task_exception(task: asyncio.Task) -> None:
            """Retrieve transport exceptions on tasks aborted during client recycle/shutdown so asyncio never logs 'Task exception was never retrieved'."""
            try:
                if not task.cancelled():
                    exc = task.exception()
                    if exc is not None:
                        logger.debug(f"Consumed expected aborted polling task exception: {type(exc).__name__}: {exc}")
            except (asyncio.CancelledError, Exception):
                pass

        def prepare_for_recycle(self) -> None:
            """Attach cleanup callbacks to currently in-flight request tasks before closing/stopping them."""
            for task in list(self._inflight_tasks):
                if task is not None and not task.done():
                    task.add_done_callback(self._consume_aborted_task_exception)

        async def recycle_client(self, reason: str = "") -> None:
            """Atomically swap out the httpx AsyncClient so dead sockets bound to old interfaces are evicted."""
            if self._recycle_lock is None:
                self._recycle_lock = asyncio.Lock()
            async with self._recycle_lock:
                self.prepare_for_recycle()
                self._client_generation += 1
                old_client = self._client
                self._client = self._build_client()
            if old_client is not None and not old_client.is_closed:
                try:
                    await asyncio.wait_for(old_client.aclose(), timeout=1.5)
                except Exception:
                    pass
            if reason:
                logger.debug(f"Recycled Telegram HTTPX client pool ({reason}).")

        async def do_request(
            self,
            url: str,
            method: str,
            request_data=None,
            read_timeout=HTTPXRequest.DEFAULT_NONE,
            write_timeout=HTTPXRequest.DEFAULT_NONE,
            connect_timeout=HTTPXRequest.DEFAULT_NONE,
            pool_timeout=HTTPXRequest.DEFAULT_NONE,
        ) -> tuple[int, bytes]:
            current_task = None
            try:
                current_task = asyncio.current_task()
            except RuntimeError:
                current_task = None
            if current_task is not None:
                self._inflight_tasks.add(current_task)

            max_attempts = 2 if self._retry_connect_once else 1
            try:
                for attempt in range(max_attempts):
                    call_generation = self._client_generation
                    try:
                        result = await super().do_request(
                            url=url,
                            method=method,
                            request_data=request_data,
                            read_timeout=read_timeout,
                            write_timeout=write_timeout,
                            connect_timeout=connect_timeout,
                            pool_timeout=pool_timeout,
                        )
                        if self._on_success is not None and call_generation == self._client_generation:
                            try:
                                self._on_success()
                            except Exception:
                                pass
                        return result
                    except (NetworkError, TimedOut, RuntimeError) as err:
                        # If this request failed because recycle_client() intentionally closed the old client,
                        # do NOT re-recycle the newly created client or emit another outage callback.
                        if call_generation != self._client_generation:
                            if isinstance(err, RuntimeError):
                                raise NetworkError(f"HTTPX client reset during transition: {err}") from err
                            raise

                        err_text = str(err or "")
                        cause = err.__cause__
                        is_dns_error = (
                            "name resolution" in err_text.lower()
                            or "getaddrinfo" in err_text.lower()
                            or isinstance(cause, httpx.ConnectError)
                        )
                        if is_dns_error:
                            _refresh_linux_dns_resolver(min_interval_seconds=0.5)

                        # Recycle stale/dead sockets whenever a transport error happens.
                        if not isinstance(err, TimedOut) or isinstance(cause, httpx.ConnectTimeout):
                            await self.recycle_client(reason=type(cause or err).__name__)

                        # Only pre-connect ConnectError can safely retry once on a fresh interface/socket.
                        can_retry = (
                            attempt == 0
                            and self._retry_connect_once
                            and isinstance(cause, httpx.ConnectError)
                        )
                        if can_retry:
                            await asyncio.sleep(0.25)
                            continue

                        if self._on_network_error is not None:
                            try:
                                self._on_network_error(err)
                            except Exception:
                                pass
                        if isinstance(err, RuntimeError):
                            raise NetworkError(f"HTTPX client reset during transition: {err}") from err
                        raise
            finally:
                if current_task is not None:
                    self._inflight_tasks.discard(current_task)


def _run_telegram_bot_loop(web_asyncio_loop):
    """
    Runs the Telegram bot in polling mode.
    This function runs in a separate thread and is only called if Telegram is enabled.
    Recovers rapidly from DNS blips, internet outages, and WiFi/Ethernet switches without hanging.
    """
    if not _TELEGRAM_AVAILABLE:
        logger.error("Telegram library not installed. Install with: pip install python-telegram-bot")
        return
    
    if not ENABLE_TELEGRAM:
        logger.info("Telegram bot is disabled (set ENABLE_TELEGRAM=true to enable)")
        return
    
    if not TELEGRAM_BOT_TOKEN:
        logger.warning("TELEGRAM_BOT_TOKEN not configured. Telegram bot will not start.")
        return

    probe_host, probe_port = _resolve_telegram_probe_target()
    keepalive_opts = _telegram_keepalive_socket_options()

    def _build_telegram_application(on_poll_ok, on_poll_err):
        api_limits = httpx.Limits(max_connections=64, max_keepalive_connections=16, keepalive_expiry=15.0)
        poll_limits = httpx.Limits(max_connections=1, max_keepalive_connections=1, keepalive_expiry=12.0)

        api_request = ResilientHTTPXRequest(
            connection_pool_size=64,
            connect_timeout=8.0,
            read_timeout=30.0,
            write_timeout=45.0,
            media_write_timeout=180.0,
            pool_timeout=10.0,
            socket_options=keepalive_opts or None,
            httpx_kwargs={"limits": api_limits},
            retry_connect_once=True,
        )
        polling_request = ResilientHTTPXRequest(
            connection_pool_size=1,
            connect_timeout=5.0,
            read_timeout=18.0,
            write_timeout=10.0,
            pool_timeout=5.0,
            socket_options=keepalive_opts or None,
            httpx_kwargs={"limits": poll_limits},
            retry_connect_once=False,
            on_success=on_poll_ok,
            on_network_error=on_poll_err,
        )

        app_builder = (Application.builder()
                       .token(TELEGRAM_BOT_TOKEN)
                       .request(api_request)
                       .get_updates_request(polling_request))

        if TELEGRAM_BOT_API_BASE_URL:
            app_builder = app_builder.base_url(TELEGRAM_BOT_API_BASE_URL)
            logger.info(f"Using custom Telegram Bot API base URL: {TELEGRAM_BOT_API_BASE_URL}")
        if TELEGRAM_BOT_API_BASE_FILE_URL:
            app_builder = app_builder.base_file_url(TELEGRAM_BOT_API_BASE_FILE_URL)
            logger.info(f"Using custom Telegram Bot API file URL: {TELEGRAM_BOT_API_BASE_FILE_URL}")
        if TELEGRAM_BOT_API_LOCAL_MODE:
            app_builder = app_builder.local_mode(True)
            logger.info("Telegram bot is running in local Bot API mode.")

        app = app_builder.build()

        async def telegram_error_handler(update: object, context: ContextTypes.DEFAULT_TYPE) -> None:
            """Catches handler-level Telegram errors gracefully instead of logging raw tracebacks."""
            global _telegram_network_error_last_logged_at, _telegram_network_error_suppressed_count
            err = context.error
            if isinstance(err, (NetworkError, TimedOut)):
                now = time.time()
                err_text = str(err or "").strip()
                if now - _telegram_network_error_last_logged_at < 30:
                    _telegram_network_error_suppressed_count += 1
                    logger.debug(f"Telegram transient network error suppressed: {type(err).__name__}: {err_text}")
                    return

                suppressed = _telegram_network_error_suppressed_count
                _telegram_network_error_suppressed_count = 0
                _telegram_network_error_last_logged_at = now

                suffix = f" (suppressed {suppressed} similar events)" if suppressed > 0 else ""
                logger.warning(
                    f"Telegram API transient network error (auto-recovering): {type(err).__name__}: {err_text or 'transient connect issue'}{suffix}"
                )
            else:
                logger.error(f"Unhandled Telegram error: {err}", exc_info=context.error)

        app.add_error_handler(telegram_error_handler)
        app.add_handler(CommandHandler("start", start))
        app.add_handler(CommandHandler("track", track_command))
        app.add_handler(CommandHandler("checkqueue", check_queue_command))
        app.add_handler(CommandHandler("myjob", myjob_command))
        app.add_handler(CommandHandler("latest", latest_command))
        app.add_handler(CommandHandler("limits", limits_command))
        app.add_handler(CommandHandler("ping", ping_command))
        app.add_handler(CommandHandler("power", power_command))
        app.add_handler(CommandHandler("cancelcurrent", cancel_current_command))
        app.add_handler(CommandHandler("activejob", admin_active_job_command))
        app.add_handler(CommandHandler("adminstats", admin_stats_command))
        app.add_handler(CommandHandler("benchmark", benchmark_command))
        app.add_handler(CommandHandler("processedby", processed_by_command))
        app.add_handler(CommandHandler("help", help_command))
        app.add_handler(CallbackQueryHandler(telegram_cancel_callback, pattern=r"^tg_cancel:"))
        app.add_handler(CallbackQueryHandler(processed_by_callback, pattern=r"^processedby:"))
        app.add_handler(MessageHandler(~filters.COMMAND, handle_non_command_message))
        app.add_handler(MessageHandler(filters.COMMAND, unknown_command))
        return app, api_request, polling_request

    telegram_loop = asyncio.new_event_loop()
    asyncio.set_event_loop(telegram_loop)

    async def run_bot_async():
        """Async function running the bot with interface-switch & zero-lag polling reconnect."""
        first_start = True
        retry_delay_seconds = 3

        while True:
            state = {
                "degraded": False,
                "outage_started_at": 0.0,
                "last_log_at": 0.0,
                "suppressed": 0,
                "restarting": False,
            }
            restart_lock = asyncio.Lock()

            def _mark_degraded(exc: Exception) -> None:
                now = time.monotonic()
                _refresh_linux_dns_resolver(min_interval_seconds=0.5)
                was_degraded = state["degraded"]
                state["degraded"] = True
                if not was_degraded:
                    state["outage_started_at"] = now
                    state["last_log_at"] = now
                    state["suppressed"] = 0
                    logger.warning(
                        f"Telegram polling connection interrupted ({exc}); switching to fast recovery probe."
                    )
                elif now - state["last_log_at"] >= 30.0:
                    suppressed = state["suppressed"]
                    state["suppressed"] = 0
                    state["last_log_at"] = now
                    extra = f" ({suppressed} suppressed)" if suppressed > 0 else ""
                    logger.warning(f"Telegram polling still awaiting network ({exc}){extra}")
                else:
                    state["suppressed"] += 1

            def _mark_recovered() -> None:
                if state["degraded"]:
                    downtime = max(0.0, time.monotonic() - state["outage_started_at"])
                    suppressed = state["suppressed"]
                    state["degraded"] = False
                    state["suppressed"] = 0
                    extra = f", {suppressed} retries skipped" if suppressed > 0 else ""
                    logger.info(
                        f"Telegram polling connection restored ({downtime:.1f}s outage{extra})."
                    )

            def polling_error_callback(exc) -> None:
                _mark_degraded(exc)

            app, api_request, polling_request = _build_telegram_application(
                on_poll_ok=_mark_recovered,
                on_poll_err=_mark_degraded,
            )

            async def _recycle_and_restart_polling(reason: str) -> None:
                if restart_lock.locked():
                    return
                async with restart_lock:
                    state["restarting"] = True
                    try:
                        _refresh_linux_dns_resolver(min_interval_seconds=0.2)
                        await asyncio.gather(
                            api_request.recycle_client(reason=reason),
                            polling_request.recycle_client(reason=reason),
                            return_exceptions=True,
                        )
                        if app.updater.running:
                            polling_request.prepare_for_recycle()
                            try:
                                await asyncio.wait_for(app.updater.stop(), timeout=8.0)
                            except Exception as stop_err:
                                logger.debug(f"Updater stop during fast recycle raised: {stop_err}")
                            await polling_request.recycle_client(reason=f"{reason}-poststop")
                        if not app.updater.running:
                            await app.updater.start_polling(
                                poll_interval=0.0,
                                timeout=10,
                                drop_pending_updates=False,
                                bootstrap_retries=2,
                                error_callback=polling_error_callback,
                            )
                            logger.info(f"Telegram polling cleanly reconnected ({reason}).")
                            state["degraded"] = False
                            state["suppressed"] = 0
                        else:
                            # If stop timed out, keep degraded=True so watchdog can retry cleanly.
                            state["degraded"] = True
                    except Exception as rec_err:
                        logger.debug(f"Fast polling recycle deferred ({rec_err})")
                    finally:
                        state["restarting"] = False

            async def _network_watchdog(stop_event: asyncio.Event) -> None:
                last_ip = _get_outbound_ipv4()
                loop = asyncio.get_running_loop()
                while not stop_event.is_set():
                    await asyncio.sleep(1.0 if state["degraded"] else 1.5)
                    if stop_event.is_set() or state["restarting"]:
                        continue

                    current_ip = _get_outbound_ipv4()
                    if current_ip is not None and last_ip is not None and current_ip != last_ip:
                        old_ip = last_ip
                        last_ip = current_ip
                        logger.info(f"Network interface changed ({old_ip} -> {current_ip}); refreshing Telegram connection pools.")
                        await _recycle_and_restart_polling(reason=f"interface {old_ip} -> {current_ip}")
                        continue
                    if current_ip is not None and last_ip is None:
                        last_ip = current_ip
                        # Interface just came back online after link down.
                        if state["degraded"]:
                            ready = await loop.run_in_executor(None, _probe_telegram_endpoint, probe_host, probe_port, 2.0)
                            if ready:
                                await _recycle_and_restart_polling(reason=f"link restored on {current_ip}")
                        continue
                    if current_ip is None and last_ip is not None:
                        last_ip = None

                    if state["degraded"]:
                        ready = await loop.run_in_executor(None, _probe_telegram_endpoint, probe_host, probe_port, 2.0)
                        if ready:
                            await _recycle_and_restart_polling(reason="connectivity probe succeeded")

            watchdog_task = None
            stop_event = asyncio.Event()
            logger.info("Telegram Bot starting. Initializing resilient polling...")
            try:
                await app.initialize()
                await app.start()
                loop = asyncio.get_running_loop()
                warned_offline_boot = False
                while not await loop.run_in_executor(None, _probe_telegram_endpoint, probe_host, probe_port, 2.0):
                    if not warned_offline_boot:
                        warned_offline_boot = True
                        logger.warning("Telegram endpoint unreachable at startup; waiting for DNS/internet...")
                    await asyncio.sleep(1.0)
                if warned_offline_boot:
                    await asyncio.gather(
                        api_request.recycle_client(reason="startup-online"),
                        polling_request.recycle_client(reason="startup-online"),
                        return_exceptions=True,
                    )
                    logger.info("Telegram connectivity detected at startup; starting polling.")
                logger.info("Bot initialized and started, beginning to poll for updates...")
                await app.updater.start_polling(
                    poll_interval=0.0,
                    timeout=10,
                    drop_pending_updates=first_start,
                    bootstrap_retries=-1,
                    error_callback=polling_error_callback,
                )
                retry_delay_seconds = 3
                logger.info("Polling started successfully")
                watchdog_task = asyncio.create_task(_network_watchdog(stop_event))
                await stop_event.wait()
                logger.info("Telegram polling exited normally.")
                break
            except (KeyboardInterrupt, asyncio.CancelledError):
                logger.info("Telegram polling interrupted by user.")
                break
            except Exception as e:
                logger.error(
                    f"Telegram polling crashed ({type(e).__name__}: {e}). "
                    f"Retrying in {retry_delay_seconds}s..."
                )
                await asyncio.sleep(retry_delay_seconds)
                retry_delay_seconds = min(retry_delay_seconds * 2, 30)
            finally:
                stop_event.set()
                api_request.prepare_for_recycle()
                polling_request.prepare_for_recycle()
                if watchdog_task is not None and not watchdog_task.done():
                    watchdog_task.cancel()
                    try:
                        await watchdog_task
                    except asyncio.CancelledError:
                        pass
                try:
                    if app.updater.running:
                        await asyncio.wait_for(app.updater.stop(), timeout=4.0)
                except Exception:
                    pass
                try:
                    await app.stop()
                    await app.shutdown()
                except Exception:
                    pass
                first_start = False

    try:
        telegram_loop.run_until_complete(run_bot_async())
    finally:
        try:
            if not telegram_loop.is_closed():
                telegram_loop.close()
        except Exception:
            pass
        stop_uptime_monitor()
        mark_uptime_shutdown("telegram_exit")
        time.sleep(UPTIME_SHUTDOWN_BROADCAST_GRACE_SECONDS)


def _run_startup_system_check(status_callback: Optional[Callable[[str, str, str], None]] = None, emit_logs: bool = True) -> tuple[bool, list[str]]:
    """Verify required packages, CUDA GPU, FFmpeg/libvmaf/NVENC, and runtime assets in parallel."""
    import importlib
    import importlib.util

    warnings_list: list[str] = []
    project_root = os.path.dirname(os.path.abspath(__file__))

    def _notify(stage: str, state: str, detail: str):
        if status_callback is not None:
            try:
                status_callback(stage, state, detail)
            except Exception:
                pass

    required_modules = [
        ("torch", "torch"),
        ("torchvision", "torchvision"),
        ("ultralytics", "ultralytics"),
        ("cv2", "opencv-python"),
        ("numpy", "numpy"),
        ("scipy", "scipy"),
        ("aiohttp", "aiohttp"),
        ("cryptography", "cryptography"),
        ("jwt", "PyJWT"),
        ("bcrypt", "bcrypt"),
        ("requests", "requests"),
        ("psutil", "psutil"),
        ("tqdm", "tqdm"),
        ("yt_dlp", "yt-dlp"),
        ("pymediainfo", "pymediainfo"),
        ("rich", "rich"),
        ("github", "PyGithub"),
        ("googleapiclient", "google-api-python-client"),
        ("google_auth_oauthlib", "google-auth-oauthlib"),
    ]
    if ENABLE_TELEGRAM:
        required_modules.append(("telegram", "python-telegram-bot"))

    # Fast package presence check via find_spec (~1ms, avoids multi-second cold C-extension imports in main process)
    pkg_t0 = time.perf_counter()
    missing_pkgs = []
    for mod_name, pkg_name in required_modules:
        try:
            if importlib.util.find_spec(mod_name) is None:
                missing_pkgs.append(f"{pkg_name} (not installed)")
        except Exception as exc:
            missing_pkgs.append(f"{pkg_name} ({exc.__class__.__name__})")
    pkg_ms = (time.perf_counter() - pkg_t0) * 1000.0
    total_pkgs = len(required_modules)
    if missing_pkgs:
        warnings_list.append(f"Missing/broken Python packages: {', '.join(missing_pkgs)}")
        _notify("packages", "warn", f"{total_pkgs - len(missing_pkgs)}/{total_pkgs} pkgs ({pkg_ms:.0f}ms)")
    else:
        _notify("packages", "ok", f"{total_pkgs}/{total_pkgs} pkgs verified ({pkg_ms:.1f}ms)")

    # Essential local files check
    missing_files = [
        rel for rel in ("ot.py", "vault_server.py", os.path.join("models", "yolov8m.pt"))
        if not os.path.isfile(os.path.join(project_root, rel))
    ]
    if missing_files:
        warnings_list.append(f"Missing required project files: {', '.join(missing_files)}")
        _notify("assets", "warn", f"Missing: {', '.join(missing_files)}")

    vmaf_bin = os.path.join(project_root, "ffmpeg_local", "bin", "ffmpeg")
    if not os.path.isfile(vmaf_bin):
        vmaf_bin = "ffmpeg"

    def _probe_gpu():
        gpu_name_local = None
        warn_msgs = []
        monitor_ok = False
        for mon_mod in ("pynvml", "GPUtil"):
            try:
                if importlib.util.find_spec(mon_mod) is not None:
                    monitor_ok = True
                    break
            except Exception:
                continue
        if not monitor_ok:
            warn_msgs.append("Neither pynvml nor GPUtil available; GPU telemetry will use basic PyTorch fallback")

        # Fast path 1: pynvml (~25ms, no PyTorch RAM overhead)
        try:
            import pynvml  # type: ignore
            pynvml.nvmlInit()
            handle = pynvml.nvmlDeviceGetHandleByIndex(0)
            raw_name = pynvml.nvmlDeviceGetName(handle)
            gpu_name_local = raw_name.decode("utf-8", errors="ignore") if isinstance(raw_name, bytes) else str(raw_name)
        except Exception:
            gpu_name_local = None

        # Fast path 2: nvidia-smi (~40ms)
        if not gpu_name_local:
            try:
                res = subprocess.run(
                    ["nvidia-smi", "--query-gpu=name", "--format=csv,noheader"],
                    capture_output=True, text=True, timeout=3,
                )
                if res.returncode == 0 and res.stdout.strip():
                    gpu_name_local = res.stdout.strip().splitlines()[0].strip()
            except Exception:
                pass

        # Fallback path 3: torch CUDA tensor probe only if fast probes failed
        if not gpu_name_local:
            try:
                import torch
                if torch.cuda.is_available():
                    gpu_name_local = torch.cuda.get_device_name(0)
                    _ = torch.zeros(1, device="cuda")
                else:
                    warn_msgs.append("PyTorch CUDA is unavailable; object tracking will run slowly on CPU")
            except Exception as exc:
                warn_msgs.append(f"CUDA GPU check failed ({exc}); tracking may fall back to CPU")

        return gpu_name_local, warn_msgs

    def _probe_mediainfo():
        try:
            from pymediainfo import MediaInfo
            return bool(MediaInfo.can_parse())
        except Exception:
            return None

    def _probe_cmd(cmd: list[str], timeout_s: int = 8) -> tuple[bool, str]:
        try:
            res = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
            if res.returncode == 0:
                return True, ""
            reason = next((ln.strip() for ln in (res.stderr or res.stdout or "").splitlines() if ln.strip()), f"exit {res.returncode}")
            return False, reason
        except Exception as exc:
            return False, str(exc)

    with concurrent.futures.ThreadPoolExecutor(max_workers=7) as pool:
        fut_gpu = pool.submit(_probe_gpu)
        fut_mediainfo = pool.submit(_probe_mediainfo)
        fut_ffmpeg = pool.submit(_probe_cmd, ["ffmpeg", "-version"], 5)
        fut_ffprobe = pool.submit(_probe_cmd, ["ffprobe", "-version"], 5)
        fut_vmaf = pool.submit(_probe_cmd, [vmaf_bin, "-hide_banner", "-h", "filter=libvmaf"], 5)
        fut_hevc = pool.submit(
            _probe_cmd,
            ["ffmpeg", "-hide_banner", "-loglevel", "error", "-f", "lavfi", "-i", "color=size=256x256:rate=1", "-frames:v", "1", "-c:v", "hevc_nvenc", "-f", "null", "-"],
            10,
        )
        fut_h264 = pool.submit(
            _probe_cmd,
            ["ffmpeg", "-hide_banner", "-loglevel", "error", "-f", "lavfi", "-i", "color=size=256x256:rate=1", "-frames:v", "1", "-c:v", "h264_nvenc", "-f", "null", "-"],
            10,
        )

        # Resolve GPU first/independently as it finishes
        gpu_name, gpu_warnings = fut_gpu.result()
        warnings_list.extend(gpu_warnings)
        if gpu_name and not any("CUDA" in w for w in gpu_warnings):
            _notify("gpu", "ok", gpu_name)
        else:
            _notify("gpu", "warn", gpu_name or "CPU fallback")

        mediainfo_ok = fut_mediainfo.result()
        if mediainfo_ok is False:
            warnings_list.append("libmediainfo shared library unavailable (pymediainfo.MediaInfo.can_parse() is False)")
        if not missing_files:
            if mediainfo_ok is False:
                _notify("assets", "warn", "libmediainfo unavailable")
            else:
                _notify("assets", "ok", "ot.py (v5.0), vault_server.py, models/yolov8m.pt")

        ffmpeg_ok, ffmpeg_err = fut_ffmpeg.result()
        ffprobe_ok, ffprobe_err = fut_ffprobe.result()
        if not ffmpeg_ok:
            warnings_list.append(f"ffmpeg unavailable or broken ({ffmpeg_err})")
        if not ffprobe_ok:
            warnings_list.append(f"ffprobe unavailable or broken ({ffprobe_err})")
        if ffmpeg_ok and ffprobe_ok:
            _notify("ffmpeg", "ok", "ffmpeg + ffprobe ready")
        else:
            _notify("ffmpeg", "warn", "ffmpeg/ffprobe issue")

        vmaf_ok, _ = fut_vmaf.result()
        if ffmpeg_ok and not vmaf_ok:
            warnings_list.append("FFmpeg libvmaf filter unavailable (quality benchmarks VMAF/PSNR/SSIM will be skipped)")
            _notify("vmaf", "warn", "libvmaf unavailable")
        elif vmaf_ok:
            _notify("vmaf", "ok", "libvmaf filter ready")
        else:
            _notify("vmaf", "warn", "skipped (no ffmpeg)")

        hevc_ok, hevc_err = fut_hevc.result()
        h264_ok, h264_err = fut_h264.result()
        nvenc_failures = []
        if ffmpeg_ok:
            if not hevc_ok:
                nvenc_failures.append(f"hevc_nvenc: {hevc_err}")
            if not h264_ok:
                nvenc_failures.append(f"h264_nvenc: {h264_err}")
            if nvenc_failures:
                warnings_list.append(f"NVENC hardware encoding degraded ({'; '.join(nvenc_failures)}) — will fall back to CPU libx264")
                _notify("nvenc", "warn", "CPU libx264 fallback")
            else:
                _notify("nvenc", "ok", "H.264 + HEVC NVENC ready")
        else:
            _notify("nvenc", "warn", "skipped (no ffmpeg)")

    if emit_logs:
        if not warnings_list:
            logger.info(
                "✅ System check passed: CUDA (%s), NVENC (H.264/HEVC), FFmpeg%s, and all required packages ready.",
                gpu_name or "active",
                "+libvmaf" if vmaf_ok else "",
            )
        else:
            logger.warning("⚠️ System check found %d issue(s):", len(warnings_list))
            for item in warnings_list:
                logger.warning("   - %s", item)

    return (len(warnings_list) == 0), warnings_list


def _read_ot_engine_version() -> str:
    """Fast lightweight version lookup from standalone ot.py without importing torch/ultralytics."""
    ot_path = os.path.join(BASE_DIR, "ot.py")
    try:
        with open(ot_path, "r", encoding="utf-8", errors="ignore") as f:
            head = f.read(8192)
        m = re.search(r'^GLYPHMOTION_VERSION\s*=\s*[\'"]([^\'"]+)[\'"]', head, re.M)
        if m:
            return m.group(1).strip()
    except OSError:
        pass
    return "5.0.0"


def _play_startup_intro_and_system_check() -> tuple[bool, list[str]]:
    """Play the Project GlyphMotion startup animation while running system checks concurrently in the background."""
    engine_ver = _read_ot_engine_version()
    stages = [
        ("packages", "Python Packages"),
        ("gpu",      "CUDA / NVIDIA GPU"),
        ("ffmpeg",   "FFmpeg & FFprobe"),
        ("nvenc",    "NVENC Encoders"),
        ("vmaf",     "VMAF Benchmark"),
        ("assets",   "Assets & Weights"),
    ]
    stage_lock = threading.Lock()
    stage_states: dict[str, tuple[str, str]] = {
        key: ("running", "probing in background...") for key, _ in stages
    }
    check_done = threading.Event()
    check_holder: dict[str, Any] = {"ok": True, "warnings": [], "elapsed_ms": 0.0}

    def _on_stage(key: str, state: str, detail: str):
        with stage_lock:
            stage_states[key] = (state, detail)

    def _background_runner():
        t0 = time.perf_counter()
        try:
            ok, warns = _run_startup_system_check(status_callback=_on_stage, emit_logs=False)
            check_holder["ok"] = ok
            check_holder["warnings"] = warns
        except Exception as exc:
            check_holder["ok"] = False
            check_holder["warnings"] = [f"Startup check error: {exc}"]
        finally:
            check_holder["elapsed_ms"] = (time.perf_counter() - t0) * 1000.0
            check_done.set()

    worker = threading.Thread(target=_background_runner, name="startup-sys-check", daemon=True)
    worker.start()

    use_ansi = bool(getattr(sys.stdout, "isatty", lambda: False)()) and not os.environ.get("NO_COLOR")

    # 6-row shadow-box wordmark (93 visible cols -> aligned column-for-column for G L Y P H M O T I O N)
    logo_rows = [
        " ██████╗ ██╗     ██╗   ██╗██████╗ ██╗  ██╗███╗   ███╗ ██████╗ ████████╗██╗ ██████╗ ███╗   ██╗",
        "██╔════╝ ██║     ╚██╗ ██╔╝██╔══██╗██║  ██║████╗ ████║██╔═══██╗╚══██╔══╝██║██╔═══██╗████╗  ██║",
        "██║  ███╗██║      ╚████╔╝ ██████╔╝███████║██╔████╔██║██║   ██║   ██║   ██║██║   ██║██╔██╗ ██║",
        "██║   ██║██║       ╚██╔╝  ██╔═══╝ ██╔══██║██║╚██╔╝██║██║   ██║   ██║   ██║██║   ██║██║╚██╗██║",
        "╚██████╔╝███████╗   ██║   ██║     ██║  ██║██║ ╚═╝ ██║╚██████╔╝   ██║   ██║╚██████╔╝██║ ╚████║",
        " ╚═════╝ ╚══════╝   ╚═╝   ╚═╝     ╚═╝  ╚═╝╚═╝     ╚═╝ ╚═════╝    ╚═╝   ╚═╝ ╚═════╝ ╚═╝  ╚═══╝",
    ]
    # Compact 5-row geometric block logo (77 visible cols -> crisp on >=84-col terminals)
    compact_logo = [
        " ▄████  ██     ██  ██ █████  ██  ██ ██   ██  █████  ██████ ██  █████  ██   ██",
        "██      ██      ████  ██  ██ ██  ██ ███ ███ ██   ██   ██   ██ ██   ██ ███  ██",
        "██  ███ ██       ██   █████  ██████ ██ █ ██ ██   ██   ██   ██ ██   ██ ██ █ ██",
        "██   ██ ██       ██   ██     ██  ██ ██   ██ ██   ██   ██   ██ ██   ██ ██  ███",
        " █████  ██████   ██   ██     ██  ██ ██   ██  █████    ██   ██  █████  ██   ██",
    ]
    # Ultra-compact 3-row block logo (46 visible cols -> fits standard 80-col terminals)
    ultra_compact_logo = [
        "▄███ ██  █ █ ███ █ █ ██▄██ ███ ███ █ ███ █▄ █",
        "█ ██ ██   █  █▀▀ █▀█ █ ▀ █ █ █  █  █ █ █ █ ▀█",
        "▀███ ███  █  █   █ █ █   █ ███  █  █ ███ █  █",
    ]

    if not use_ansi:
        check_done.wait()
        print(f"\n=== PROJECT GLYPHMOTION v{engine_ver} // REAL-TIME AI OBJECT TRACKING ENGINE ===")
        with stage_lock:
            for key, label in stages:
                st, detail = stage_states[key]
                badge = "OK" if st == "ok" else "WARN"
                print(f"  [{badge}] {label:<18} {detail}")
        print(f"=== Checks completed in {check_holder['elapsed_ms']:.0f} ms ===\n")
    else:
        import shutil as _shutil
        term_cols = _shutil.get_terminal_size((96, 28)).columns
        box_inner = max(56, min(98, term_cols - 4))
        if box_inner >= 97:
            active_logo = logo_rows
        elif box_inner >= 81:
            active_logo = compact_logo
        else:
            active_logo = ultra_compact_logo

        RESET = "\033[0m"
        BOLD = "\033[1m"
        DIM = "\033[2m"
        CYAN = "\033[38;2;34;211;238m"
        VIOLET = "\033[38;2;168;85;247m"
        AMBER = "\033[38;2;251;191;36m"
        EMERALD = "\033[38;2;52;211;153m"
        SLATE = "\033[38;2;148;163;184m"
        WHITE = "\033[38;2;248;250;252m"
        BORDER = "\033[38;2;71;85;105m"
        SPINNERS = "⠋⠙⠹⠸⠼⠴⠦⠧⠇⠏"

        def _gradient_rgb(t: float) -> tuple[int, int, int]:
            # Smooth cyan (#22d3ee) -> violet (#a855f7) -> amber (#fbbf24)
            t = max(0.0, min(1.0, t))
            if t < 0.55:
                u = t / 0.55
                return (
                    int(34 + (168 - 34) * u),
                    int(211 + (85 - 211) * u),
                    int(238 + (247 - 238) * u),
                )
            u = (t - 0.55) / 0.45
            return (
                int(168 + (251 - 168) * u),
                int(85 + (191 - 85) * u),
                int(247 + (36 - 247) * u),
            )

        def _render_frame(frame_idx: int, total_frames: int, final_frame: bool = False) -> list[str]:
            progress = 1.0 if final_frame else min(1.0, frame_idx / max(1, total_frames - 1))
            sweep_pos = progress * (box_inner + 14) - 7
            lines: list[str] = []

            lines.append(f"{BORDER}╭{'─' * box_inner}╮{RESET}")
            lines.append(f"{BORDER}│{' ' * box_inner}│{RESET}")

            # Eyebrow above the wordmark
            eyebrow_text = "P R O J E C T"
            eyebrow_pad = max(1, (box_inner - len(eyebrow_text)) // 2)
            eyebrow_right = max(0, box_inner - eyebrow_pad - len(eyebrow_text))
            lines.append(
                f"{BORDER}│{RESET}{' ' * eyebrow_pad}{VIOLET}{BOLD}{eyebrow_text}{RESET}{' ' * eyebrow_right}{BORDER}│{RESET}"
            )
            lines.append(f"{BORDER}│{' ' * box_inner}│{RESET}")

            # Wordmark with kinetic highlight sweep
            for row_i, raw_row in enumerate(active_logo):
                trimmed = raw_row[: max(1, box_inner - 2)]
                left_margin = max(1, (box_inner - len(trimmed)) // 2)
                right_margin = max(0, box_inner - left_margin - len(trimmed))
                reveal_limit = int(len(trimmed) * min(1.0, (progress * 1.45) - row_i * 0.05))
                rendered_chars: list[str] = []
                for ch_i, ch in enumerate(trimmed):
                    if ch_i > reveal_limit and not final_frame:
                        rendered_chars.append(" ")
                        continue
                    if ch == " ":
                        rendered_chars.append(" ")
                        continue
                    dist = abs((left_margin + ch_i) - sweep_pos)
                    if not final_frame and dist < 2.8:
                        rendered_chars.append(f"{BOLD}{WHITE}{ch}{RESET}")
                    else:
                        r, g, b = _gradient_rgb(ch_i / max(1, len(trimmed) - 1))
                        rendered_chars.append(f"\033[38;2;{r};{g};{b}m{ch}{RESET}")
                lines.append(
                    f"{BORDER}│{RESET}{' ' * left_margin}{''.join(rendered_chars)}{' ' * right_margin}{BORDER}│{RESET}"
                )

            lines.append(f"{BORDER}│{' ' * box_inner}│{RESET}")

            # Engine version & architecture subtitle pill right beneath the wordmark
            ver_badge = f"[ ENGINE v{engine_ver} ]"
            tagline = "Zero-Extra-NN Relational MOT · 2-Pass 4K Async" if box_inner >= 76 else "Relational MOT & 4K Async"
            ver_full = f"{ver_badge} · {tagline}"
            if len(ver_full) > box_inner - 2:
                ver_full = ver_badge
            v_left = max(1, (box_inner - len(ver_full)) // 2)
            v_right = max(0, box_inner - v_left - len(ver_full))
            if ver_full == ver_badge:
                ver_colored = f"{EMERALD}{BOLD}{ver_badge}{RESET}"
            else:
                ver_colored = f"{EMERALD}{BOLD}{ver_badge}{RESET} {DIM}{CYAN}· {tagline}{RESET}"
            lines.append(
                f"{BORDER}│{RESET}{' ' * v_left}{ver_colored}{' ' * v_right}{BORDER}│{RESET}"
            )
            lines.append(f"{BORDER}│{' ' * box_inner}│{RESET}")

            # Divider + animated progress bar
            bar_w = max(16, min(32, box_inner - 34))
            filled = int(round(bar_w * progress))
            bar_str = f"{CYAN}{'━' * filled}{BORDER}{'─' * (bar_w - filled)}{RESET}"
            pct = int(round(progress * 100))
            with stage_lock:
                done_count = sum(1 for k, _ in stages if stage_states[k][0] != "running")
            if check_done.is_set():
                timing_text = f"checked in {check_holder['elapsed_ms']:.0f}ms"
            else:
                timing_text = f"parallel probe {done_count}/{len(stages)}"
            status_plain = f"  BOOT [{ '━' * filled }{'─' * (bar_w - filled) }] {pct:3d}%  {timing_text}"
            status_pad = max(0, box_inner - len(status_plain))
            lines.append(
                f"{BORDER}│{RESET}  {VIOLET}{BOLD}BOOT{RESET} [{bar_str}] {WHITE}{pct:3d}%{RESET}  {DIM}{SLATE}{timing_text}{RESET}{' ' * status_pad}{BORDER}│{RESET}"
            )

            lines.append(f"{BORDER}├{'─' * box_inner}┤{RESET}")

            # Parallel subsystem matrix
            with stage_lock:
                snapshot = [(k, lbl, stage_states[k][0], stage_states[k][1]) for k, lbl in stages]
            for idx, (key, label, st, detail) in enumerate(snapshot):
                if st == "ok":
                    icon = f"{EMERALD}✓{RESET}"
                    state_color = EMERALD
                elif st == "warn":
                    icon = f"{AMBER}!{RESET}"
                    state_color = AMBER
                else:
                    icon = f"{CYAN}{SPINNERS[(frame_idx + idx) % len(SPINNERS)]}{RESET}"
                    state_color = SLATE
                max_detail = max(12, box_inner - 26)
                detail_clip = detail if len(detail) <= max_detail else detail[: max_detail - 1] + "…"
                vis_len = 2 + 1 + 2 + 17 + 2 + len(detail_clip)
                pad = max(0, box_inner - vis_len)
                lines.append(
                    f"{BORDER}│{RESET}  {icon}  {WHITE}{label:<17}{RESET}  {state_color}{detail_clip}{RESET}{' ' * pad}{BORDER}│{RESET}"
                )

            lines.append(f"{BORDER}╰{'─' * box_inner}╯{RESET}")
            return lines

        total_anim_frames = 34
        frame_delay = 0.032  # ~31 FPS, ~1.09s core sweep
        rendered_height = 0
        try:
            sys.stdout.write("\033[?25l")
            sys.stdout.flush()
            for frame_i in range(total_anim_frames):
                frame_lines = _render_frame(frame_i, total_anim_frames, final_frame=False)
                if rendered_height:
                    sys.stdout.write(f"\033[{rendered_height}A")
                sys.stdout.write("\n".join(frame_lines) + "\n")
                sys.stdout.flush()
                rendered_height = len(frame_lines)
                time.sleep(frame_delay)

            # If any slow probe (e.g., cold NVENC driver init) is still running, keep spinning smoothly until ready
            spin_idx = total_anim_frames
            while not check_done.wait(timeout=0.05):
                frame_lines = _render_frame(spin_idx, total_anim_frames, final_frame=False)
                if rendered_height:
                    sys.stdout.write(f"\033[{rendered_height}A")
                sys.stdout.write("\n".join(frame_lines) + "\n")
                sys.stdout.flush()
                spin_idx += 1

            # Final locked frame
            final_lines = _render_frame(total_anim_frames, total_anim_frames, final_frame=True)
            if rendered_height:
                sys.stdout.write(f"\033[{rendered_height}A")
            sys.stdout.write("\n".join(final_lines) + "\n")
            sys.stdout.flush()
        finally:
            sys.stdout.write("\033[?25h")
            sys.stdout.flush()

    worker.join(timeout=1.0)
    ok = bool(check_holder["ok"])
    warnings_list = list(check_holder["warnings"])
    if ok:
        logger.info(
            "✅ System check passed in %.0f ms (background parallel probe).",
            check_holder["elapsed_ms"],
        )
    else:
        logger.warning("⚠️ System check found %d issue(s) in %.0f ms:", len(warnings_list), check_holder["elapsed_ms"])
        for item in warnings_list:
            logger.warning("   - %s", item)
    return ok, warnings_list


# Main Function
def main():
    _play_startup_intro_and_system_check()

    load_tracking_data()
    load_uptime_data()
    start_uptime_monitor()
    atexit.register(mark_uptime_shutdown, "atexit")
    load_ad_settings()
    
    start_preview_cleanup_scheduler()

    global JWT_SECRET_KEY
    if not JWT_SECRET_KEY:
        logger.warning("JWT_SECRET_KEY is not configured. Generating a temporary key for this process.")
        JWT_SECRET_KEY = os.urandom(32).hex()
        logger.warning("Set JWT_SECRET_KEY in .env for stable and secure auth across restarts.")

    # Warn about old Telegram setup
    if TELEGRAM_BOT_TOKEN and not ENABLE_TELEGRAM:
        logger.warning("Telegram token found but ENABLE_TELEGRAM=false (disabled by default due to regional bans). Set ENABLE_TELEGRAM=true to enable.")

    web_asyncio_loop = asyncio.new_event_loop()
    web_asyncio_thread = threading.Thread(target=run_async_loop, args=(web_asyncio_loop,), daemon=True)
    web_asyncio_thread.start()
    logger.info("Dedicated web asyncio loop started")

    web_server_thread = threading.Thread(target=run_web_server, args=(WEB_SERVER_PORT, web_asyncio_loop,), daemon=True)
    web_server_thread.start()
    logger.info(f"Web server started on port {WEB_SERVER_PORT}")

    vault_server_process = None
    try:
        logger.info("Starting Vault server on port 5100...")
        vault_env = os.environ.copy()
        vault_env["JWT_SECRET_KEY"] = JWT_SECRET_KEY  # Share the same signing key
        vault_server_process = subprocess.Popen(
            [sys.executable, os.path.join(BASE_DIR, "vault_server.py")],
            env=vault_env,
            cwd=BASE_DIR,
        )
        logger.info(f"Vault server started with PID {vault_server_process.pid}")
    except Exception as e:
        logger.error(f"Failed to start Vault server: {e}")

    if ENABLE_TELEGRAM and _TELEGRAM_AVAILABLE and TELEGRAM_BOT_TOKEN:
        telegram_thread = threading.Thread(target=_run_telegram_bot_loop, args=(web_asyncio_loop,), daemon=False)
        telegram_thread.start()
        logger.info("Telegram bot thread started")
    elif ENABLE_TELEGRAM and not _TELEGRAM_AVAILABLE:
        logger.error("ENABLE_TELEGRAM=true but Telegram library not installed.")
        logger.error("   Install with: pip install python-telegram-bot")
    elif ENABLE_TELEGRAM and not TELEGRAM_BOT_TOKEN:
        logger.error("ENABLE_TELEGRAM=true but TELEGRAM_BOT_TOKEN is not configured.")
        logger.error("   Set TELEGRAM_BOT_TOKEN in your .env file")
    else:
        logger.info("Telegram bot is disabled (web server only mode)")

    # Keep the main thread alive (but allow graceful shutdown)
    try:
        while True:
            time.sleep(1)
    except KeyboardInterrupt:
        logger.info("Shutdown requested...")
    finally:
        stop_uptime_monitor()
        mark_uptime_shutdown("process_exit")
        time.sleep(UPTIME_SHUTDOWN_BROADCAST_GRACE_SECONDS)
        try:
            web_asyncio_loop.call_soon_threadsafe(web_asyncio_loop.stop)
        except Exception:
            pass
        
        if 'vault_server_process' in locals() and vault_server_process:
            logger.info("Stopping Vault server...")
            try:
                vault_server_process.terminate()
                vault_server_process.wait(timeout=5)
            except Exception:
                vault_server_process.kill()

if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        logger.info("Bot stopped by user")
    except Exception as e:
        logger.error(f"Bot crashed: {e}")
        
