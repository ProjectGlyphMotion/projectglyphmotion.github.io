import os
import sys
import json
import logging
import time
import asyncio
import subprocess
import requests
from datetime import datetime, timezone
from typing import Tuple, Optional, Callable
from env_config import get_env

from google.oauth2.credentials import Credentials
from google_auth_oauthlib.flow import InstalledAppFlow
from google.auth.transport.requests import Request
from googleapiclient.discovery import build
from googleapiclient.http import MediaFileUpload
from googleapiclient.errors import HttpError

from github import Github, InputGitTreeElement
from github.GithubException import GithubException

logging.basicConfig(format="%(asctime)s - %(name)s - %(levelname)s - %(message)s", level=logging.INFO)
logger = logging.getLogger(__name__)

# Configuration (loaded from .env/environment)

# Google Drive API
GOOGLE_DRIVE_SCOPES = ['https://www.googleapis.com/auth/drive.file']
GOOGLE_DRIVE_CLIENT_SECRET_FILE = get_env('GOOGLE_DRIVE_CLIENT_SECRET_FILE', 'client_secret.json')

GOOGLE_DRIVE_TOKEN_FILE = get_env('GOOGLE_DRIVE_TOKEN_FILE', 'token.json')

GOOGLE_DRIVE_OUTPUT_FOLDER_NAME = get_env('GOOGLE_DRIVE_OUTPUT_FOLDER_NAME', 'ObjectTrackerMaster/output')


GITHUB_ACCESS_TOKEN = get_env('GITHUB_ACCESS_TOKEN')
if not GITHUB_ACCESS_TOKEN or GITHUB_ACCESS_TOKEN == "YOUR_GITHUB_PERSONAL_ACCESS_TOKEN_HERE":
    logger.error("GITHUB_ACCESS_TOKEN is not set or is still the placeholder. GitHub operations will fail!")

GITHUB_USERNAME = get_env('GITHUB_USERNAME', 'ProjectGlyphMotion')
GITHUB_REPO_NAME = get_env('GITHUB_REPO_NAME', 'ProjectGlyphMotion.github.io')

GITHUB_BRANCH = get_env('GITHUB_BRANCH', 'main')
# Path to the JSON file in your GitHub repository that stores video metadata
GITHUB_VIDEOS_JSON_PATH = 'videos.json'


# Google Drive Functions

def authenticate_google_drive():
    """Authenticates with Google Drive API, handles token refresh."""
    creds = None
    # The file token.json stores the user's access and refresh tokens, and is
    # created automatically when the authorization flow completes for the first time.
    if os.path.exists(GOOGLE_DRIVE_TOKEN_FILE):
        creds = Credentials.from_authorized_user_file(GOOGLE_DRIVE_TOKEN_FILE, GOOGLE_DRIVE_SCOPES)
    # If there are no (valid) credentials available, let the user log in.
    if not creds or not creds.valid:
        if creds and creds.expired and creds.refresh_token:
            logger.info("Google Drive token expired, attempting refresh.")
            try:
                creds.refresh(Request())
            except Exception as e:
                logger.error(f"Error refreshing Google Drive token: {e}")
                return None
        else:
            if not os.path.exists(GOOGLE_DRIVE_CLIENT_SECRET_FILE):
                logger.error(f"Google Drive client_secret.json not found at {GOOGLE_DRIVE_CLIENT_SECRET_FILE}. "
                             "Please download it from Google Cloud Console and place it in the script directory.")
                return None
            logger.info("Initiating Google Drive authentication flow (opening browser).")
            try:
                flow = InstalledAppFlow.from_client_secrets_file(
                    GOOGLE_DRIVE_CLIENT_SECRET_FILE, GOOGLE_DRIVE_SCOPES)
                creds = flow.run_local_server(port=0)
            except Exception as e:
                logger.error(f"Error during Google Drive local server authentication flow: {e}")
                return None
        if creds:
            with open(GOOGLE_DRIVE_TOKEN_FILE, 'w') as token:
                token.write(creds.to_json())
            logger.info("Google Drive token saved successfully.")
        else:
            logger.error("Failed to obtain Google Drive credentials.")
            return None
    service = build('drive', 'v3', credentials=creds)
    try:
        service._creds = creds
    except Exception:
        pass
    return service

def get_or_create_google_drive_folder(service, folder_path, parent_id=None):
    """
    Gets an existing folder or creates a new one (and its parents) in Google Drive.
    folder_path can be a single name or a nested path like 'Parent/Child/Grandchild'.
    """
    folder_names = folder_path.split('/')
    current_parent_id = parent_id

    for folder_name in folder_names:
        # Search for the folder within the current_parent_id
        query = f"name='{folder_name}' and mimeType='application/vnd.google-apps.folder' and trashed=false"
        if current_parent_id:
            query += f" and '{current_parent_id}' in parents"

        try:
            response = service.files().list(q=query, spaces='drive', fields='files(id, name)').execute()
            items = response.get('files', [])

            if items:
                # Folder found, update current_parent_id to this folder's ID
                current_parent_id = items[0]['id']
                logger.info(f"Found Google Drive folder: '{folder_name}' (ID: {current_parent_id})")
            else:
                # Folder not found, create it
                file_metadata = {
                    'name': folder_name,
                    'mimeType': 'application/vnd.google-apps.folder'
                }
                if current_parent_id:
                    file_metadata['parents'] = [current_parent_id]

                folder = service.files().create(body=file_metadata, fields='id').execute()
                current_parent_id = folder.get('id')
                logger.info(f"Created Google Drive folder: '{folder_name}' (ID: {current_parent_id})")
        except Exception as e:
            logger.error(f"Error getting or creating Google Drive folder '{folder_name}': {e}")
            return None
            
    return current_parent_id

# Fallback chunk size for googleapiclient MediaFileUpload (32 MB instead of 5 MB)
_GDRIVE_UPLOAD_CHUNK_SIZE = 32 * 1024 * 1024
# Streaming read size for live progress & low memory (~2 MB per socket read)
_GDRIVE_STREAM_BUFFER_SIZE = 2 * 1024 * 1024
_GDRIVE_CHUNK_ALIGN = 256 * 1024
# Max retries per chunk on transient errors
_GDRIVE_CHUNK_MAX_RETRIES = 4


def _choose_drive_chunk_size(file_size_bytes: int) -> int:
    """Picks a 256 KiB-aligned chunk size up to 128 MB so 500+ MB 4K files need only a few PUTs."""
    env_mb = (get_env('GDRIVE_UPLOAD_CHUNK_MB', '') or '').strip()
    if env_mb.isdigit() and int(env_mb) > 0:
        requested = max(_GDRIVE_CHUNK_ALIGN, int(env_mb) * 1024 * 1024)
        return ((requested + _GDRIVE_CHUNK_ALIGN - 1) // _GDRIVE_CHUNK_ALIGN) * _GDRIVE_CHUNK_ALIGN
    if file_size_bytes <= 64 * 1024 * 1024:
        aligned = ((max(file_size_bytes, _GDRIVE_CHUNK_ALIGN) + _GDRIVE_CHUNK_ALIGN - 1) // _GDRIVE_CHUNK_ALIGN) * _GDRIVE_CHUNK_ALIGN
        return aligned
    if file_size_bytes < 256 * 1024 * 1024:
        return 64 * 1024 * 1024
    return 128 * 1024 * 1024


def _extract_drive_credentials(service):
    creds = getattr(service, '_creds', None)
    if creds is None:
        creds = getattr(getattr(service, '_http', None), 'credentials', None)
    return creds


def _refresh_creds_if_needed(creds, force: bool = False):
    if not creds:
        return None
    if force or not creds.valid or not creds.token:
        if creds.refresh_token:
            creds.refresh(Request())
    return creds.token


def _parse_drive_range_end(range_header: str) -> Optional[int]:
    if not range_header or 'bytes=' not in range_header:
        return None
    try:
        span = range_header.split('bytes=', 1)[1].split(',', 1)[0].strip()
        _, end_s = span.split('-', 1)
        return int(end_s)
    except Exception:
        return None


class _ChunkStreamReader:
    """Sized byte-slice iterable so requests sends fixed Content-Length without Transfer-Encoding: chunked."""

    def __init__(self, fp, offset: int, length: int, on_bytes_read: Callable[[int], None]):
        self._fp = fp
        self._offset = offset
        self._length = length
        self._on_bytes_read = on_bytes_read

    def __len__(self) -> int:
        return self._length

    def __iter__(self):
        self._fp.seek(self._offset)
        remaining = self._length
        sent = 0
        while remaining > 0:
            buf = self._fp.read(min(_GDRIVE_STREAM_BUFFER_SIZE, remaining))
            if not buf:
                break
            remaining -= len(buf)
            sent += len(buf)
            self._on_bytes_read(self._offset + sent)
            yield buf


def _upload_via_requests_streaming(
    creds,
    file_path: str,
    file_name: str,
    file_size_bytes: int,
    mime_type: str,
    folder_id: str,
    progress_callback: Callable = None,
):
    """
    High-throughput Google Drive v3 resumable upload using persistent requests.Session,
    128 MB chunks for large 4K files, and 2 MB socket streaming with live progress.
    Returns parsed response JSON dict on completion.
    """
    chunk_size = _choose_drive_chunk_size(file_size_bytes)
    total_mb = file_size_bytes / (1024 * 1024)
    logger.info(
        f"Starting fast Google Drive upload for '{file_name}' ({total_mb:.1f} MB) "
        f"using {max(1, chunk_size // (1024 * 1024))} MB streaming chunks..."
    )

    session = requests.Session()
    try:
        token = _refresh_creds_if_needed(creds)
        if not token:
            raise RuntimeError("Missing valid OAuth token for fast streaming upload")

        init_url = (
            "https://www.googleapis.com/upload/drive/v3/files"
            "?uploadType=resumable&fields=id,webContentLink,webViewLink"
        )
        init_headers = {
            "Authorization": f"Bearer {token}",
            "Content-Type": "application/json; charset=UTF-8",
            "X-Upload-Content-Type": mime_type,
            "X-Upload-Content-Length": str(file_size_bytes),
        }
        init_resp = session.post(
            init_url,
            headers=init_headers,
            json={"name": file_name, "parents": [folder_id]},
            timeout=(15, 60),
        )
        if init_resp.status_code == 401:
            token = _refresh_creds_if_needed(creds, force=True)
            init_headers["Authorization"] = f"Bearer {token}"
            init_resp = session.post(
                init_url,
                headers=init_headers,
                json={"name": file_name, "parents": [folder_id]},
                timeout=(15, 60),
            )
        if init_resp.status_code not in (200, 201):
            raise RuntimeError(f"Resumable init failed ({init_resp.status_code}): {init_resp.text[:250]}")

        upload_uri = init_resp.headers.get("Location")
        if not upload_uri:
            raise RuntimeError("Missing resumable upload Location header from Google Drive")

        offset = 0
        upload_start_ts = time.monotonic()
        last_progress_emit = 0.0

        def _emit_progress(bytes_sent: int, force: bool = False):
            nonlocal last_progress_emit
            now = time.monotonic()
            if not force and (now - last_progress_emit) < 0.45:
                return
            last_progress_emit = now
            pct = min(99 if bytes_sent < file_size_bytes else 100, int((bytes_sent / file_size_bytes) * 100))
            uploaded_mb = bytes_sent / (1024 * 1024)
            elapsed = max(0.1, now - upload_start_ts)
            speed_mbps = uploaded_mb / elapsed
            sys.stdout.write(
                f"\r\033[K\033[1;35mUploading:\033[0m {pct}% "
                f"({uploaded_mb:.1f}/{total_mb:.1f} MB | {speed_mbps:.1f} MB/s) → Google Drive"
            )
            sys.stdout.flush()
            if progress_callback:
                try:
                    progress_callback(pct, uploaded_mb, total_mb)
                except Exception:
                    pass

        with open(file_path, "rb") as fp:
            while offset < file_size_bytes:
                send_len = min(chunk_size, file_size_bytes - offset)
                end_byte = offset + send_len - 1
                chunk_retries = 0

                while True:
                    token = _refresh_creds_if_needed(creds)
                    body_stream = _ChunkStreamReader(fp, offset, send_len, _emit_progress)
                    put_headers = {
                        "Authorization": f"Bearer {token}",
                        "Content-Length": str(send_len),
                        "Content-Range": f"bytes {offset}-{end_byte}/{file_size_bytes}",
                    }
                    try:
                        resp = session.put(
                            upload_uri,
                            headers=put_headers,
                            data=body_stream,
                            timeout=(15, 300),
                        )
                    except requests.RequestException as req_err:
                        chunk_retries += 1
                        if chunk_retries > _GDRIVE_CHUNK_MAX_RETRIES:
                            raise
                        backoff = 2 ** chunk_retries
                        logger.warning(
                            f"Drive streaming retry {chunk_retries}/{_GDRIVE_CHUNK_MAX_RETRIES} "
                            f"after network error ({backoff}s): {req_err}"
                        )
                        time.sleep(backoff)
                        # Sync exact committed byte offset on Drive before retrying chunk
                        try:
                            probe = session.put(
                                upload_uri,
                                headers={
                                    "Authorization": f"Bearer {_refresh_creds_if_needed(creds)}",
                                    "Content-Length": "0",
                                    "Content-Range": f"bytes */{file_size_bytes}",
                                },
                                timeout=(15, 30),
                            )
                            if probe.status_code in (200, 201):
                                _emit_progress(file_size_bytes, force=True)
                                return probe.json()
                            if probe.status_code == 308:
                                committed_end = _parse_drive_range_end(probe.headers.get("Range", ""))
                                if committed_end is not None and committed_end + 1 > offset:
                                    offset = committed_end + 1
                                    break
                        except Exception:
                            pass
                        continue

                    if resp.status_code in (200, 201):
                        _emit_progress(file_size_bytes, force=True)
                        return resp.json()

                    if resp.status_code == 308:
                        committed_end = _parse_drive_range_end(resp.headers.get("Range", ""))
                        offset = (committed_end + 1) if committed_end is not None else (end_byte + 1)
                        _emit_progress(offset, force=(offset >= file_size_bytes))
                        break

                    if resp.status_code == 401 and chunk_retries < _GDRIVE_CHUNK_MAX_RETRIES:
                        chunk_retries += 1
                        _refresh_creds_if_needed(creds, force=True)
                        continue

                    if resp.status_code in (408, 429, 500, 502, 503, 504) and chunk_retries < _GDRIVE_CHUNK_MAX_RETRIES:
                        chunk_retries += 1
                        backoff = 2 ** chunk_retries
                        logger.warning(
                            f"Drive chunk HTTP {resp.status_code} (retry {chunk_retries}/{_GDRIVE_CHUNK_MAX_RETRIES}, "
                            f"backoff {backoff}s)"
                        )
                        time.sleep(backoff)
                        continue

                    raise RuntimeError(f"Google Drive chunk upload failed ({resp.status_code}): {resp.text[:250]}")

        raise RuntimeError("Upload loop exited without completion response from Google Drive")
    finally:
        session.close()


def upload_to_google_drive(service, file_path, folder_id, progress_callback: Callable = None):
    """
    Uploads a file to Google Drive within a specified folder using high-speed
    streaming resumable uploads (falling back to MediaFileUpload if needed).

    Args:
        service: Authenticated Google Drive API service instance.
        file_path: Local path of the file to upload.
        folder_id: Google Drive folder ID to upload into.
        progress_callback: Optional callable(percent: int, uploaded_mb: float, total_mb: float)
                           invoked continuously during upload for progress reporting.
    """
    file_name = os.path.basename(file_path)
    file_size_bytes = os.path.getsize(file_path)
    file_size_mb = file_size_bytes / (1024 * 1024)

    file_metadata = {
        'name': file_name,
        'parents': [folder_id]
    }
    # Determine mimetype based on file extension, default to video/mp4
    mime_type = 'video/mp4'
    if file_name.lower().endswith('.mov'):
        mime_type = 'video/quicktime'
    elif file_name.lower().endswith('.avi'):
        mime_type = 'video/x-msvideo'
    elif file_name.lower().endswith('.webm'):
        mime_type = 'video/webm'

    try:
        response = None
        creds = _extract_drive_credentials(service)
        if creds and file_size_bytes > 0:
            try:
                response = _upload_via_requests_streaming(
                    creds=creds,
                    file_path=file_path,
                    file_name=file_name,
                    file_size_bytes=file_size_bytes,
                    mime_type=mime_type,
                    folder_id=folder_id,
                    progress_callback=progress_callback,
                )
            except Exception as fast_err:
                logger.warning(f"Fast streaming Drive upload failed ({fast_err}); falling back to MediaFileUpload...")
                response = None

        if response is None:
            fallback_chunk = _choose_drive_chunk_size(file_size_bytes) if file_size_bytes > 0 else _GDRIVE_UPLOAD_CHUNK_SIZE
            media = MediaFileUpload(
                file_path,
                mimetype=mime_type,
                resumable=True,
                chunksize=min(fallback_chunk, _GDRIVE_UPLOAD_CHUNK_SIZE),
            )

            logger.info(
                f"Starting fallback MediaFileUpload for '{file_name}' ({file_size_mb:.1f} MB) "
                f"in {min(fallback_chunk, _GDRIVE_UPLOAD_CHUNK_SIZE) // (1024 * 1024) or 1} MB chunks..."
            )

            request = service.files().create(
                body=file_metadata,
                media_body=media,
                fields='id, webContentLink, webViewLink'
            )

            last_progress_log_time = 0
            while response is None:
                chunk_retries = 0
                while True:
                    try:
                        status, response = request.next_chunk()
                        break
                    except Exception as chunk_err:
                        chunk_retries += 1
                        if chunk_retries > _GDRIVE_CHUNK_MAX_RETRIES:
                            logger.error(
                                f"Google Drive upload chunk failed after {_GDRIVE_CHUNK_MAX_RETRIES} retries: {chunk_err}"
                            )
                            raise
                        backoff = 2 ** chunk_retries
                        logger.warning(
                            f"Google Drive chunk upload error (retry {chunk_retries}/{_GDRIVE_CHUNK_MAX_RETRIES}, "
                            f"backoff {backoff}s): {chunk_err}"
                        )
                        time.sleep(backoff)

                if status is not None:
                    percent = int(status.progress() * 100)
                    uploaded_mb = (status.resumable_progress or 0) / (1024 * 1024)
                    now = time.time()
                    if now - last_progress_log_time >= 1.0:
                        sys.stdout.write(
                            f"\r\033[K\033[1;35mUploading:\033[0m {percent}% "
                            f"({uploaded_mb:.1f}/{file_size_mb:.1f} MB) → Google Drive"
                        )
                        sys.stdout.flush()
                        last_progress_log_time = now
                    if progress_callback:
                        try:
                            progress_callback(percent, uploaded_mb, file_size_mb)
                        except Exception:
                            pass

        # Clear the in-place progress line and log final success
        sys.stdout.write("\r\033[K")
        sys.stdout.flush()

        file_id = response.get('id')
        web_view_link = response.get('webViewLink')
        logger.info(f"✅ File '{file_name}' uploaded to Google Drive ({file_size_mb:.1f} MB). File ID: {file_id}")

        # Make file publicly accessible - necessary for embedding on GitHub Pages
        # Check if permissions already exist to avoid errors on re-runs
        permissions = service.permissions().list(fileId=file_id).execute().get('permissions', [])
        public_permission_exists = any(p.get('type') == 'anyone' and p.get('role') == 'reader' for p in permissions)

        if not public_permission_exists:
            service.permissions().create(
                fileId=file_id,
                body={'role': 'reader', 'type': 'anyone'},
                fields='id'
            ).execute()
            logger.info(f"File '{file_name}' permissions updated to public.")
        else:
            logger.info(f"File '{file_name}' already has public permissions.")

        # Notify 100% complete
        if progress_callback:
            try:
                progress_callback(100, file_size_mb, file_size_mb)
            except Exception:
                pass

        return file_id, web_view_link
    except Exception as e:
        # Clear any lingering progress line
        sys.stdout.write("\r\033[K")
        sys.stdout.flush()
        logger.error(f"Error uploading '{file_name}' to Google Drive: {e}", exc_info=True)
        return None, None

def get_google_drive_embed_url(file_id):
    """Generates a Google Drive embed URL from a file ID using the /preview format."""
    if file_id:
        return f"https://drive.google.com/file/d/{file_id}/preview"
    return None

def delete_from_google_drive(service, file_id: str) -> bool:
    """Deletes a file from Google Drive."""
    try:
        service.files().delete(fileId=file_id).execute()
        logger.info(f"Successfully deleted file with ID: {file_id} from Google Drive.")
        return True
    except HttpError as e:
        # Idempotency: deleting an already-missing Drive file should not fail the overall delete flow.
        status = getattr(e, "status_code", None) or getattr(getattr(e, "resp", None), "status", None)
        if status == 404:
            logger.warning(
                f"Google Drive file already missing (treated as deleted): {file_id}. "
                f"Continuing GitHub cleanup."
            )
            return True
        logger.error(f"Error deleting file with ID: {file_id} from Google Drive: {e}", exc_info=True)
        return False
    except Exception as e:
        logger.error(f"Error deleting file with ID: {file_id} from Google Drive: {e}", exc_info=True)
        return False

# GitHub Functions

def authenticate_github():
    """Authenticates with GitHub API using a Personal Access Token."""
    if not GITHUB_ACCESS_TOKEN or len(GITHUB_ACCESS_TOKEN) < 30:  # Basic check for placeholder/empty token
        logger.error("GITHUB_ACCESS_TOKEN is not set or is invalid. Cannot authenticate with GitHub.")
        return None
    try:
        return Github(GITHUB_ACCESS_TOKEN)
    except Exception as e:
        logger.error(f"Error authenticating with GitHub: {e}")
        return None

def get_github_repo(g):
    """Gets the GitHub repository object."""
    if not GITHUB_USERNAME or not GITHUB_REPO_NAME:
        logger.error("GITHUB_USERNAME or GITHUB_REPO_NAME is not set. Cannot get GitHub repository.")
        return None
    try:
        return g.get_user(GITHUB_USERNAME).get_repo(GITHUB_REPO_NAME)
    except Exception as e:
        logger.error(f"Error getting GitHub repository '{GITHUB_USERNAME}/{GITHUB_REPO_NAME}': {e}")
        logger.error("Please ensure the GitHub username and repository name are correct and the PAT has 'repo' scope.")
        return None

def get_github_file_content(repo, file_path, branch):
    """Fetches content of a file from GitHub."""
    try:
        contents = repo.get_contents(file_path, ref=branch)
        return contents.decoded_content.decode('utf-8')
    except Exception as e:
        logger.warning(f"File '{file_path}' not found or error fetching from GitHub: {e}. Assuming empty or new file.")
        return None

def update_and_commit_github_file(repo, file_path, new_content, commit_message, branch, max_retries: int = 3):
    """
    Updates a file and commits it to GitHub.
    Returns the SHA of the new commit if successful, otherwise None.
    """
    for attempt in range(1, max_retries + 1):
        try:
            sha = None
            try:
                contents = repo.get_contents(file_path, ref=branch)
                sha = contents.sha
                logger.info(f"Found existing file '{file_path}' with SHA: {sha}")
            except Exception:
                logger.info(f"File '{file_path}' does not exist, will create it.")

            if sha:
                commit = repo.update_file(file_path, commit_message, new_content, sha, branch=branch)
                logger.info(f"Successfully updated and committed '{file_path}' to '{branch}' branch. Commit SHA: {commit['commit'].sha}")
            else:
                commit = repo.create_file(file_path, commit_message, new_content, branch=branch)
                logger.info(f"Successfully created and committed '{file_path}' to '{branch}' branch. Commit SHA: {commit['commit'].sha}")

            return commit['commit'].sha
        except GithubException as e:
            status = getattr(e, "status", None)
            is_conflict = status == 409 or "does not match" in str(e).lower()
            if is_conflict and attempt < max_retries:
                delay = 0.6 * attempt
                logger.warning(
                    f"GitHub conflict while committing '{file_path}' (attempt {attempt}/{max_retries}). "
                    f"Retrying in {delay:.1f}s..."
                )
                time.sleep(delay)
                continue

            logger.error(f"Error committing file '{file_path}' to GitHub: {e}", exc_info=True)
            return None
        except Exception as e:
            logger.error(f"Error committing file '{file_path}' to GitHub: {e}", exc_info=True)
            return None

    return None


def _load_videos_json_and_sha(repo, branch: str) -> tuple[list, Optional[str]]:
    """Loads videos.json list and current blob SHA (if file exists)."""
    try:
        contents = repo.get_contents(GITHUB_VIDEOS_JSON_PATH, ref=branch)
        raw = contents.decoded_content.decode('utf-8')
        parsed = json.loads(raw) if raw else []
        if not isinstance(parsed, list):
            parsed = []
        return parsed, contents.sha
    except Exception:
        return [], None


def _video_entries_match(a: dict, b: dict) -> bool:
    """Best-effort identity matching for videos.json entries."""
    a_drive = str(a.get("googleDriveFileId") or "").strip()
    b_drive = str(b.get("googleDriveFileId") or "").strip()
    if a_drive and b_drive and a_drive == b_drive:
        return True

    a_commit = str(a.get("commitSha") or "").strip()
    b_commit = str(b.get("commitSha") or "").strip()
    if a_commit and b_commit and a_commit == b_commit:
        return True

    a_download = str(a.get("downloadUrl") or "").strip()
    b_download = str(b.get("downloadUrl") or "").strip()
    if a_download and b_download and a_download == b_download:
        return True

    a_embed = str(a.get("embedUrl") or "").strip()
    b_embed = str(b.get("embedUrl") or "").strip()
    if a_embed and b_embed and a_embed == b_embed:
        return True

    a_title = str(a.get("title") or "").strip()
    b_title = str(b.get("title") or "").strip()
    a_ts = int(a.get("timestamp") or 0)
    b_ts = int(b.get("timestamp") or 0)
    return bool(a_title and b_title and a_title == b_title and a_ts > 0 and b_ts > 0 and abs(a_ts - b_ts) <= 5)


def _merge_video_entry(existing: dict, incoming: dict) -> dict:
    merged = dict(existing or {})
    for key, value in incoming.items():
        if value is None:
            continue
        if isinstance(value, str) and value.strip() == "":
            continue
        merged[key] = value
    if "timestamp" in incoming:
        try:
            merged["timestamp"] = int(incoming.get("timestamp") or merged.get("timestamp") or int(time.time()))
        except Exception:
            pass
    return merged


def upsert_video_entry_merge_safe(
    repo,
    entry: dict,
    commit_message: str,
    branch: str,
    max_retries: int = 6,
) -> Optional[str]:
    """Upserts a video entry into videos.json with conflict-safe merge retries."""
    candidate = dict(entry or {})
    for attempt in range(1, max_retries + 1):
        videos, sha = _load_videos_json_and_sha(repo, branch)

        if not isinstance(videos, list):
            videos = []

        match_index = -1
        for idx, current in enumerate(videos):
            if isinstance(current, dict) and _video_entries_match(current, candidate):
                match_index = idx
                break

        if match_index >= 0:
            merged = _merge_video_entry(videos[match_index], candidate)
            del videos[match_index]
            videos.insert(0, merged)
        else:
            videos.insert(0, candidate)

        content = json.dumps(videos, indent=4)
        try:
            if sha:
                commit = repo.update_file(GITHUB_VIDEOS_JSON_PATH, commit_message, content, sha, branch=branch)
            else:
                commit = repo.create_file(GITHUB_VIDEOS_JSON_PATH, commit_message, content, branch=branch)
            commit_sha = commit['commit'].sha
            logger.info(
                f"Upserted videos.json entry for '{candidate.get('title', 'unknown')}' "
                f"on attempt {attempt}/{max_retries}. Commit SHA: {commit_sha}"
            )
            return commit_sha
        except GithubException as e:
            status = getattr(e, "status", None)
            is_conflict = status == 409 or "does not match" in str(e).lower()
            if is_conflict and attempt < max_retries:
                delay = 0.4 * attempt
                logger.warning(
                    f"Conflict while upserting videos.json (attempt {attempt}/{max_retries}). "
                    f"Retrying in {delay:.1f}s..."
                )
                time.sleep(delay)
                continue
            logger.error(f"Failed upserting videos.json entry: {e}", exc_info=True)
            return None
        except Exception as e:
            logger.error(f"Failed upserting videos.json entry: {e}", exc_info=True)
            return None

    return None


def _video_entry_exists(repo, branch: str, entry: dict) -> bool:
    """Checks whether videos.json already contains an entry matching candidate identity."""
    videos, _ = _load_videos_json_and_sha(repo, branch)
    if not isinstance(videos, list):
        logger.debug(f"videos.json is not a list, got {type(videos)}")
        return False
    for current in videos:
        if isinstance(current, dict) and _video_entries_match(current, entry):
            return True
    # Debug: show what was found vs expected
    logger.debug(f"Entry not found. Expected title: {entry.get('title')}, timestamp: {entry.get('timestamp')}")
    logger.debug(f"Found {len(videos)} entries in videos.json")
    return False


def _verify_entry_exists_with_retry(repo, branch: str, entry: dict, max_retries: int = 4) -> bool:
    """Verifies entry exists in videos.json with exponential backoff retries."""
    for attempt in range(1, max_retries + 1):
        if _video_entry_exists(repo, branch, entry):
            logger.info(f"Entry verified on attempt {attempt}/{max_retries}")
            return True
        
        if attempt < max_retries:
            delay = 2.0 * attempt  # 2s, 4s, 6s, 8s
            logger.warning(
                f"Entry verification pending (attempt {attempt}/{max_retries}). "
                f"Retrying in {delay:.1f}s..."
            )
            time.sleep(delay)
    
    logger.error(f"Entry verification failed after {max_retries} attempts")
    return False


def _video_entry_has_commit_sha(repo, branch: str, entry: dict, expected_commit_sha: str) -> bool:
    """Checks whether a matched videos.json entry has the expected commitSha persisted."""
    expected = str(expected_commit_sha or "").strip()
    if not expected:
        return False

    videos, _ = _load_videos_json_and_sha(repo, branch)
    if not isinstance(videos, list):
        return False

    for current in videos:
        if not isinstance(current, dict):
            continue
        if _video_entries_match(current, entry):
            current_commit = str(current.get("commitSha") or "").strip()
            return current_commit == expected
    return False

def get_commit_details(commit_sha: str):
    """
    Fetches details for a given commit SHA from GitHub.
    Returns a dictionary with commit info or None if not found/error.
    """
    g = authenticate_github()
    if not g:
        logger.error("GitHub authentication failed for get_commit_details.")
        return None
    
    repo = get_github_repo(g)
    if not repo:
        logger.error("Could not access GitHub repository for get_commit_details.")
        return None
    
    try:
        commit = repo.get_commit(sha=commit_sha)
        return {
            "sha": commit.sha,
            "author_name": commit.author.name if commit.author else "Unknown",
            "author_email": commit.author.email if commit.author else "Unknown",
            "date": commit.commit.author.date.isoformat(),
            "message": commit.commit.message,
            "html_url": commit.html_url
        }
    except Exception as e:
        logger.error(f"Error fetching commit details for SHA {commit_sha}: {e}")
        return None

def _normalize_engine_version_tag(raw_value) -> Optional[str]:
    if raw_value is None:
        return None
    text = str(raw_value).strip().lower()
    if not text:
        return None
    if "5.0" in text or text.startswith("v5") or text in {"5", "fast", "balanced", "full"}:
        return "v5.0"
    if "4.5" in text or text in {"off", "disabled"}:
        return "v4.5"
    if "4.2" in text:
        return "v4.2"
    if "4.0" in text or text.startswith("v4"):
        return "v4.0"
    return None


def _resolve_video_engine_metadata(processed_video_path: Optional[str], upload_ts: int) -> Tuple[str, Optional[str]]:
    """Resolve GlyphMotion engineVersion ('v5.0'/'v4.5'/'v4.0') and optional v5Profile for videos.json."""
    stats = None
    telemetry = None
    v5_profile = None

    if processed_video_path:
        stem = os.path.splitext(processed_video_path)[0]
        for cand in (f"{processed_video_path}.stats.json", f"{stem}.stats.json"):
            if os.path.isfile(cand):
                try:
                    with open(cand, "r", encoding="utf-8") as fh:
                        loaded = json.load(fh)
                    if isinstance(loaded, dict):
                        stats = loaded
                        break
                except Exception:
                    pass
        for cand in (f"{processed_video_path}.telemetry.json", f"{stem}.telemetry.json"):
            if os.path.isfile(cand):
                try:
                    with open(cand, "r", encoding="utf-8") as fh:
                        loaded = json.load(fh)
                    if isinstance(loaded, dict):
                        telemetry = loaded
                        break
                except Exception:
                    pass

    for src in (stats, telemetry, (telemetry or {}).get("v5_telemetry") if isinstance(telemetry, dict) else None):
        if isinstance(src, dict):
            prof = src.get("v5_profile") or src.get("V5_Profile") or src.get("v5Profile")
            if isinstance(prof, str) and prof.strip():
                v5_profile = prof.strip()
                break

    ot_mod = sys.modules.get("ot")
    if ot_mod is not None and hasattr(ot_mod, "detect_engine_version_tag"):
        try:
            tag = ot_mod.detect_engine_version_tag(
                v5_profile=v5_profile,
                stats=stats,
                telemetry=telemetry,
                timestamp=upload_ts,
                video_path=processed_video_path,
            )
            return tag, v5_profile
        except Exception:
            pass

    for src in (stats, telemetry, (telemetry or {}).get("v5_telemetry") if isinstance(telemetry, dict) else None):
        if not isinstance(src, dict):
            continue
        for key in ("Engine_Version", "engine_version", "engineVersion", "engine_epoch", "version"):
            tag = _normalize_engine_version_tag(src.get(key))
            if tag is not None:
                return tag, v5_profile
        if src.get("v5_enabled") is not None:
            return ("v5.0" if bool(src.get("v5_enabled")) else "v4.5"), v5_profile

    if processed_video_path and os.path.isfile(processed_video_path):
        try:
            res = subprocess.run(
                ["ffprobe", "-v", "error", "-show_entries", "format_tags", "-of", "json", processed_video_path],
                capture_output=True,
                text=True,
                timeout=10,
            )
            if res.returncode == 0 and res.stdout:
                tags = (json.loads(res.stdout).get("format") or {}).get("tags") or {}
                for key in ("comment", "engine_version", "glyphmotion_version", "description", "encoder"):
                    tag = _normalize_engine_version_tag(tags.get(key))
                    if tag is not None:
                        return tag, v5_profile
        except Exception:
            pass

    v5_cutoff = datetime(2026, 12, 5, 16, 0, tzinfo=timezone.utc).timestamp()   # 2026-12-05T21:30:00+05:30
    v45_cutoff = datetime(2026, 11, 20, 8, 0, tzinfo=timezone.utc).timestamp()  # 2026-11-20T13:30:00+05:30
    if upload_ts >= v5_cutoff:
        return "v5.0", v5_profile
    if upload_ts >= v45_cutoff:
        return "v4.5", v5_profile
    return "v4.0", v5_profile


# Main Integration Functions

async def update_github_pages_with_video(processed_video_path: str, original_video_title: str, description: str = "", progress_callback: Callable = None) -> Tuple[bool, Optional[str], Optional[str]]:
    """
    Uploads processed video to Google Drive, generates embed link,
    and updates videos.json on GitHub Pages.

    Args:
        processed_video_path: Path to the processed video file.
        original_video_title: Title for the video entry.
        description: Description for the video entry.
        progress_callback: Optional callable(percent, uploaded_mb, total_mb)
                           forwarded to the Google Drive upload for live progress.
    Returns a tuple: (success_status: bool, commit_sha: Optional[str], download_url: Optional[str])
    """
    def _run_update_flow() -> Tuple[bool, Optional[str], Optional[str]]:
        logger.info(f"Starting GitHub Pages update process for: {processed_video_path}")

        drive_service = authenticate_google_drive()
        if not drive_service:
            logger.error("Google Drive authentication failed. Aborting GitHub Pages update.")
            return False, None, None

        # 2. Get or Create Google Drive Output Folder
        folder_id = get_or_create_google_drive_folder(drive_service, GOOGLE_DRIVE_OUTPUT_FOLDER_NAME)
        if not folder_id:
            logger.error("Could not get or create Google Drive output folder. Aborting GitHub Pages update.")
            return False, None, None

        if not os.path.exists(processed_video_path):
            logger.error(f"Processed video file not found on disk: '{processed_video_path}'. "
                         f"Check that ot.py saved it at exactly this path (watch for dot-in-title truncation bugs).")
            return False, None, None
        file_id, web_view_link = upload_to_google_drive(
            drive_service, processed_video_path, folder_id,
            progress_callback=progress_callback
        )
        if not file_id:
            logger.error(f"Failed to upload {processed_video_path} to Google Drive. Aborting GitHub Pages update.")
            return False, None, None

        # CORRECTED LINE: Ensure the embed URL uses the /preview format
        embed_url = get_google_drive_embed_url(file_id)
        if not embed_url:
            logger.error("Failed to generate Google Drive embed URL. Aborting GitHub Pages update.")
            return False, None, None

        logger.info(f"Google Drive Embed URL: {embed_url}")
        logger.info(f"Google Drive Web View Link: {web_view_link}")

        g = authenticate_github()
        if not g:
            logger.error("GitHub authentication failed. Aborting GitHub Pages update.")
            return False, None, None

        repo = get_github_repo(g)
        if not repo:
            logger.error("Could not access GitHub repository. Aborting GitHub Pages update.")
            return False, None, None

        upload_ts = int(time.time())
        engine_version, engine_profile = _resolve_video_engine_metadata(processed_video_path, upload_ts)
        new_video_entry = {
            "title": original_video_title,
            "description": description,
            "embedUrl": embed_url,
            "downloadUrl": web_view_link,  # Provide webViewLink for direct download/view
            "timestamp": upload_ts,  # Unix timestamp for sorting
            "googleDriveFileId": file_id,  # Store for potential future management
            "engineVersion": engine_version,
            "commitSha": ""  # Kept empty to avoid mandatory second commit backfill.
        }
        if engine_profile:
            new_video_entry["v5Profile"] = engine_profile
        commit_message = f"Add processed video: {original_video_title}"

        # Notify caller that upload is done and we're now committing to GitHub
        if progress_callback:
            try:
                progress_callback(-1, 0, 0)  # Special sentinel: -1 means "committing to GitHub"
            except Exception:
                pass

        # 6. Merge-safe upsert into videos.json (initial publish commit)
        initial_commit_sha = upsert_video_entry_merge_safe(
            repo,
            new_video_entry,
            commit_message,
            GITHUB_BRANCH,
        )

        if not initial_commit_sha:
            logger.error("Failed to make initial commit for new video entry.")
            return False, None, None

        logger.info(f"Successfully created initial commit for '{original_video_title}'. SHA: {initial_commit_sha}")

        # 7. Self-check: ensure entry exists after initial publish commit (with retry logic)
        if not _verify_entry_exists_with_retry(repo, GITHUB_BRANCH, new_video_entry, max_retries=4):
            logger.error(
                f"Publish verification failed for '{original_video_title}' after initial upsert. "
                "Aborting to avoid silent publish drift."
            )
            return False, None, None

        # 8. Stamp the entry with the initial commit SHA so admin commit-details always work.
        stamped_entry = dict(new_video_entry)
        stamped_entry["commitSha"] = initial_commit_sha
        metadata_commit_sha = upsert_video_entry_merge_safe(
            repo,
            stamped_entry,
            f"Stamp commit SHA metadata: {original_video_title}",
            GITHUB_BRANCH,
        )
        if not metadata_commit_sha:
            logger.error(
                f"Failed to stamp commitSha metadata for '{original_video_title}'. "
                "Aborting to avoid publishing entries without commit identity."
            )
            return False, None, None

        # Verify metadata stamp commit with retry logic
        for attempt in range(1, 5):
            if _video_entry_has_commit_sha(repo, GITHUB_BRANCH, stamped_entry, initial_commit_sha):
                logger.info(f"commitSha verification passed on attempt {attempt}/4")
                break
            if attempt < 4:
                delay = 2.0 * attempt
                logger.warning(
                    f"commitSha verification pending (attempt {attempt}/4). "
                    f"Retrying in {delay:.1f}s..."
                )
                time.sleep(delay)
            else:
                logger.error(
                    f"commitSha verification failed for '{original_video_title}' after metadata stamp commit "
                    f"{metadata_commit_sha}."
                )
                return False, None, None
        
        logger.info(
            f"Publish verification passed for '{original_video_title}' with commitSha={initial_commit_sha}. "
            f"Metadata commit SHA: {metadata_commit_sha}"
        )
        return True, initial_commit_sha, web_view_link

    return await asyncio.to_thread(_run_update_flow)

async def delete_video_from_drive_and_github(
    file_id: Optional[str] = None,
    commit_sha: Optional[str] = None,
    video_title: Optional[str] = None,
    video_timestamp: Optional[int] = None,
) -> bool:
    """
    Deletes a video from Google Drive and removes its entry from videos.json on GitHub.
    """
    def _run_delete_flow() -> bool:
        logger.info(
            "Initiating deletion request with identifiers: "
            f"file_id={file_id}, commit_sha={commit_sha}, "
            f"title={video_title}, timestamp={video_timestamp}"
        )

        if not any([file_id, commit_sha, video_title]):
            logger.error("Deletion requires at least one identifier (file_id, commit_sha, or title).")
            return False

        # 1. Try Google Drive deletion first, but never abort GitHub cleanup on Drive-side failures.
        drive_delete_success = False
        drive_service = authenticate_google_drive()
        if not drive_service:
            logger.warning("Google Drive authentication failed. Continuing with GitHub cleanup only.")
        else:
            if file_id:
                drive_delete_success = delete_from_google_drive(drive_service, file_id)
                if not drive_delete_success:
                    logger.warning(
                        f"Could not delete file {file_id} from Google Drive. "
                        "Continuing with GitHub cleanup to keep frontend state consistent."
                    )
            else:
                logger.info("No direct Drive file ID provided; Drive deletion will use matched videos.json entries.")

        g = authenticate_github()
        if not g:
            logger.error("GitHub authentication failed. Cannot clean up videos.json.")
            return False

        repo = get_github_repo(g)
        if not repo:
            logger.error("Could not access GitHub repository. Cannot clean up videos.json.")
            return False

        existing_content = get_github_file_content(repo, GITHUB_VIDEOS_JSON_PATH, GITHUB_BRANCH)
        videos_data = []
        if existing_content:
            try:
                videos_data = json.loads(existing_content)
                if not isinstance(videos_data, list):
                    logger.warning(f"{GITHUB_VIDEOS_JSON_PATH} content is not a list. Treating as empty list for delete safety.")
                    videos_data = []
            except json.JSONDecodeError:
                logger.warning(f"Error decoding existing {GITHUB_VIDEOS_JSON_PATH}. Treating as empty list for delete safety.")
                videos_data = []
        else:
            logger.warning(f"{GITHUB_VIDEOS_JSON_PATH} is empty or not found. Nothing to delete from GitHub list.")
            # Idempotent success: Drive was attempted above; frontend state is already effectively clean.
            return True

        original_video_title = video_title or "Unknown Video"
        initial_count = len(videos_data)
        matched_entries = []

        def _matches(video: dict) -> bool:
            video_file_id = str(video.get("googleDriveFileId") or "").strip()
            video_commit_sha = str(video.get("commitSha") or "").strip()
            video_title_value = str(video.get("title") or "").strip()

            matches_file_id = bool(file_id and video_file_id == str(file_id).strip())
            matches_commit_sha = bool(commit_sha and video_commit_sha == str(commit_sha).strip())

            matches_title = bool(video_title and video_title_value == str(video_title).strip())
            matches_title_and_timestamp = False
            if matches_title and video_timestamp is not None:
                try:
                    matches_title_and_timestamp = int(video.get("timestamp")) == int(video_timestamp)
                except Exception:
                    matches_title_and_timestamp = False

            # Priority: exact file_id/commitSha. Title requires timestamp when provided.
            return matches_file_id or matches_commit_sha or matches_title_and_timestamp or (matches_title and video_timestamp is None)

        for video in videos_data:
            if _matches(video):
                matched_entries.append(video)

        matched_drive_ids = [
            str(entry.get("googleDriveFileId") or "").strip()
            for entry in matched_entries
            if entry.get("googleDriveFileId")
        ]

        if drive_service and not file_id and matched_drive_ids:
            for matched_drive_id in matched_drive_ids:
                deleted = delete_from_google_drive(drive_service, matched_drive_id)
                if not deleted:
                    logger.warning(
                        f"Could not delete matched Drive file {matched_drive_id}. Continuing with GitHub cleanup."
                    )

        new_videos_data = [video for video in videos_data if not _matches(video)]
        
        if len(new_videos_data) < initial_count:
            # Find the title of the deleted video for the commit message
            deleted_video_entry = matched_entries[0] if matched_entries else None
            if deleted_video_entry:
                original_video_title = deleted_video_entry.get("title", original_video_title)
            
            new_json_content = json.dumps(new_videos_data, indent=4)
            identifier_hint = commit_sha or file_id or f"{video_title or 'unknown'}"
            if commit_sha:
                short_ref = str(commit_sha)[:7]
                commit_message = f"Delete processed video: {original_video_title} (ref {short_ref})"
            else:
                commit_message = f"Delete processed video: {original_video_title} (ref: {identifier_hint})"

            github_commit_success = update_and_commit_github_file(repo, GITHUB_VIDEOS_JSON_PATH, new_json_content, commit_message, GITHUB_BRANCH)
            
            if github_commit_success:
                logger.info(f"Successfully removed entry for '{original_video_title}' from {GITHUB_VIDEOS_JSON_PATH} and committed.")
                return True
            else:
                logger.error(f"Failed to commit updated {GITHUB_VIDEOS_JSON_PATH} after deleting from Drive.")
                return False
        else:
            logger.warning(
                f"No matching entry found in {GITHUB_VIDEOS_JSON_PATH} for "
                f"file_id={file_id}, commit_sha={commit_sha}, title={video_title}, timestamp={video_timestamp}. "
                "Treating as already deleted (idempotent success)."
            )
            return True

    return await asyncio.to_thread(_run_delete_flow)


# Example usage (for testing this script directly, not part of tg.py integration)
async def test_github_pages_updater():
    # This path needs to be a real video file on your system for testing
    test_video_file = "path/to/your/test_video.mp4"
    if not os.path.exists(test_video_file):
        logger.error(f"Test video file not found: {test_video_file}. Please update path or create file.")
        return

    # Set environment variables for testing:
    # export GITHUB_ACCESS_TOKEN="YOUR_TOKEN"
    # export GITHUB_USERNAME="YOUR_USERNAME"
    # export GITHUB_REPO_NAME="YOUR_REPO_NAME"

    # The first run will open a browser for Google authentication.

    success, commit_sha, download_url = await update_github_pages_with_video(
        processed_video_path=test_video_file,
        original_video_title=f"Test Video {datetime.now().strftime('%Y-%m-%d %H:%M')}",
        description="This is a test video uploaded via the script."
    )
    if success:
        print(f"\nTest update successful! Commit SHA: {commit_sha}, Download URL: {download_url}")
    else:
        print("\nTest update failed.")

# Example usage for deletion (for testing this script directly)
async def test_delete_video():
    # Replace with an actual Google Drive File ID from your videos.json
    file_id_to_delete = "YOUR_GOOGLE_DRIVE_FILE_ID_HERE" 
    if file_id_to_delete == "YOUR_GOOGLE_DRIVE_FILE_ID_HERE":
        logger.error("Please replace 'YOUR_GOOGLE_DRIVE_FILE_ID_HERE' with a real file ID to test deletion.")
        return

    success = await delete_video_from_drive_and_github(file_id_to_delete)
    if success:
        print(f"\nTest deletion of {file_id_to_delete} successful!")
    else:
        print(f"\nTest deletion of {file_id_to_delete} failed.")


if __name__ == "__main__":
    # To run this directly for testing:
    # 1. Make sure you have client_secret.json in the same directory.
    # 2. Set GITHUB_ACCESS_TOKEN, GITHUB_USERNAME, GITHUB_REPO_NAME environment variables.
    # 3. Replace "path/to/your/test_video.mp4" with a real video file for update test.
    # 4. Replace "YOUR_GOOGLE_DRIVE_FILE_ID_HERE" with a real file ID for delete test.
    # 5. Uncomment the asyncio.run(...) lines below for the test you want to run.
    import asyncio
    # asyncio.run(test_github_pages_updater())
    # asyncio.run(test_delete_video())
    logger.info("This script is primarily designed to be imported and used by tg.py.")
    logger.info("Uncomment the test functions and set up credentials to test directly.")
