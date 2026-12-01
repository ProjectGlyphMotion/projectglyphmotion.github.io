import os
from pathlib import Path


_PROJECT_ROOT = Path(__file__).resolve().parent
_DEFAULT_ENV_FILE = _PROJECT_ROOT / ".env"


def load_env_file(env_file: str = ".env") -> None:
    """Loads simple KEY=VALUE pairs from an env file into os.environ.

    Existing environment variables are preserved and not overridden.
    Supports optional single or double quoted values.
    """
    path = _PROJECT_ROOT / env_file
    if not path.exists() or not path.is_file():
        return

    for raw_line in path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue

        key, value = line.split("=", 1)
        key = key.strip()
        value = value.strip()

        if value and len(value) >= 2 and value[0] == value[-1] and value[0] in {"\"", "'"}:
            value = value[1:-1]

        if key and key not in os.environ:
            os.environ[key] = value


def get_env(name: str, default: str | None = None) -> str | None:
    """Returns an environment variable value, or default when unset/blank."""
    value = os.getenv(name)
    if value is None:
        return default

    value = value.strip()
    return value if value else default


def sanitize_local_env() -> None:
    """Ensure ~/.local/bin, ~/.local/lib, and project ffmpeg_local/lib are in PATH/LD_LIBRARY_PATH."""
    home = Path.home()
    local_bin = str(home / ".local" / "bin")
    local_lib = str(home / ".local" / "lib")
    project_ffmpeg_lib = str(_PROJECT_ROOT / "ffmpeg_local" / "lib")

    current_path = os.environ.get("PATH", "")
    path_parts = [p for p in current_path.split(os.pathsep) if p]
    if local_bin not in path_parts:
        os.environ["PATH"] = f"{local_bin}{os.pathsep}{current_path}" if current_path else local_bin

    current_ld = os.environ.get("LD_LIBRARY_PATH", "")
    ld_parts = [p for p in current_ld.split(os.pathsep) if p]
    prepend_libs = []
    if local_lib not in ld_parts:
        prepend_libs.append(local_lib)
    if os.path.isdir(project_ffmpeg_lib) and project_ffmpeg_lib not in ld_parts:
        prepend_libs.append(project_ffmpeg_lib)
    if prepend_libs:
        prefix = os.pathsep.join(prepend_libs)
        os.environ["LD_LIBRARY_PATH"] = f"{prefix}{os.pathsep}{current_ld}" if current_ld else prefix


load_env_file()
sanitize_local_env()

