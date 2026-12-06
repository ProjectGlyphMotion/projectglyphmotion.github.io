```text
╔══════════════════════════════════════════════════════════════════════════════════════════════╗
║                                     ◈  P R O J E C T  ◈                                      ║
║   ██████╗ ██╗  ██╗   ██╗██████╗ ██╗  ██╗███╗   ███╗ ██████╗ ████████╗██╗ ██████╗ ███╗   ██╗  ║
║  ██╔════╝ ██║  ╚██╗ ██╔╝██╔══██╗██║  ██║████╗ ████║██╔═══██╗╚══██╔══╝██║██╔═══██╗████╗  ██║  ║
║  ██║  ███╗██║   ╚████╔╝ ██████╔╝███████║██╔████╔██║██║   ██║   ██║   ██║██║   ██║██╔██╗ ██║  ║
║  ██║   ██║██║    ╚██╔╝  ██╔═══╝ ██╔══██║██║╚██╔╝██║██║   ██║   ██║   ██║██║   ██║██║╚██╗██║  ║
║  ╚██████╔╝███████╗██║   ██║     ██║  ██║██║ ╚═╝ ██║╚██████╔╝   ██║   ██║╚██████╔╝██║ ╚████║  ║
║   ╚═════╝ ╚══════╝╚═╝   ╚═╝     ╚═╝  ╚═╝╚═╝     ╚═╝ ╚═════╝    ╚═╝   ╚═╝ ╚═════╝ ╚═╝  ╚═══╝  ║
║                                                                                              ║
║      [ ENGINE v5.0.0 ] · Zero-Extra-NN Relational MOT · 2-Pass Memory-Safe 4K Pipeline       ║
╠══════════════════════════════════════════════════════════════════════════════════════════════╣
║   ┌──────────────┐     ┌───────────────────────────────────────────────────────────────────┐ ║
║   │  4K / 1080p  │────▶│  PASS 1/2 : Fast GMC + FP16 YOLOv8m + Stride-8 P3+HSV (0 ReID NN) │ ║
║   │ Video Stream │     └──────────────────────────────┬────────────────────────────────────┘ ║
║   └──────┬───────┘                                    │                                      ║
║          │                 ┌──────────────────────────┴──────────────────────────┐           ║
║          │                 ▼                                                     ▼           ║
║          │     ┌───────────────────────┐                           ┌───────────────────────┐ ║
║          │     │     Clean Motion      │                           │   Collisions & Cuts   │ ║
║          │     │  BoT-SORT / ByteTrack │                           │ 5-Slot Bank · Witness │ ║
║          │     └───────────┬───────────┘                           │ V13/V14 QUBO · Cut 2B │ ║
║          │                 │                                       └───────────┬───────────┘ ║
║          │                 └────────────▶ ┌───────────────────────┐ ◀──────────┘             ║
║          │                                │ Track Metadata Store  │ (0 raw 4K frames in RAM) ║
║   (Audio │                                └───────────┬───────────┘                          ║
║   Bypass)│                                            ▼                                      ║
║          │                                ┌───────────────────────┐                          ║
║          │                                │ TrackletGraphStitcher │──(online bypass)──┐      ║
║          │                                └───────────┬───────────┘                   │      ║
║          │                                            ▼                               ▼      ║
║          │     ┌───────────────────────┐  ┌───────────────────────────────────────────────┐  ║
║          └────▶│  Tagged HEVC + Audio  │◀─│ PASS 2/2 : Zero-YOLO Decode + ROI HFDR + NVENC│  ║
║                └───────────────────────┘  └───────────────────────────────────────────────┘  ║
╚══════════════════════════════════════════════════════════════════════════════════════════════╝
```

# ProjectGlyphMotion v5.0 🌀✨
---
**Active Production Engine:** `GlyphMotion v5.0.0` (Zero-Extra-NN Backbone `P3+HSV` Prototype Bank, Witness Gossip Graph, Classical QUBO Island Solver, Track-Aware Overlap Suppression, Scale- & Tint-Invariant Constellation Cut Rescue, Bounded-Window Tracklet Graph Stitcher, and 4K Async Adaptive HFDR + NVENC Pipeline)


- This Repo Includes Our Backend & Frontend Code
- This also includes the code for our whole video processing pipeline that includes the YOLOv8 model.
- The pipeline code is at ot.py (object_tracker) and can be executed standalone with designated command line arguments. For the ot.py to run via the online architecture, tg.py (telegram.py) is there to handle it. tg.py also handles all the other sub files individually.

  
[Deployable Website Documentation](https://projectglyphmotion.studio/documentation.html)

[Our Website](https://projectglyphmotion.studio/)

### Architecture Blueprints (`arc_design/`)

Full-screen system architecture maps for **v4.0**, **v4.5**, and **v5.0** live under [`arc_design/`](arc_design/) and can be explored interactively (with step-by-step animated video flow, spotlight focus mode, native fullscreen, and local SVG / bit-perfect PNG export) in [`documentation.html#architecture-maps`](https://projectglyphmotion.studio/documentation.html#architecture-maps):

| Version | Blueprint | Architectural Scope |
| :--- | :--- | :--- |
| **v4.0** | [`arc_design/GlyphMotion_Architecture_v4.0.svg`](arc_design/GlyphMotion_Architecture_v4.0.svg) | `recon.py` pre-flight normalisation, 3-thread bounded FIFO pipeline (Reader, Inference, Writer), Mode A/B HFDR + PID feedback loop, and direct source audio bypass. |
| **v4.5** | [`arc_design/GlyphMotion_Architecture_v4.5.svg`](arc_design/GlyphMotion_Architecture_v4.5.svg) | 4K hardware pre-transcode (`NVDEC→NVENC`), 5-stage decoupled async pipeline across 4 bounded FIFOs, Greedy Batch FP16 GPU, TrackTrack-Fast, `cv2.boundingRect()` ROI-cropped HFDR, zero-copy `memoryview` inline NVENC, and concurrent Drive upload ∥ quality evaluation. |
| **v5.0** | [`arc_design/GlyphMotion_Architecture_v5.0.svg`](arc_design/GlyphMotion_Architecture_v5.0.svg) | Standalone single-file `ot.py` profile router (`flagship` / `fast` / `online` / `--legacy_v45`), Pass 1/2 metadata-only tracking (Fast Adaptive GMC, Stride-8 `P3+HSV` Detect hook, TAI, 5-Slot Occlusion Bank, Witness Gossip, V13/V14 QUBO, 3-Stage Hard-Cut Constellation Rescue), `TrackletGraphStitcher` global bridge, and Pass 2/2 zero-YOLO ROI-Slice HFDR + 4-tier automatic MP4/JSON version tagging. |

- [`arc_design/arch_svgs.js`](arc_design/arch_svgs.js) bundles the three scoped SVGs for zero-CORS inline rendering, live flow playback, and local HiDPI PNG export on both `file://` and hosted deployments.

### Secrets Configuration

All runtime secrets are now loaded from a single external `.env` file.

1. Create a real env file from the template:

```bash
cp .env.example .env
```

2. Fill required values in `.env`:
- `JWT_SECRET_KEY`
- `GITHUB_ACCESS_TOKEN` (and/or `GITHUB_PAT` for `web_server_public.py`)
- `GITHUB_USERNAME`
- `GITHUB_REPO_NAME`

**OPTIONAL** (only if you want to enable the Telegram bot):
- `TELEGRAM_BOT_TOKEN` (set `ENABLE_TELEGRAM=true` to use it)
- Then install: `pip install python-telegram-bot`

**NOTE:** Telegram support is optional due to regional bans. The script will run in web-server-only mode if Telegram is disabled.

3. Keep `.env` private. It is ignored by git via `.gitignore`.

### Here Is Our File Structure 

```bash
├── index.html                  # Main web interface (frontend)
├── admin.html                  # Admin login page
├── admin_tracker.html          # Admin dashboard for tracking processed videos and request origins and other analytics like uptime, etc.
├── manifest.json               # PWA: Web App Manifest for installability
├── service-worker.js           # PWA: Service Worker for offline capabilities and caching
├── arc_design/                 # Full-screen architecture blueprints & inline bundle for documentation.html
│   ├── GlyphMotion_Architecture_v4.0.svg  # v4.0 3-thread FIFO & pre-flight architecture map
│   ├── GlyphMotion_Architecture_v4.5.svg  # v4.5 5-stage async & zero-copy pipeline architecture map
│   ├── GlyphMotion_Architecture_v5.0.svg  # v5.0 2-pass surgical relational MOT architecture map
│   └── arch_svgs.js                       # Scoped inline SVG bundle (enables file:// live flow & PNG export)
├── images/
    └── project-glyph-motion.ico  # Favicon for the website
    └── project-glyph-motion.png  # Project logo
    └── project-glyph-motion-192x192.png   # PWA icon (192x192)
    └── project-glyph-motion-512x512.png   # PWA icon (512x512)
    └── project-glyph-motion-maskable.png  # PWA maskable icon
    └── thumbnail_fallback.jpg  # Fallback thumbnail for videos
├── input/                      # Directory for uploaded video files (processed by the backend)
├── output/                     # Directory for processed video files (generated by the backend)
├── yolov8m.pt                  # Actual Pre-trained YOLOv8(m) model file (for object tracking) : Ultralytics YOLOv8(m) model file
├── tg.py (telegram.py)         # Backend orchestrator: handles web requests, triggers `ot.py`, integrates GitHub/Drive. Optional Telegram bot support (disabled by default).
├── ot.py (object_tracker.py)   # Core video processor: performs object tracking with YOLOv8(m).
├── gh.py (github.py)           # Manages GitHub commits and Google Drive integration.
├── client_secret.json          # Google Drive API credentials (for authenticated access)
├── config.yml                  # Configuration file for the backend (Paths and endpoints, etc.) [See the actual project config.yml for details]
├── admin_auth.py               # Handles secure admin authentication (stores bcrypt hashes)
├── admin_hash_gen.py           # Script to generate and update admin credentials directly in admin_auth.py
├── documentation.html          # This documentation file
├── requirements.txt            # Lists all Python dependencies
├── web_server_public.py        # Python script to run the Flask web server and Cloudflare Tunnel (Automation of the whole backend)
├── token.json                  # Google Drive API token file (for authenticated access)
├── videos.json                 # JSON file containing metadata for processed videos (links, titles, etc.)
├── tracking_data.json          # JSON file containing detailed tracking data for each processed video (object counts, timestamps, etc.)
├── benchmark.html              # Benchmarking results and performance metrics for the object tracking system
├── changelogs.html             # Detailed changelogs documenting updates, improvements, and fixes across different versions of the project
├── .gitignore                  # Specifies files and directories to ignore in Git
├── README.md                   # Project overview and setup instructions
└──LICENSE                      # Project license file

```