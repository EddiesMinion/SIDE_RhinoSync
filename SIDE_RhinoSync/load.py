"""
SIDE_RhinoSync — Companion EDMC plugin for Sidewinder Syndicate.

Features (v2.3.0):
  - Uses EDMC's bundled `requests` + `certifi` session for reliable HTTPS/TLS handling
    and connection pooling across syncs.
  - Two-way deposit bookmark sync (pushes new/updated spots & pulls squadron spots).
  - Two-way surface coverage map sync (pushes & pulls gzipped map blobs + PNG renders).
  - Commodity alias normalization (e.g., "Low Temp Diamonds" <-> "Low Temperature Diamonds")
    so server-normalized names never duplicate local EDRhinoSpotter bookmarks.
  - Automatic one-time self-healing local deduplication (preserves personal yield history,
    keeps highest rig count & latest depletion timestamp, and links side_sync:<id>).
  - Auto-detects EDRhinoSpotter's db/rhinospotter.db path and coverage/ directory.
"""

import base64
import gzip
import hashlib
import json
import logging
import math
import os
import platform
import re
import sqlite3
import threading
import time
import uuid
import tkinter as tk
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

import requests
import myNotebook as nb
from config import appname, config

__version__ = "2.3.0"
PLUGIN_NAME = "SIDE_RhinoSync"

DEFAULT_SITE_ORIGIN = "https://sidewindersyndicate.com"
DEFAULT_SYNC_URL = f"{DEFAULT_SITE_ORIGIN}/stats/api/rhino/sync"
DEFAULT_SYSTEMS_URL = f"{DEFAULT_SITE_ORIGIN}/stats/api/rhino/tracked-systems"
DEFAULT_MAP_UPLOAD_URL = f"{DEFAULT_SITE_ORIGIN}/stats/api/rhino/upload-map"
DEFAULT_PULL_URL = f"{DEFAULT_SITE_ORIGIN}/stats/api/rhino/pull"

CFG_TOKEN = "side_rhino_token"
CFG_DB_PATH = "side_rhino_db_path"
CFG_SIDE_ONLY = "side_rhino_side_only"
CFG_INCLUDE_CMDR = "side_rhino_include_cmdr"
CFG_AUTO_PULL = "side_rhino_auto_pull"
CFG_CLIENT_ID = "side_rhino_client_id"

POLL_INTERVAL_SEC = 30
PULL_INTERVAL_SEC = 300
DEDUPE_SCHEMA_VER = 2
BOOKMARK_MATCH_RADIUS_M = 100.0
MAP_MATCH_RADIUS_M = 15000.0

SYNC_EVENTS = {"FSDJump", "Docked", "Touchdown", "Liftoff", "Location", "FSSBodySignals"}
PULL_TRIGGER_EVENTS = {"FSDJump", "Docked", "Location"}

logger = logging.getLogger(f"{appname}.{PLUGIN_NAME}")


# ---------------------------------------------------------------------------
# Commodity Normalization (prevents Low Temp Diamonds vs Low Temperature Diamonds dupes)
# ---------------------------------------------------------------------------

_COMMODITY_CANON_ALIASES: Dict[str, str] = {
    "lowtempdiamond": "lowtemperaturediamonds",
    "lowtempdiamonds": "lowtemperaturediamonds",
    "lowtemperaturediamond": "lowtemperaturediamonds",
    "lowtemperaturediamonds": "lowtemperaturediamonds",
    "ltd": "lowtemperaturediamonds",
    "ltds": "lowtemperaturediamonds",
    "voidopal": "voidopals",
    "voidopals": "voidopals",
    "opal": "voidopals",
    "helium3": "helium3",
}

_RHINO_NATIVE_COMMODITY: Dict[str, str] = {
    "lowtemperaturediamonds": "Low Temp Diamonds",
    "voidopals": "Void Opals",
    "helium3": "Helium-3",
}


def _canon_commodity(name: Any) -> str:
    cleaned = re.sub(r"[^a-z0-9]", "", str(name or "").strip().lower())
    return _COMMODITY_CANON_ALIASES.get(cleaned, cleaned)


def _to_rhino_commodity(name: Any) -> str:
    raw = str(name or "").strip()
    if not raw:
        return ""
    canon = _canon_commodity(raw)
    return _RHINO_NATIVE_COMMODITY.get(canon, raw)


# ---------------------------------------------------------------------------
# Path, Geometry & Parsing Helpers
# ---------------------------------------------------------------------------

def _default_rhino_db_path() -> Path:
    if platform.system() == "Windows":
        local_app = os.environ.get("LOCALAPPDATA") or str(Path.home() / "AppData" / "Local")
        base = Path(local_app) / "RhinoSpotter"
    else:
        xdg = os.environ.get("XDG_DATA_HOME") or str(Path.home() / ".local" / "share")
        base = Path(xdg) / "RhinoSpotter"

    modern = base / "db" / "rhinospotter.db"
    if modern.is_file():
        return modern
    legacy = base / "rhinospotter.db"
    if legacy.is_file():
        return legacy
    return modern


def _find_coverage_dir(db_path: Path, create: bool = False) -> Optional[Path]:
    candidates = [db_path.parent.parent / "coverage", db_path.parent / "coverage"]
    for cand in candidates:
        if cand.is_dir():
            return cand
    if create:
        target = db_path.parent.parent / "coverage" if db_path.parent.name.lower() == "db" else db_path.parent / "coverage"
        try:
            target.mkdir(parents=True, exist_ok=True)
            return target
        except OSError:
            return None
    return None


def _surface_distance_m(lat1, lon1, lat2, lon2, radius_m) -> float:
    try:
        if None in (lat1, lon1, lat2, lon2) or not radius_m or float(radius_m) <= 0:
            return float("inf")
        phi1, phi2 = math.radians(float(lat1)), math.radians(float(lat2))
        dphi = math.radians(float(lat2) - float(lat1))
        dlam = math.radians(float(lon2) - float(lon1))
        a = math.sin(dphi / 2.0) ** 2 + math.cos(phi1) * math.cos(phi2) * math.sin(dlam / 2.0) ** 2
        return 2.0 * float(radius_m) * math.atan2(math.sqrt(a), math.sqrt(max(0.0, 1.0 - a)))
    except (ValueError, TypeError):
        return float("inf")


def _safe_int(val: Any, default: Optional[int] = None) -> Optional[int]:
    if val is None or val == "":
        return default
    try:
        return int(float(val))
    except (ValueError, TypeError):
        return default


def _safe_float(val: Any, default: Optional[float] = None) -> Optional[float]:
    if val is None or val == "":
        return default
    try:
        return float(val)
    except (ValueError, TypeError):
        return default


def _parse_iso_ts(val: Any) -> Optional[datetime]:
    s = str(val or "").strip()
    if not s:
        return None
    try:
        if s.endswith("Z"):
            s = s[:-1] + "+00:00"
        dt = datetime.fromisoformat(s)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt
    except Exception:
        return None


def _pick_latest_ts(ts1: Optional[str], ts2: Optional[str]) -> Optional[str]:
    s1 = str(ts1 or "").strip() or None
    s2 = str(ts2 or "").strip() or None
    if not s1:
        return s2
    if not s2:
        return s1
    d1, d2 = _parse_iso_ts(s1), _parse_iso_ts(s2)
    if d1 and d2:
        return s1 if d1 >= d2 else s2
    return max(s1, s2)


def _hash_obj(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()[:16]


def _hash_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()[:16]


def _build_bm_upload_entry(row: dict, include_cmdr: bool) -> Optional[dict]:
    try:
        d = json.loads(row["data"]) if isinstance(row.get("data"), str) else dict(row.get("data") or {})
    except Exception:
        return None
    if not isinstance(d, dict):
        return None

    sys_name = str(row.get("system") or d.get("system") or "").strip()
    planet_name = str(row.get("planet_name") or d.get("planet_name") or "").strip()
    raw_comm = str(row.get("commodity") or d.get("commodity") or "").strip()
    if not sys_name or not planet_name or not raw_comm:
        return None

    entry = dict(d)
    entry["system"] = sys_name
    entry["planet_name"] = planet_name
    entry["commodity"] = _to_rhino_commodity(raw_comm)

    if row.get("system_address") is not None and entry.get("system_address") is None:
        entry["system_address"] = row["system_address"]
    if row.get("body_id") is not None and entry.get("body_id") is None:
        entry["body_id"] = row["body_id"]
    if row.get("location_index") is not None:
        entry["location_index"] = row["location_index"]
    if row.get("rigs") is not None:
        entry["rigs"] = row["rigs"]
    if row.get("depleted_at"):
        entry["depleted_at"] = row["depleted_at"]
    if not include_cmdr:
        entry.pop("commander", None)

    return entry


def _decode_map_blob(blob: bytes) -> Optional[dict]:
    if not blob:
        return None
    try:
        obj = json.loads(gzip.decompress(blob).decode("utf-8"))
        if not isinstance(obj, dict):
            return None
    except Exception:
        return None

    center = obj.get("center") or obj.get("origin")
    origin = obj.get("origin") or obj.get("center")
    lat = lon = None
    if isinstance(center, list) and len(center) == 2:
        lat, lon = _safe_float(center[0]), _safe_float(center[1])
    elif isinstance(origin, list) and len(origin) == 2:
        lat, lon = _safe_float(origin[0]), _safe_float(origin[1])

    stamps = obj.get("stamps")
    stamps_count = len(stamps) if isinstance(stamps, list) else 0

    return {
        "obj": obj,
        "origin_lat": lat,
        "origin_lon": lon,
        "radius": _safe_float(obj.get("radius")),
        "location": _safe_int(obj.get("location")),
        "stamps_count": stamps_count,
        "system_address": _safe_int(obj.get("system_address")),
        "body_id": _safe_int(obj.get("body_id")),
        "saved": _safe_float(obj.get("saved")),
        "body": str(obj.get("body") or "").strip(),
    }


def _next_free_map_name(existing_names: Set[str]) -> str:
    lower_set = {n.lower() for n in existing_names}
    idx = 1
    while f"map {idx}" in lower_set:
        idx += 1
    return f"map {idx}"


def _same_bookmark_spot(lat1, lon1, lat2, lon2, rad1, rad2) -> bool:
    if None in (lat1, lon1, lat2, lon2):
        return False
    rad = rad1 or rad2
    if rad and float(rad) > 0:
        return _surface_distance_m(lat1, lon1, lat2, lon2, rad) <= BOOKMARK_MATCH_RADIUS_M
    return abs(float(lat1) - float(lat2)) < 0.0005 and abs(float(lon1) - float(lon2)) < 0.0005


# ---------------------------------------------------------------------------
# Background Sync Worker
# ---------------------------------------------------------------------------

class RhinoSyncWorker:
    def __init__(self, plugin_dir: str):
        self.plugin_dir = Path(plugin_dir)
        self.state_file = self.plugin_dir / "sync_state.json"
        self.stop_event = threading.Event()
        self.wake_event = threading.Event()
        self.force_full = False
        self.force_pull = True
        self.last_mtime_sig = None
        self.last_pull_ts = 0.0
        self.tracked_systems: Optional[Set[str]] = None
        self.synced_hashes: dict = self._load_state()
        self.status_label: Optional[tk.Label] = None
        self.frame: Optional[tk.Frame] = None
        self.thread: Optional[threading.Thread] = None
        self.session = requests.Session()

        if not config.get_str(CFG_CLIENT_ID):
            config.set(CFG_CLIENT_ID, uuid.uuid4().hex)

    def _default_state(self) -> dict:
        return {
            "bodies": {},
            "bookmarks": {},
            "ratings": {},
            "maps": {},
            "pulled_blobs": {},
            "pulled_pngs": {},
            "dedupe_version": 0,
        }

    def _load_state(self) -> dict:
        state = self._default_state()
        if self.state_file.is_file():
            try:
                loaded = json.loads(self.state_file.read_text(encoding="utf-8"))
                if isinstance(loaded, dict):
                    for k, v in state.items():
                        if k in loaded and isinstance(loaded[k], type(v)):
                            state[k] = loaded[k]
            except Exception:
                pass
        return state

    def _save_state(self):
        try:
            self.state_file.write_text(json.dumps(self.synced_hashes), encoding="utf-8")
        except Exception as e:
            logger.warning(f"[{PLUGIN_NAME}] Could not save sync_state.json: {e}")

    def set_status(self, text: str, color: Optional[str] = None):
        if self.frame and self.status_label:
            def _update():
                if self.status_label:
                    self.status_label.config(text=text)
                    if color:
                        self.status_label.config(fg=color)
            try:
                self.frame.after(0, _update)
            except Exception:
                pass

    def get_db_path(self) -> Path:
        custom = (config.get_str(CFG_DB_PATH) or "").strip()
        return Path(custom) if custom else _default_rhino_db_path()

    def _db_mtime_sig(self, db_path: Path):
        sig = []
        for p in (db_path, Path(str(db_path) + "-wal")):
            try:
                st = p.stat()
                sig.append((st.st_mtime_ns, st.st_size))
            except OSError:
                sig.append(None)
        cov_dir = _find_coverage_dir(db_path)
        if cov_dir:
            try:
                pngs = list(cov_dir.rglob("*.png"))
                latest_png = max((p.stat().st_mtime_ns for p in pngs), default=0)
                sig.append((len(pngs), latest_png))
            except OSError:
                sig.append(None)
        return tuple(sig)

    def start(self):
        self.thread = threading.Thread(target=self._loop, name="SIDE_RhinoSync", daemon=True)
        self.thread.start()

    def stop(self):
        self.stop_event.set()
        self.wake_event.set()
        try:
            self.session.close()
        except Exception:
            pass

    def trigger_sync(self, full: bool = False, pull: bool = True):
        if full:
            self.force_full = True
        if pull:
            self.force_pull = True
        self.wake_event.set()

    def _http_headers(self, token: str, json_body: bool = False) -> dict:
        hdrs = {
            "X-Rhino-Token": token,
            "User-Agent": f"{PLUGIN_NAME}/{__version__}",
        }
        if json_body:
            hdrs["Content-Type"] = "application/json"
        return hdrs

    def _fetch_tracked_systems(self, token: str):
        try:
            resp = self.session.get(
                DEFAULT_SYSTEMS_URL,
                headers=self._http_headers(token),
                timeout=10,
            )
            if resp.status_code == 200:
                data = resp.json()
                self.tracked_systems = {str(s).lower() for s in data.get("systems", [])}
            else:
                logger.warning(f"[{PLUGIN_NAME}] Tracked systems returned HTTP {resp.status_code}")
        except Exception as e:
            logger.warning(f"[{PLUGIN_NAME}] Could not fetch SIDE system list: {e}")

    def _read_rhinospotter_ro(self, db_path: Path) -> Tuple[list, list, list, list]:
        uri = f"{db_path.resolve().as_uri()}?mode=ro"
        conn = sqlite3.connect(uri, uri=True, timeout=3.0)
        conn.row_factory = sqlite3.Row
        try:
            bodies = [dict(r) for r in conn.execute(
                "SELECT system, name, system_address, body_id, data FROM bodies"
            )]
            bookmarks = [dict(r) for r in conn.execute(
                "SELECT id, system, planet_name, system_address, body_id, commodity, "
                "location_index, rigs, depleted_at, data, source FROM bookmarks"
            )]
            ratings = [dict(r) for r in conn.execute(
                "SELECT key, value FROM meta WHERE key LIKE 'spot:%'"
            )]
            maps = [dict(r) for r in conn.execute(
                "SELECT body, name, system_address, body_id, saved, data FROM maps"
            )]
            return bodies, bookmarks, ratings, maps
        finally:
            conn.close()

    # ------------------------------------------------------------------
    # Self-Healing Local Deduplication (v2.2.0)
    # ------------------------------------------------------------------

    def _dedupe_local_bookmarks(self, db_path: Path, include_cmdr: bool) -> Tuple[int, int]:
        """
        Merges any local duplicate bookmarks on the same body + canonical commodity
        within 100 m (e.g., 'Low Temp Diamonds' vs 'Low Temperature Diamonds').
        Preserves personal yield history, highest rig count, latest depletion date,
        and side_sync:<id> linkage. Also normalizes commodity names to EDRhinoSpotter's
        native names.
        """
        conn = sqlite3.connect(str(db_path), timeout=5.0)
        conn.row_factory = sqlite3.Row
        merged = 0
        renamed = 0
        bm_hashes = self.synced_hashes.setdefault("bookmarks", {})
        try:
            rows = [dict(r) for r in conn.execute(
                "SELECT id, system, planet_name, system_address, body_id, commodity, "
                "location_index, rigs, depleted_at, data, source FROM bookmarks ORDER BY id ASC"
            )]
            parsed: List[Tuple[dict, dict]] = []
            for r in rows:
                try:
                    d = json.loads(r["data"]) if r.get("data") else {}
                    if not isinstance(d, dict):
                        d = {}
                except Exception:
                    d = {}
                parsed.append((r, d))

            deleted_ids: Set[int] = set()

            for i in range(len(parsed)):
                r1, d1 = parsed[i]
                if r1["id"] in deleted_ids:
                    continue
                b1 = str(r1.get("planet_name") or "").strip().lower()
                c1 = _canon_commodity(r1.get("commodity") or d1.get("commodity"))
                if not b1 or not c1:
                    continue

                for j in range(i + 1, len(parsed)):
                    r2, d2 = parsed[j]
                    if r2["id"] in deleted_ids:
                        continue
                    b2 = str(r2.get("planet_name") or "").strip().lower()
                    if b1 != b2:
                        continue
                    c2 = _canon_commodity(r2.get("commodity") or d2.get("commodity"))
                    if c1 != c2:
                        continue

                    if not _same_bookmark_spot(
                        d1.get("latitude"), d1.get("longitude"),
                        d2.get("latitude"), d2.get("longitude"),
                        d1.get("planet_radius"), d2.get("planet_radius"),
                    ):
                        continue

                    # Prefer keeping the row with personal yield data, then local (source IS NULL), then lower id
                    s1 = (1 if d1.get("yield") else 0, 1 if not r1.get("source") else 0, -int(r1["id"]))
                    s2 = (1 if d2.get("yield") else 0, 1 if not r2.get("source") else 0, -int(r2["id"]))
                    if s2 > s1:
                        keep_r, keep_d, drop_r, drop_d = r2, d2, r1, d1
                    else:
                        keep_r, keep_d, drop_r, drop_d = r1, d1, r2, d2

                    merged_rigs = max(_safe_int(keep_r.get("rigs"), 1) or 1, _safe_int(drop_r.get("rigs"), 1) or 1)
                    merged_loc = keep_r["location_index"] if keep_r.get("location_index") is not None else drop_r.get("location_index")
                    merged_dep = _pick_latest_ts(keep_r.get("depleted_at"), drop_r.get("depleted_at"))
                    merged_src = keep_r.get("source") or drop_r.get("source")
                    native_comm = _to_rhino_commodity(keep_r.get("commodity") or drop_r.get("commodity"))

                    keep_d["commodity"] = native_comm
                    keep_d["rigs"] = merged_rigs
                    if merged_loc is not None:
                        keep_d["location_index"] = merged_loc
                    if merged_dep:
                        keep_d["depleted_at"] = merged_dep
                    if not keep_d.get("yield") and drop_d.get("yield"):
                        keep_d["yield"] = drop_d["yield"]
                    for field in ("density", "amount", "commander", "marked_at"):
                        if not keep_d.get(field) and drop_d.get(field):
                            keep_d[field] = drop_d[field]

                    keep_json = json.dumps(keep_d, sort_keys=True)

                    # Delete duplicate first so UNIQUE(source) cannot collide when updating the kept row
                    conn.execute("DELETE FROM bookmarks WHERE id = ?", (drop_r["id"],))
                    conn.execute(
                        "UPDATE bookmarks SET commodity = ?, location_index = ?, rigs = ?, "
                        "depleted_at = ?, data = ?, source = ? WHERE id = ?",
                        (native_comm, merged_loc, merged_rigs, merged_dep, keep_json, merged_src, keep_r["id"]),
                    )

                    keep_r.update({
                        "commodity": native_comm,
                        "location_index": merged_loc,
                        "rigs": merged_rigs,
                        "depleted_at": merged_dep,
                        "data": keep_json,
                        "source": merged_src,
                    })
                    deleted_ids.add(int(drop_r["id"]))
                    bm_hashes.pop(str(drop_r["id"]), None)
                    merged += 1

                    # Keep local references synced for outer loop if r1 was dropped
                    if keep_r is r2:
                        break

            # Normalize any remaining non-native commodity strings (e.g., Low Temperature Diamonds -> Low Temp Diamonds)
            for r, d in parsed:
                if int(r["id"]) in deleted_ids:
                    continue
                cur_comm = str(r.get("commodity") or "").strip()
                native_comm = _to_rhino_commodity(cur_comm or d.get("commodity"))
                if native_comm and (cur_comm != native_comm or d.get("commodity") != native_comm):
                    d["commodity"] = native_comm
                    new_json = json.dumps(d, sort_keys=True)
                    conn.execute(
                        "UPDATE bookmarks SET commodity = ?, data = ? WHERE id = ?",
                        (native_comm, new_json, r["id"]),
                    )
                    r["commodity"] = native_comm
                    r["data"] = new_json
                    renamed += 1
                    # If this was a server-pulled row, refresh its cached hash so it won't echo back up
                    if r.get("source"):
                        entry = _build_bm_upload_entry(r, include_cmdr)
                        if entry:
                            bm_hashes[str(r["id"])] = _hash_obj(entry)

            if merged or renamed:
                conn.commit()
                logger.info(f"[{PLUGIN_NAME}] Local bookmark dedupe complete: merged={merged}, renamed={renamed}")
        finally:
            conn.close()

        self.synced_hashes["dedupe_version"] = DEDUPE_SCHEMA_VER
        self._save_state()
        return merged, renamed

    # ------------------------------------------------------------------
    # Map Upload (Blob + Optional PNG)
    # ------------------------------------------------------------------

    def _find_map_png(self, cov_dir: Optional[Path], body_name: str, map_name: str) -> Optional[Path]:
        if not cov_dir:
            return None
        direct = cov_dir / body_name / f"{map_name}.png"
        if direct.is_file():
            return direct
        # Case-insensitive fallback
        body_lower = body_name.lower()
        target_png = f"{map_name}.png".lower()
        try:
            for sub in cov_dir.iterdir():
                if sub.is_dir() and sub.name.lower() == body_lower:
                    for f in sub.iterdir():
                        if f.is_file() and f.name.lower() == target_png:
                            return f
        except OSError:
            pass
        return None

    def _sync_maps(
        self,
        db_path: Path,
        token: str,
        raw_bodies: list,
        raw_bms: list,
        raw_maps: list,
        side_only: bool,
        include_cmdr: bool,
    ) -> int:
        if not raw_maps:
            return 0

        cov_dir = _find_coverage_dir(db_path)
        body_to_sys = {
            str(b.get("name") or "").strip().lower(): str(b.get("system") or "").strip()
            for b in raw_bodies
            if b.get("name") and b.get("system")
        }
        parsed_bms = []
        cmdr_name = ""

        for bm in raw_bms:
            try:
                d = json.loads(bm["data"]) if isinstance(bm.get("data"), str) else dict(bm.get("data") or {})
            except Exception:
                continue
            bname = str(bm.get("planet_name") or d.get("planet_name") or "").strip()
            sname = str(bm.get("system") or d.get("system") or "").strip()
            if bname and sname:
                body_to_sys.setdefault(bname.lower(), sname)
            if include_cmdr and not cmdr_name and not bm.get("source") and d.get("commander"):
                cmdr_name = str(d["commander"]).strip()
            parsed_bms.append({
                "body": bname.lower(),
                "loc": bm.get("location_index"),
                "lat": d.get("latitude"),
                "lon": d.get("longitude"),
                "radius": d.get("planet_radius"),
            })

        uploaded = 0
        map_hashes = self.synced_hashes.setdefault("maps", {})
        pulled_blobs = self.synced_hashes.setdefault("pulled_blobs", {})

        for m in raw_maps:
            body_name = str(m.get("body") or "").strip()
            map_name = str(m.get("name") or "").strip()
            blob_bytes = m.get("data")
            if not body_name or not map_name or not isinstance(blob_bytes, (bytes, bytearray)):
                continue
            blob_bytes = bytes(blob_bytes)

            sys_name = body_to_sys.get(body_name.lower(), "")
            if not sys_name:
                continue
            if side_only and self.tracked_systems and sys_name.lower() not in self.tracked_systems:
                continue

            blob_hash = _hash_bytes(blob_bytes)
            png_path = self._find_map_png(cov_dir, body_name, map_name)
            png_bytes = b""
            png_hash = ""
            if png_path:
                try:
                    png_bytes = png_path.read_bytes()
                    png_hash = _hash_bytes(png_bytes)
                except OSError:
                    png_bytes = b""
                    png_hash = ""

            mkey = f"{body_name}|{map_name}"
            combined_hash = f"{blob_hash}:{png_hash}"

            # Skip echo if this exact blob was pulled from the server and no local PNG was added
            if pulled_blobs.get(mkey) == blob_hash and (not png_hash or self.synced_hashes.setdefault("pulled_pngs", {}).get(mkey) == png_hash):
                map_hashes[mkey] = combined_hash
                continue

            if map_hashes.get(mkey) == combined_hash:
                continue

            decoded = _decode_map_blob(blob_bytes) or {}
            origin_lat = decoded.get("origin_lat")
            origin_lon = decoded.get("origin_lon")
            radius = decoded.get("radius")
            loc_idx = decoded.get("location")
            stamps_count = int(decoded.get("stamps_count") or 0)

            if loc_idx is None and origin_lat is not None and origin_lon is not None:
                best = None
                for bm in parsed_bms:
                    if bm["body"] == body_name.lower() and bm["loc"] is not None:
                        dist = _surface_distance_m(origin_lat, origin_lon, bm["lat"], bm["lon"], radius or bm["radius"])
                        if dist <= MAP_MATCH_RADIUS_M and (best is None or dist < best[0]):
                            best = (dist, int(bm["loc"]))
                if best:
                    loc_idx = best[1]

            payload = {
                "system_name": sys_name,
                "body_name": body_name,
                "map_name": map_name,
                "location_index": loc_idx,
                "system_address": m.get("system_address") or decoded.get("system_address"),
                "body_id": m.get("body_id") if m.get("body_id") is not None else decoded.get("body_id"),
                "saved_ts": m.get("saved") if m.get("saved") is not None else decoded.get("saved"),
                "stamps_count": stamps_count,
                "origin_lat": origin_lat,
                "origin_lon": origin_lon,
                "planet_radius": radius,
                "reporter": cmdr_name if include_cmdr else "",
                "map_blob_b64": base64.b64encode(blob_bytes).decode("ascii"),
                "png_b64": base64.b64encode(png_bytes).decode("ascii") if png_bytes else "",
            }

            try:
                resp = self.session.post(
                    DEFAULT_MAP_UPLOAD_URL,
                    json=payload,
                    headers=self._http_headers(token, json_body=True),
                    timeout=25,
                )
                if resp.status_code == 200:
                    map_hashes[mkey] = combined_hash
                    uploaded += 1
                else:
                    logger.warning(f"[{PLUGIN_NAME}] Map upload HTTP {resp.status_code} for {mkey}")
            except Exception as e:
                logger.warning(f"[{PLUGIN_NAME}] Map upload failed for {mkey}: {e}")

        if uploaded:
            self._save_state()
        return uploaded

    # ------------------------------------------------------------------
    # Two-Way Pull: Merge Squadron Bookmarks, Bodies & Maps
    # ------------------------------------------------------------------

    def _merge_pulled_bookmarks(
        self,
        conn: sqlite3.Connection,
        srv_bookmarks: list,
        side_only: bool,
        include_cmdr: bool,
    ) -> Tuple[int, int]:
        if not srv_bookmarks:
            return 0, 0

        existing_rows = [dict(r) for r in conn.execute(
            "SELECT id, system, planet_name, system_address, body_id, commodity, "
            "location_index, rigs, depleted_at, data, source FROM bookmarks"
        )]

        by_source: Dict[str, Tuple[dict, dict]] = {}
        by_body_canon: Dict[Tuple[str, str], List[Tuple[dict, dict]]] = {}

        for r in existing_rows:
            try:
                d = json.loads(r["data"]) if r.get("data") else {}
                if not isinstance(d, dict):
                    d = {}
            except Exception:
                d = {}
            pair = (r, d)
            if r.get("source"):
                by_source[str(r["source"])] = pair
            bkey = (str(r.get("planet_name") or "").strip().lower(), _canon_commodity(r.get("commodity") or d.get("commodity")))
            by_body_canon.setdefault(bkey, []).append(pair)

        bm_hashes = self.synced_hashes.setdefault("bookmarks", {})
        inserted = 0
        updated = 0

        for sb in srv_bookmarks:
            if not isinstance(sb, dict):
                continue

            raw_obj = sb.get("raw_data") if sb.get("raw_data") is not None else sb.get("data")
            if isinstance(raw_obj, str):
                try:
                    raw_d = json.loads(raw_obj)
                except Exception:
                    raw_d = {}
            elif isinstance(raw_obj, dict):
                raw_d = dict(raw_obj)
            else:
                raw_d = {}

            sys_name = str(sb.get("system") or sb.get("system_name") or raw_d.get("system") or "").strip()
            body_name = str(sb.get("planet_name") or sb.get("body_name") or raw_d.get("planet_name") or "").strip()
            raw_comm = str(sb.get("commodity") or raw_d.get("commodity") or "").strip()
            if not sys_name or not body_name or not raw_comm:
                continue

            if side_only and self.tracked_systems and sys_name.lower() not in self.tracked_systems:
                continue

            sb_id = sb.get("id")
            src_tag = f"side_sync:{sb_id}" if sb_id is not None else None
            native_comm = _to_rhino_commodity(raw_comm)
            canon_comm = _canon_commodity(raw_comm)

            srv_lat = _safe_float(sb.get("latitude") if sb.get("latitude") is not None else raw_d.get("latitude"))
            srv_lon = _safe_float(sb.get("longitude") if sb.get("longitude") is not None else raw_d.get("longitude"))
            srv_rad = _safe_float(sb.get("planet_radius") if sb.get("planet_radius") is not None else raw_d.get("planet_radius"))
            srv_rigs = max(1, _safe_int(sb.get("rigs") if sb.get("rigs") is not None else raw_d.get("rigs"), 1) or 1)
            srv_loc = _safe_int(sb.get("location_index") if sb.get("location_index") is not None else raw_d.get("location_index"))
            srv_dep = str(sb.get("depleted_at") or raw_d.get("depleted_at") or "").strip() or None
            srv_density = str(sb.get("density") or raw_d.get("density") or "").strip()
            srv_amount = str(sb.get("amount") or raw_d.get("amount") or "").strip()
            srv_sys_addr = _safe_int(sb.get("system_address") if sb.get("system_address") is not None else raw_d.get("system_address"))
            srv_body_id = _safe_int(sb.get("body_id") if sb.get("body_id") is not None else raw_d.get("body_id"))
            srv_cmdr = str(sb.get("reported_by") or sb.get("commander") or raw_d.get("commander") or "").strip()
            srv_marked = str(sb.get("marked_at") or raw_d.get("marked_at") or "").strip()

            # 1. Try exact source match first, then canonical-commodity + 100 m spatial match
            match_pair = by_source.get(src_tag) if src_tag else None
            if match_pair is None:
                bkey = (body_name.lower(), canon_comm)
                for cand_r, cand_d in by_body_canon.get(bkey, []):
                    if _same_bookmark_spot(
                        srv_lat, srv_lon,
                        cand_d.get("latitude"), cand_d.get("longitude"),
                        srv_rad, cand_d.get("planet_radius"),
                    ):
                        match_pair = (cand_r, cand_d)
                        break

            if match_pair is not None:
                loc_r, loc_d = match_pair
                cur_rigs = _safe_int(loc_r.get("rigs"), 1) or 1
                new_rigs = max(cur_rigs, srv_rigs)
                new_loc = loc_r["location_index"] if loc_r.get("location_index") is not None else srv_loc
                new_dep = _pick_latest_ts(loc_r.get("depleted_at"), srv_dep)
                new_src = loc_r.get("source")
                if not new_src and src_tag and src_tag not in by_source:
                    new_src = src_tag

                changed = False
                if str(loc_r.get("commodity") or "") != native_comm or str(loc_d.get("commodity") or "") != native_comm:
                    loc_d["commodity"] = native_comm
                    changed = True
                if new_rigs != cur_rigs:
                    loc_d["rigs"] = new_rigs
                    changed = True
                if new_loc != loc_r.get("location_index"):
                    loc_d["location_index"] = new_loc
                    changed = True
                if new_dep != loc_r.get("depleted_at"):
                    if new_dep:
                        loc_d["depleted_at"] = new_dep
                    changed = True
                if new_src != loc_r.get("source"):
                    changed = True
                if not loc_d.get("density") and srv_density:
                    loc_d["density"] = srv_density
                    changed = True
                if not loc_d.get("amount") and srv_amount:
                    loc_d["amount"] = srv_amount
                    changed = True

                if changed:
                    new_json = json.dumps(loc_d, sort_keys=True)
                    conn.execute(
                        "UPDATE bookmarks SET commodity = ?, location_index = ?, rigs = ?, "
                        "depleted_at = ?, data = ?, source = ? WHERE id = ?",
                        (native_comm, new_loc, new_rigs, new_dep, new_json, new_src, loc_r["id"]),
                    )
                    loc_r.update({
                        "commodity": native_comm,
                        "location_index": new_loc,
                        "rigs": new_rigs,
                        "depleted_at": new_dep,
                        "data": new_json,
                        "source": new_src,
                    })
                    if new_src:
                        by_source[new_src] = match_pair
                    updated += 1

                    # Update upload hash only when no personal yield exists (so personal yield changes still sync up)
                    if not loc_d.get("yield"):
                        entry = _build_bm_upload_entry(loc_r, include_cmdr)
                        if entry:
                            bm_hashes[str(loc_r["id"])] = _hash_obj(entry)
                continue

            # 2. Insert new squadron bookmark (strip other pilots' personal yield history)
            clean_d = dict(raw_d)
            clean_d.pop("yield", None)
            clean_d["system"] = sys_name
            clean_d["planet_name"] = body_name
            clean_d["commodity"] = native_comm
            clean_d["rigs"] = srv_rigs
            if srv_sys_addr is not None:
                clean_d["system_address"] = srv_sys_addr
            if srv_body_id is not None:
                clean_d["body_id"] = srv_body_id
            if srv_loc is not None:
                clean_d["location_index"] = srv_loc
            if srv_lat is not None:
                clean_d["latitude"] = srv_lat
            if srv_lon is not None:
                clean_d["longitude"] = srv_lon
            if srv_rad is not None:
                clean_d["planet_radius"] = srv_rad
            if srv_density:
                clean_d["density"] = srv_density
            if srv_amount:
                clean_d["amount"] = srv_amount
            if srv_dep:
                clean_d["depleted_at"] = srv_dep
            if srv_cmdr and not clean_d.get("commander"):
                clean_d["commander"] = srv_cmdr
            if srv_marked and not clean_d.get("marked_at"):
                clean_d["marked_at"] = srv_marked
            clean_d.setdefault("heading", 0)
            clean_d.setdefault("altitude", 0)

            clean_json = json.dumps(clean_d, sort_keys=True)
            cur = conn.execute(
                "INSERT INTO bookmarks "
                "(system, planet_name, system_address, body_id, commodity, location_index, rigs, depleted_at, data, source) "
                "VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                (
                    sys_name, body_name, srv_sys_addr, srv_body_id,
                    native_comm, srv_loc, srv_rigs, srv_dep, clean_json, src_tag,
                ),
            )
            new_id = cur.lastrowid
            new_row = {
                "id": new_id,
                "system": sys_name,
                "planet_name": body_name,
                "system_address": srv_sys_addr,
                "body_id": srv_body_id,
                "commodity": native_comm,
                "location_index": srv_loc,
                "rigs": srv_rigs,
                "depleted_at": srv_dep,
                "data": clean_json,
                "source": src_tag,
            }
            new_pair = (new_row, clean_d)
            if src_tag:
                by_source[src_tag] = new_pair
            by_body_canon.setdefault((body_name.lower(), canon_comm), []).append(new_pair)

            entry = _build_bm_upload_entry(new_row, include_cmdr)
            if entry:
                bm_hashes[str(new_id)] = _hash_obj(entry)
            inserted += 1

        return inserted, updated

    def _merge_pulled_bodies(self, conn: sqlite3.Connection, srv_bodies: list, side_only: bool) -> int:
        if not srv_bodies:
            return 0
        existing = {
            (str(r["system"]).lower(), str(r["name"]).lower())
            for r in conn.execute("SELECT system, name FROM bodies")
        }
        body_hashes = self.synced_hashes.setdefault("bodies", {})
        inserted = 0

        for b in srv_bodies:
            if not isinstance(b, dict):
                continue
            sys_name = str(b.get("system") or b.get("system_name") or "").strip()
            body_name = str(b.get("name") or b.get("body_name") or "").strip()
            if not sys_name or not body_name:
                continue
            if side_only and self.tracked_systems and sys_name.lower() not in self.tracked_systems:
                continue
            if (sys_name.lower(), body_name.lower()) in existing:
                continue

            sys_addr = _safe_int(b.get("system_address"))
            body_id = _safe_int(b.get("body_id"))
            body_obj = {
                "name": body_name,
                "ground": str(b.get("ground") or ""),
                "distance": _safe_float(b.get("distance") if b.get("distance") is not None else b.get("distance_ls")),
                "gravity": _safe_float(b.get("gravity") if b.get("gravity") is not None else b.get("gravity_ms2")),
                "volcanism": str(b.get("volcanism") or ""),
                "planet_class": str(b.get("planet_class") or ""),
                "system_address": sys_addr,
                "body_id": body_id,
                "locations": _safe_int(b.get("locations")),
            }
            conn.execute(
                "INSERT OR IGNORE INTO bodies (system, name, system_address, body_id, data) VALUES (?, ?, ?, ?, ?)",
                (sys_name, body_name, sys_addr, body_id, json.dumps(body_obj)),
            )
            existing.add((sys_name.lower(), body_name.lower()))
            entry = {
                "system": sys_name,
                "name": body_name,
                "system_address": sys_addr,
                "body_id": body_id,
                "ground": body_obj["ground"],
                "planet_class": body_obj["planet_class"],
                "volcanism": body_obj["volcanism"],
                "distance": body_obj["distance"],
                "gravity": body_obj["gravity"],
                "locations": body_obj["locations"],
            }
            body_hashes[f"{sys_name}|{body_name}"] = _hash_obj(entry)
            inserted += 1

        return inserted

    def _merge_pulled_maps(
        self,
        conn: sqlite3.Connection,
        db_path: Path,
        token: str,
        srv_maps: list,
        side_only: bool,
    ) -> Tuple[int, int, List[Tuple[str, Path, str]]]:
        """
        Merges squadron map blobs into the local `maps` table without overwriting richer local maps.
        Returns (inserted, updated, png_download_jobs).
        """
        if not srv_maps:
            return 0, 0, []

        cov_dir = _find_coverage_dir(db_path, create=True)
        local_rows = [dict(r) for r in conn.execute(
            "SELECT body, name, system_address, body_id, saved, data FROM maps"
        )]

        by_body: Dict[str, List[dict]] = {}
        names_by_body: Dict[str, Set[str]] = {}
        for r in local_rows:
            bkey = str(r.get("body") or "").strip().lower()
            if not bkey:
                continue
            dec = _decode_map_blob(bytes(r["data"])) if isinstance(r.get("data"), (bytes, bytearray)) else None
            r["_dec"] = dec or {}
            by_body.setdefault(bkey, []).append(r)
            names_by_body.setdefault(bkey, set()).add(str(r.get("name") or ""))

        pulled_blobs = self.synced_hashes.setdefault("pulled_blobs", {})
        pulled_pngs = self.synced_hashes.setdefault("pulled_pngs", {})
        map_hashes = self.synced_hashes.setdefault("maps", {})

        inserted = 0
        updated = 0
        png_jobs: List[Tuple[str, Path, str]] = []

        for sm in srv_maps:
            if not isinstance(sm, dict):
                continue
            sys_name = str(sm.get("system") or sm.get("system_name") or "").strip()
            body_name = str(sm.get("body") or sm.get("body_name") or "").strip()
            blob_b64 = str(sm.get("map_blob_b64") or "").strip()
            if not body_name or not blob_b64:
                continue
            if side_only and self.tracked_systems and sys_name and sys_name.lower() not in self.tracked_systems:
                continue

            try:
                blob_bytes = base64.b64decode(blob_b64, validate=True)
            except Exception:
                continue

            dec = _decode_map_blob(blob_bytes)
            if not dec:
                continue

            srv_lat = _safe_float(sm.get("origin_lat"))
            if srv_lat is None:
                srv_lat = dec.get("origin_lat")
            srv_lon = _safe_float(sm.get("origin_lon"))
            if srv_lon is None:
                srv_lon = dec.get("origin_lon")
            srv_rad = _safe_float(sm.get("planet_radius")) or dec.get("radius")
            srv_stamps = max(_safe_int(sm.get("stamps_count"), 0) or 0, int(dec.get("stamps_count") or 0))
            srv_sys_addr = _safe_int(sm.get("system_address")) or dec.get("system_address")
            srv_body_id = _safe_int(sm.get("body_id"))
            if srv_body_id is None:
                srv_body_id = dec.get("body_id")
            srv_saved = _safe_float(sm.get("saved_ts"))
            if srv_saved is None:
                srv_saved = dec.get("saved") or time.time()
            srv_loc = _safe_int(sm.get("location_index"))
            if srv_loc is None:
                srv_loc = dec.get("location")
            image_url = str(sm.get("image_url") or "").strip()

            bkey = body_name.lower()
            candidates = by_body.get(bkey, [])

            matched_row = None
            best_dist = float("inf")
            for cand in candidates:
                cdec = cand.get("_dec") or {}
                clat, clon = cdec.get("origin_lat"), cdec.get("origin_lon")
                crad = srv_rad or cdec.get("radius")
                if None not in (srv_lat, srv_lon, clat, clon) and crad:
                    dist = _surface_distance_m(srv_lat, srv_lon, clat, clon, crad)
                    if dist <= MAP_MATCH_RADIUS_M and dist < best_dist:
                        best_dist = dist
                        matched_row = cand
                elif srv_loc is not None and cdec.get("location") == srv_loc:
                    matched_row = cand
                    break

            blob_hash = _hash_bytes(blob_bytes)

            if matched_row is not None:
                local_name = str(matched_row["name"])
                local_stamps = int((matched_row.get("_dec") or {}).get("stamps_count") or 0)
                mkey = f"{body_name}|{local_name}"

                if srv_stamps > local_stamps:
                    conn.execute(
                        "UPDATE maps SET system_address = COALESCE(?, system_address), "
                        "body_id = COALESCE(?, body_id), saved = ?, data = ? "
                        "WHERE body = ? AND name = ?",
                        (srv_sys_addr, srv_body_id, srv_saved, sqlite3.Binary(blob_bytes), matched_row["body"], local_name),
                    )
                    matched_row["data"] = blob_bytes
                    matched_row["saved"] = srv_saved
                    matched_row["_dec"] = dec
                    pulled_blobs[mkey] = blob_hash
                    map_hashes[mkey] = f"{blob_hash}:{pulled_pngs.get(mkey, '')}"
                    updated += 1

                    if cov_dir and image_url:
                        png_jobs.append((image_url, cov_dir / matched_row["body"] / f"{local_name}.png", mkey))
                else:
                    # Keep richer local map, but download PNG if missing locally
                    if cov_dir and image_url:
                        png_dest = cov_dir / matched_row["body"] / f"{local_name}.png"
                        if not png_dest.is_file():
                            png_jobs.append((image_url, png_dest, mkey))
            else:
                used = names_by_body.setdefault(bkey, set())
                new_name = _next_free_map_name(used)
                used.add(new_name)
                conn.execute(
                    "INSERT INTO maps (body, name, system_address, body_id, saved, data) VALUES (?, ?, ?, ?, ?, ?)",
                    (body_name, new_name, srv_sys_addr, srv_body_id, srv_saved, sqlite3.Binary(blob_bytes)),
                )
                new_row = {
                    "body": body_name,
                    "name": new_name,
                    "system_address": srv_sys_addr,
                    "body_id": srv_body_id,
                    "saved": srv_saved,
                    "data": blob_bytes,
                    "_dec": dec,
                }
                by_body.setdefault(bkey, []).append(new_row)
                mkey = f"{body_name}|{new_name}"
                pulled_blobs[mkey] = blob_hash
                map_hashes[mkey] = f"{blob_hash}:"
                inserted += 1

                if cov_dir and image_url:
                    png_jobs.append((image_url, cov_dir / body_name / f"{new_name}.png", mkey))

        return inserted, updated, png_jobs

    def _download_map_pngs(self, token: str, png_jobs: List[Tuple[str, Path, str]]) -> int:
        if not png_jobs:
            return 0
        downloaded = 0
        pulled_pngs = self.synced_hashes.setdefault("pulled_pngs", {})
        pulled_blobs = self.synced_hashes.setdefault("pulled_blobs", {})
        map_hashes = self.synced_hashes.setdefault("maps", {})

        for image_url, dest_path, mkey in png_jobs:
            full_url = image_url if image_url.startswith("http") else f"{DEFAULT_SITE_ORIGIN}{image_url}"
            try:
                resp = self.session.get(
                    full_url,
                    headers=self._http_headers(token),
                    timeout=20,
                )
                if resp.status_code == 200:
                    png_bytes = resp.content
                    if png_bytes.startswith(b"\x89PNG\r\n\x1a\n"):
                        dest_path.parent.mkdir(parents=True, exist_ok=True)
                        dest_path.write_bytes(png_bytes)
                        ph = _hash_bytes(png_bytes)
                        pulled_pngs[mkey] = ph
                        if mkey in pulled_blobs:
                            map_hashes[mkey] = f"{pulled_blobs[mkey]}:{ph}"
                        downloaded += 1
                else:
                    logger.warning(f"[{PLUGIN_NAME}] Map PNG download HTTP {resp.status_code} for {image_url}")
            except Exception as e:
                logger.warning(f"[{PLUGIN_NAME}] Could not download map PNG {image_url}: {e}")
        return downloaded

    def _pull_squadron_data(
        self,
        db_path: Path,
        token: str,
        side_only: bool,
        include_cmdr: bool,
    ) -> Tuple[int, int, int, int]:
        """Pulls shared bookmarks, bodies, and maps from the server into local rhinospotter.db."""
        try:
            resp = self.session.get(
                DEFAULT_PULL_URL,
                headers=self._http_headers(token),
                timeout=25,
            )
            if resp.status_code != 200:
                logger.warning(f"[{PLUGIN_NAME}] Pull from server returned HTTP {resp.status_code}")
                return 0, 0, 0, 0
            payload = resp.json()
        except Exception as e:
            logger.warning(f"[{PLUGIN_NAME}] Pull from server failed: {e}")
            return 0, 0, 0, 0

        srv_bms = payload.get("bookmarks") or []
        srv_bodies = payload.get("bodies") or []
        srv_maps = payload.get("maps") or []

        bm_ins = bm_upd = map_ins = map_upd = 0
        png_jobs: List[Tuple[str, Path, str]] = []

        conn = sqlite3.connect(str(db_path), timeout=5.0)
        conn.row_factory = sqlite3.Row
        try:
            self._merge_pulled_bodies(conn, srv_bodies, side_only)
            bm_ins, bm_upd = self._merge_pulled_bookmarks(conn, srv_bms, side_only, include_cmdr)
            map_ins, map_upd, png_jobs = self._merge_pulled_maps(conn, db_path, token, srv_maps, side_only)
            conn.commit()
        finally:
            conn.close()

        if png_jobs:
            self._download_map_pngs(token, png_jobs)

        self._save_state()
        self.last_pull_ts = time.time()
        return bm_ins, bm_upd, map_ins, map_upd

    # ------------------------------------------------------------------
    # Main Sync Orchestration
    # ------------------------------------------------------------------

    def _sync_once(self):
        token = (config.get_str(CFG_TOKEN) or "").strip()
        if not token:
            self.set_status("Set Sync Key in Settings")
            return

        db_path = self.get_db_path()
        if not db_path.is_file():
            self.set_status("Waiting for RhinoSpotter DB")
            return

        side_only = bool(config.get_int(CFG_SIDE_ONLY, default=0))
        include_cmdr = bool(config.get_int(CFG_INCLUDE_CMDR, default=1))
        auto_pull = bool(config.get_int(CFG_AUTO_PULL, default=1))

        pull_due = auto_pull and (self.force_pull or (time.time() - self.last_pull_ts) >= PULL_INTERVAL_SEC)
        need_dedupe = int(self.synced_hashes.get("dedupe_version") or 0) < DEDUPE_SCHEMA_VER

        sig = self._db_mtime_sig(db_path)
        if not self.force_full and not pull_due and not need_dedupe and sig == self.last_mtime_sig:
            return

        if side_only and self.tracked_systems is None:
            self._fetch_tracked_systems(token)

        # 1. Run automatic self-healing dedupe on upgrade to v2.2.0 or Force Full Re-Sync
        dedupe_merged = 0
        if need_dedupe or self.force_full:
            try:
                dedupe_merged, _ = self._dedupe_local_bookmarks(db_path, include_cmdr)
            except sqlite3.Error as e:
                logger.warning(f"[{PLUGIN_NAME}] Local dedupe skipped (DB busy): {e}")

        # 2. Read local RhinoSpotter DB strictly read-only for outbound push
        try:
            raw_bodies, raw_bms, raw_ratings, raw_maps = self._read_rhinospotter_ro(db_path)
        except sqlite3.Error as e:
            logger.warning(f"[{PLUGIN_NAME}] SQLite read skipped (busy): {e}")
            return

        if self.force_full:
            self.synced_hashes = self._default_state()
            self.synced_hashes["dedupe_version"] = DEDUPE_SCHEMA_VER
            self.force_full = False

        out_bodies = []
        new_body_hashes = {}
        for row in raw_bodies:
            sys_name = str(row.get("system") or "").strip()
            if side_only and self.tracked_systems and sys_name.lower() not in self.tracked_systems:
                continue
            try:
                d = json.loads(row["data"])
            except Exception:
                continue
            entry = {
                "system": sys_name,
                "name": row.get("name") or d.get("name"),
                "system_address": row.get("system_address") or d.get("system_address"),
                "body_id": row.get("body_id") if row.get("body_id") is not None else d.get("body_id"),
                "ground": d.get("ground") or "",
                "planet_class": d.get("planet_class") or "",
                "volcanism": d.get("volcanism") or "",
                "distance": d.get("distance"),
                "gravity": d.get("gravity"),
                "locations": d.get("locations"),
            }
            key = f"{sys_name}|{entry['name']}"
            h = _hash_obj(entry)
            if self.synced_hashes.setdefault("bodies", {}).get(key) != h:
                out_bodies.append(entry)
                new_body_hashes[key] = h

        out_bms = []
        new_bm_hashes = {}
        for row in raw_bms:
            entry = _build_bm_upload_entry(row, include_cmdr)
            if not entry:
                continue
            sys_name = entry["system"]
            if side_only and self.tracked_systems and sys_name.lower() not in self.tracked_systems:
                continue
            key = str(row["id"])
            h = _hash_obj(entry)
            if self.synced_hashes.setdefault("bookmarks", {}).get(key) != h:
                out_bms.append(entry)
                new_bm_hashes[key] = h

        out_ratings = []
        new_rt_hashes = {}
        for row in raw_ratings:
            raw_key = str(row.get("key") or "")
            parts = raw_key[5:].split("|")
            if len(parts) != 3:
                continue
            sys_name, body_name, loc_str = parts
            if side_only and self.tracked_systems and sys_name.lower() not in self.tracked_systems:
                continue
            loc_idx = _safe_int(loc_str)
            val = _safe_int(row.get("value"), 0)
            if loc_idx is None or val not in (-1, 1):
                continue
            entry = {"system": sys_name, "body": body_name, "location_index": loc_idx, "rating": val}
            h = _hash_obj(entry)
            if self.synced_hashes.setdefault("ratings", {}).get(raw_key) != h:
                out_ratings.append(entry)
                new_rt_hashes[raw_key] = h

        pushed_spots = 0
        if out_bodies or out_bms or out_ratings:
            self.set_status(f"Syncing {len(out_bms)} spots / {len(out_bodies)} bodies...")
            payload = {
                "bodies": out_bodies,
                "bookmarks": out_bms,
                "ratings": out_ratings,
                "client_id": config.get_str(CFG_CLIENT_ID) or "",
            }
            try:
                resp = self.session.post(
                    DEFAULT_SYNC_URL,
                    json=payload,
                    headers=self._http_headers(token, json_body=True),
                    timeout=25,
                )
                if resp.status_code == 200:
                    self.synced_hashes["bodies"].update(new_body_hashes)
                    self.synced_hashes["bookmarks"].update(new_bm_hashes)
                    self.synced_hashes["ratings"].update(new_rt_hashes)
                    self._save_state()
                    pushed_spots = len(out_bms)
                elif resp.status_code == 403:
                    logger.error(f"[{PLUGIN_NAME}] HTTP 403 during sync (invalid sync key)")
                    self.set_status("Invalid Sync Key")
                    return
                else:
                    logger.error(f"[{PLUGIN_NAME}] HTTP {resp.status_code} during sync")
                    self.set_status(f"Sync error (HTTP {resp.status_code})")
                    return
            except requests.exceptions.SSLError as e:
                logger.error(f"[{PLUGIN_NAME}] SSL error during sync: {e}")
                self.set_status("SSL error (check EDMC log)")
                return
            except requests.exceptions.RequestException as e:
                logger.error(f"[{PLUGIN_NAME}] Sync failed: {e}")
                self.set_status("Server unreachable")
                return

        # 3. Upload any new/updated map blobs + PNGs
        maps_up = self._sync_maps(db_path, token, raw_bodies, raw_bms, raw_maps, side_only, include_cmdr)

        # 4. Pull shared squadron bookmarks & maps into local DB
        bm_in = bm_upd = map_in = map_upd = 0
        if pull_due:
            self.force_pull = False
            try:
                bm_in, bm_upd, map_in, map_upd = self._pull_squadron_data(db_path, token, side_only, include_cmdr)
            except sqlite3.Error as e:
                logger.warning(f"[{PLUGIN_NAME}] Pull write skipped (DB busy): {e}")

        # Snapshot mtime AFTER our own local writes so pulled changes don't trigger an echo loop
        self.last_mtime_sig = self._db_mtime_sig(db_path)

        total_bms = len(self.synced_hashes.get("bookmarks", {}))
        total_maps = len(self.synced_hashes.get("maps", {}))

        parts_msg = []
        if dedupe_merged:
            parts_msg.append(f"cleaned {dedupe_merged} dupes")
        if pushed_spots or maps_up:
            parts_msg.append(f"↑{pushed_spots}s/{maps_up}m")
        if bm_in or bm_upd or map_in or map_upd:
            parts_msg.append(f"↓{bm_in + bm_upd}s/{map_in + map_upd}m")

        if parts_msg:
            self.set_status(f"Synced {' '.join(parts_msg)} ({total_bms}s/{total_maps}m)")
        else:
            self.set_status(f"Up to date ({total_bms} spots, {total_maps} maps)")

    def _loop(self):
        time.sleep(3)
        while not self.stop_event.is_set():
            try:
                self._sync_once()
            except Exception as e:
                logger.exception(f"[{PLUGIN_NAME}] Unexpected sync error: {e}")
            self.wake_event.wait(POLL_INTERVAL_SEC)
            self.wake_event.clear()


# ---------------------------------------------------------------------------
# EDMC Plugin Hooks
# ---------------------------------------------------------------------------

_worker: Optional[RhinoSyncWorker] = None
_pref_token_var: Optional[tk.StringVar] = None
_pref_db_var: Optional[tk.StringVar] = None
_pref_side_only_var: Optional[tk.IntVar] = None
_pref_cmdr_var: Optional[tk.IntVar] = None
_pref_auto_pull_var: Optional[tk.IntVar] = None


def plugin_start3(plugin_dir: str) -> str:
    global _worker
    if config.get_int(CFG_INCLUDE_CMDR, default=-1) == -1:
        config.set(CFG_INCLUDE_CMDR, 1)
    if config.get_int(CFG_AUTO_PULL, default=-1) == -1:
        config.set(CFG_AUTO_PULL, 1)
    _worker = RhinoSyncWorker(plugin_dir)
    _worker.start()
    return PLUGIN_NAME


def plugin_app(parent: tk.Frame) -> tk.Frame:
    frame = tk.Frame(parent)
    tk.Label(frame, text=f"SIDE RhinoSync v{__version__}:").grid(row=0, column=0, sticky=tk.W)
    status = tk.Label(frame, text="Initializing...")
    status.grid(row=0, column=1, sticky=tk.W, padx=(4, 8))
    btn = tk.Button(frame, text="Sync Now", command=lambda: _worker and _worker.trigger_sync(pull=True))
    btn.grid(row=0, column=2, sticky=tk.E)
    if _worker:
        _worker.frame = frame
        _worker.status_label = status
    return frame


def plugin_prefs(parent: nb.Notebook, cmdr: str, is_beta: bool) -> nb.Frame:
    global _pref_token_var, _pref_db_var, _pref_side_only_var, _pref_cmdr_var, _pref_auto_pull_var
    frame = nb.Frame(parent)
    frame.columnconfigure(1, weight=1)

    _pref_token_var = tk.StringVar(value=config.get_str(CFG_TOKEN) or "")
    _pref_db_var = tk.StringVar(value=config.get_str(CFG_DB_PATH) or "")
    _pref_side_only_var = tk.IntVar(value=config.get_int(CFG_SIDE_ONLY, default=0))
    _pref_cmdr_var = tk.IntVar(value=config.get_int(CFG_INCLUDE_CMDR, default=1))
    _pref_auto_pull_var = tk.IntVar(value=config.get_int(CFG_AUTO_PULL, default=1))

    nb.Label(frame, text="Squadron Sync Key:").grid(row=0, column=0, padx=10, pady=(10, 4), sticky=tk.W)
    nb.EntryMenu(frame, textvariable=_pref_token_var, show="*").grid(row=0, column=1, padx=10, pady=(10, 4), sticky=tk.EW)

    nb.Label(frame, text="RhinoSpotter DB (blank = auto):").grid(row=1, column=0, padx=10, pady=4, sticky=tk.W)
    nb.EntryMenu(frame, textvariable=_pref_db_var).grid(row=1, column=1, padx=10, pady=4, sticky=tk.EW)

    nb.Checkbutton(
        frame,
        text="Automatically pull shared squadron bookmarks & maps into local EDRhinoSpotter",
        variable=_pref_auto_pull_var,
    ).grid(row=2, column=0, columnspan=2, padx=10, pady=4, sticky=tk.W)

    nb.Checkbutton(
        frame,
        text="Only sync systems tracked by Sidewinder Syndicate (leave unchecked to include nearby Powerplay anchors)",
        variable=_pref_side_only_var,
    ).grid(row=3, column=0, columnspan=2, padx=10, pady=4, sticky=tk.W)

    nb.Checkbutton(
        frame,
        text="Include my CMDR name on shared deposit bookmarks",
        variable=_pref_cmdr_var,
    ).grid(row=4, column=0, columnspan=2, padx=10, pady=4, sticky=tk.W)

    nb.Button(
        frame,
        text="Force Full Re-Sync & Dedupe Now",
        command=lambda: _worker and _worker.trigger_sync(full=True, pull=True),
    ).grid(row=5, column=0, padx=10, pady=(10, 4), sticky=tk.W)

    return frame


def prefs_changed(cmdr: str, is_beta: bool) -> None:
    if _pref_token_var is not None:
        config.set(CFG_TOKEN, _pref_token_var.get().strip())
    if _pref_db_var is not None:
        config.set(CFG_DB_PATH, _pref_db_var.get().strip())
    if _pref_side_only_var is not None:
        config.set(CFG_SIDE_ONLY, int(_pref_side_only_var.get()))
    if _pref_cmdr_var is not None:
        config.set(CFG_INCLUDE_CMDR, int(_pref_cmdr_var.get()))
    if _pref_auto_pull_var is not None:
        config.set(CFG_AUTO_PULL, int(_pref_auto_pull_var.get()))
    if _worker:
        _worker.tracked_systems = None
        _worker.trigger_sync(pull=True)


def journal_entry(cmdr, is_beta, system, station, entry, state):
    if is_beta or not _worker:
        return
    ev = entry.get("event")
    if ev in SYNC_EVENTS:
        _worker.trigger_sync(pull=(ev in PULL_TRIGGER_EVENTS))


def plugin_stop() -> None:
    if _worker:
        _worker.stop()
