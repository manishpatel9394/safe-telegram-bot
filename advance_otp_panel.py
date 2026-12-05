#!/usr/bin/env python3
"""
OTP Panel Bot — Supabase + Firebase — Rich Messages (Bot API 10.1+)
Full Featured Edition:
- Keys: Unlimited generation, device limit, block/unblock, device reset, assign user, expiry management
- Referrals: Anti-fraud tracking, threshold config, VIP or Free Key reward, top referrers, admin controls
- Channels: Multiple channel gate, mandatory/optional toggle, verify toggle, leave detection
- Panels: Multiple Firebase panels, live connection tester, active/disabled toggle
- Users: User list, search, block/unblock, VIP grant, admin role assignment
- System: Capacity limits (max_users), JSON backup export, broadcast system, maintenance mode
"""
import asyncio, html, json, io, logging, os, random, re, string, time
from datetime import datetime, timezone, timedelta
from typing import Optional
import aiohttp
from dotenv import load_dotenv

load_dotenv()

from telegram import (
    Update, InlineKeyboardButton, InlineKeyboardMarkup,
    ReplyKeyboardRemove, BotCommand,
)
from telegram.error import BadRequest, Forbidden, RetryAfter, Conflict
from telegram.ext import (
    Application, CommandHandler, CallbackQueryHandler,
    MessageHandler, filters, ContextTypes,
)
from rich import (
    send_rich, edit_rich, close as rich_close,
    quote, quote_x, slideshow, buttons_row, h2, h3, USE_RICH_BUTTONS,
)

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger("panelbot")

# ─── Config ────────────────────────────────────────────────────
BOT_TOKEN  = os.getenv("BOT_TOKEN", "")
SUPA_URL   = os.getenv("SUPABASE_URL", "").rstrip("/")
SUPA_KEY   = os.getenv("SUPABASE_KEY", "")
OWNER_IDS  = {int(x) for x in os.getenv("OWNER_ID", "").split(",") if x.strip().isdigit()}
def resolve_banner_url(url: str) -> str:
    if not url: return ""
    u = url.strip()
    if "wallpapers-clan.com/desktop-wallpapers/spider-man-romantic-under-the-rain-gif" in u:
        return "https://wallpapers-clan.com/wp-content/uploads/2025/01/spider-man-romantic-under-the-rain-gif-desktop-wallpaper-preview.gif"
    return u

BANNER_URL = resolve_banner_url(os.getenv("BANNER_URL", ""))  # optional, for slideshow banner
if not (BOT_TOKEN and SUPA_URL and SUPA_KEY):
    raise SystemExit("Missing BOT_TOKEN / SUPABASE_URL / SUPABASE_KEY")

SMS_PREVIEW_LIMIT  = 3
DEVICE_PAGE_SIZE   = 5
USER_COOLDOWN      = 0.6
PANEL_CACHE_TTL    = 180
FIREBASE_TIMEOUT   = 8

# ─── Helpers ───────────────────────────────────────────────────
def now_iso() -> str: return datetime.now(timezone.utc).isoformat()

def parse_iso(s) -> Optional[datetime]:
    if not s: return None
    try: return datetime.fromisoformat(str(s).replace("Z", "+00:00"))
    except Exception: return None

def escape(s) -> str: return html.escape(str(s or ""))

# ─── Input Sanitization & Security ────────────────────────────
class Sanitize:
    _SAFE_ID = re.compile(r"^[a-zA-Z0-9_\-]{1,64}$")
    _SAFE_KEY = re.compile(r"^[a-zA-Z0-9\-_]{4,64}$")
    _SAFE_USER_ID = re.compile(r"^\d{4,15}$")
    _SAFE_CHAN_HANDLE = re.compile(r"^@?[a-zA-Z0-9_]{4,32}$")
    _SAFE_CHAN_ID = re.compile(r"^-?\d{5,20}$")
    _FIREBASE_URL = re.compile(r"^https:\/\/[a-zA-Z0-9\-]+(\.firebaseio\.com|\.firebasedatabase\.app)\/?$")

    @classmethod
    def device_id(cls, s: Optional[str]) -> Optional[str]:
        if not s or not isinstance(s, str): return None
        s = s.strip()
        return s if cls._SAFE_ID.match(s) else None

    @classmethod
    def key_code(cls, s: Optional[str]) -> Optional[str]:
        if not s or not isinstance(s, str): return None
        s = s.strip().upper()
        return s if cls._SAFE_KEY.match(s) else None

    @classmethod
    def user_id(cls, s: any) -> Optional[int]:
        if s is None: return None
        s = str(s).strip()
        if cls._SAFE_USER_ID.match(s):
            try:
                v = int(s)
                return v if 0 < v < (2**63 - 1) else None
            except Exception:
                return None
        return None

    @classmethod
    def panel_url(cls, s: Optional[str]) -> Optional[str]:
        if not s or not isinstance(s, str): return None
        s = s.strip().rstrip("/")
        return s if cls._FIREBASE_URL.match(s) else None

    @classmethod
    def channel_handle(cls, s: Optional[str]) -> Optional[str]:
        if not s or not isinstance(s, str): return None
        s = s.strip()
        if cls._SAFE_CHAN_HANDLE.match(s):
            return s if s.startswith("@") else f"@{s}"
        return None

    @classmethod
    def channel_target(cls, s: Optional[str]) -> Optional[str]:
        if not s or not isinstance(s, str): return None
        s = s.strip()
        if cls._SAFE_CHAN_HANDLE.match(s):
            return s if s.startswith("@") else f"@{s}"
        if cls._SAFE_CHAN_ID.match(s):
            return s
        return None

    @classmethod
    def clean_text(cls, s: Optional[str], max_len: int = 500) -> str:
        if not s: return ""
        # Strip control characters, allow newlines/tabs
        cleaned = "".join(ch for ch in str(s) if ch in ("\n", "\r", "\t") or (31 < ord(ch) < 65535))
        return cleaned.strip()[:max_len]


# ─── Concurrency Isolation & Anti-Flood Locks ─────────────────
_user_locks: dict[int, asyncio.Lock] = {}
_panel_fetch_locks: dict[int, asyncio.Lock] = {}
_panel_loading_users: set[int] = set()
_last_action: dict[int, float] = {}
_lock_cleanup_counter = 0

def extract_forwarded_chat(msg):
    if not msg: return None
    fo = getattr(msg, "forward_origin", None)
    if fo and hasattr(fo, "chat") and fo.chat:
        return fo.chat
    fc = getattr(msg, "forward_from_chat", None)
    if fc:
        return fc
    return None

def get_user_lock(uid: int) -> asyncio.Lock:
    """Returns per-user lock ensuring isolated, non-conflicting parallel user processing."""
    global _lock_cleanup_counter
    if uid not in _user_locks:
        _user_locks[uid] = asyncio.Lock()
    _lock_cleanup_counter += 1
    if _lock_cleanup_counter > 3000:
        _lock_cleanup_counter = 0
        stale = [k for k, v in _user_locks.items() if not v.locked()]
        if len(stale) > 1000:
            for k in stale[:500]:
                _user_locks.pop(k, None)
    return _user_locks[uid]

def _get_panel_lock(pid: int) -> asyncio.Lock:
    if pid not in _panel_fetch_locks:
        _panel_fetch_locks[pid] = asyncio.Lock()
    return _panel_fetch_locks[pid]

def cooldown(uid: int, sec: float = USER_COOLDOWN) -> bool:
    """Anti-trigger tap and rapid click protection with memory auto-pruning."""
    t = time.time()
    last = _last_action.get(uid, 0)
    if t - last < sec:
        return False
    _last_action[uid] = t
    if len(_last_action) > 4000:
        cutoff = t - 3600
        old = [k for k, v in _last_action.items() if v < cutoff]
        for k in old[:1000]:
            _last_action.pop(k, None)
    return True

async def safe_send(bot, chat_id: int, text: str, **kw):
    try: return await bot.send_message(chat_id=chat_id, text=text, **kw)
    except RetryAfter as e:
        await asyncio.sleep(e.retry_after + 1)
        try: return await bot.send_message(chat_id=chat_id, text=text, **kw)
        except Exception: return None
    except Exception as e:
        log.debug("safe_send: %s", e); return None

def kb_to_dict(kb):
    if kb is None: return None
    if hasattr(kb, "to_dict"): return kb.to_dict()
    return kb

async def send_card(bot, chat_id, html_str, reply_markup=None, fallback=None):
    return await send_rich(bot.token, chat_id, html_str,
                           reply_markup=kb_to_dict(reply_markup),
                           fallback_html=fallback)

async def edit_card(bot, chat_id, message_id, html_str, reply_markup=None, fallback=None):
    return await edit_rich(bot.token, chat_id, message_id, html_str,
                           reply_markup=kb_to_dict(reply_markup),
                           fallback_html=fallback)

# ─── OTP extraction ────────────────────────────────────────────
_OTP_PATTERNS = [
    re.compile(r"(?:otp|pin|code|password)[\s\:\-]*(\d{4,8})", re.I),
    re.compile(r"\b(G-\d{6})\b", re.I),
    re.compile(r"(?<!\d)(\d{6})(?!\d)"),
    re.compile(r"(?<!\d)(\d{4})(?!\d)"),
]
_NOISE = ["balance", "debited", "credited", "http://", "https://",
          "thank you", "rs.", "spent", "offer"]
def extract_otp(text: str) -> Optional[str]:
    if not text: return None
    low = text.lower()
    if any(x in low for x in _NOISE): return None
    for pat in _OTP_PATTERNS:
        m = pat.search(text)
        if m: return m.group(1)
    return None

# ─── Supabase ──────────────────────────────────────────────────
class Supa:
    _session: Optional[aiohttp.ClientSession] = None

    @classmethod
    async def session(cls):
        if cls._session is None or cls._session.closed:
            connector = aiohttp.TCPConnector(limit=60, limit_per_host=25, ttl_dns_cache=300)
            cls._session = aiohttp.ClientSession(
                connector=connector,
                headers={"apikey": SUPA_KEY,
                         "Authorization": f"Bearer {SUPA_KEY}",
                         "Content-Type": "application/json"},
                timeout=aiohttp.ClientTimeout(total=15))
        return cls._session

    @classmethod
    async def select(cls, table, params=None):
        try:
            s = await cls.session()
            async with s.get(f"{SUPA_URL}/rest/v1/{table}", params=params or {}) as r:
                if r.status >= 400: return []
                return await r.json()
        except Exception as e:
            log.warning("SELECT %s: %s", table, e); return []

    @classmethod
    async def insert(cls, table, data):
        try:
            s = await cls.session()
            async with s.post(f"{SUPA_URL}/rest/v1/{table}", json=data,
                              headers={"Prefer": "return=representation"}) as r:
                if r.status >= 400:
                    log.warning("INSERT %s -> %s", table, r.status); return None
                res = await r.json()
                return res[0] if isinstance(res, list) and res else res
        except Exception as e:
            log.warning("INSERT %s: %s", table, e); return None

    @classmethod
    async def update(cls, table, filt, data):
        try:
            s = await cls.session()
            async with s.patch(f"{SUPA_URL}/rest/v1/{table}", params=filt, json=data,
                               headers={"Prefer": "return=representation"}) as r:
                if r.status >= 400: return None
                res = await r.json()
                return res[0] if isinstance(res, list) and res else res
        except Exception as e:
            log.warning("UPDATE %s: %s", table, e); return None

    @classmethod
    async def delete(cls, table, filt):
        try:
            s = await cls.session()
            async with s.delete(f"{SUPA_URL}/rest/v1/{table}", params=filt) as r:
                return r.status < 400
        except Exception: return False

    @classmethod
    async def upsert(cls, table, data, on_conflict="key"):
        try:
            s = await cls.session()
            async with s.post(f"{SUPA_URL}/rest/v1/{table}",
                              params={"on_conflict": on_conflict}, json=data,
                              headers={"Prefer": "return=representation,resolution=merge-duplicates"}) as r:
                return r.status < 400
        except Exception: return False

    @classmethod
    async def close(cls):
        if cls._session and not cls._session.closed:
            await cls._session.close()

# ─── Settings ──────────────────────────────────────────────────
_settings_cache: dict[str, str] = {}
async def get_setting(k: str, default: str = "") -> str:
    if k in _settings_cache: return _settings_cache[k]
    rows = await Supa.select("settings", {"select": "value", "key": f"eq.{k}", "limit": "1"})
    v = rows[0]["value"] if rows else default
    _settings_cache[k] = v
    return v

async def set_setting(k: str, v: str):
    _settings_cache[k] = str(v)
    await Supa.upsert("settings", {"key": k, "value": str(v)})

# ─── Firebase ──────────────────────────────────────────────────
_fb_session: Optional[aiohttp.ClientSession] = None
_FB_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36",
    "Accept": "application/json, text/plain, */*",
}
async def fb_session():
    global _fb_session
    if _fb_session is None or _fb_session.closed:
        _fb_session = aiohttp.ClientSession(
            headers=_FB_HEADERS,
            timeout=aiohttp.ClientTimeout(total=FIREBASE_TIMEOUT),
            connector=aiohttp.TCPConnector(limit=60, limit_per_host=25, ttl_dns_cache=300, ssl=False))
    return _fb_session

async def fb_get(base_url, path=""):
    try:
        s = await fb_session()
        url = f"{base_url}/{path}.json" if path else f"{base_url}/.json"
        async with s.get(url) as r:
            if r.status != 200: return None
            return await r.json(content_type=None)
    except Exception:
        return None

async def test_firebase_conn(base_url: str) -> tuple[bool, str]:
    """Tests reachability and latency of a Firebase Realtime Database."""
    t0 = time.time()
    try:
        s = await fb_session()
        url = f"{base_url.rstrip('/')}/.json?shallow=true"
        async with s.get(url, timeout=aiohttp.ClientTimeout(total=4)) as r:
            latency = int((time.time() - t0) * 1000)
            if r.status == 200:
                return True, f"Online ({latency}ms)"
            elif r.status == 401 or r.status == 403:
                return True, f"Permission Denied ({r.status})"
            else:
                return False, f"HTTP {r.status} ({latency}ms)"
    except asyncio.TimeoutError:
        return False, "Timeout (>4s)"
    except Exception as e:
        return False, f"Failed: {type(e).__name__}"

def _clean_phone(v: any) -> Optional[str]:
    if not v: return None
    c = re.sub(r"\D", "", str(v))
    if len(c) == 10 and c[0] in "6789": return f"+91{c}"
    if len(c) == 12 and c.startswith("91") and c[2] in "6789": return f"+{c}"
    if len(c) == 11 and c.startswith("0") and c[1] in "6789": return f"+91{c[1:]}"
    return None

def _extract_nums_recursive(obj, max_depth=3) -> list[str]:
    out = set()
    def _walk(d, depth):
        if depth > max_depth: return
        if isinstance(d, dict):
            for k, v in d.items():
                k_lower = str(k).lower()
                if any(pk in k_lower for pk in ("phone", "mob", "sim", "num", "to")):
                    clean = _clean_phone(v)
                    if clean: out.add(clean)
                if isinstance(v, (dict, list)):
                    _walk(v, depth + 1)
        elif isinstance(d, list):
            for item in d:
                _walk(item, depth + 1)
    _walk(obj, 0)
    return sorted(out)

def _parse_battery(v) -> int:
    if isinstance(v, (int, float)): return int(v)
    if isinstance(v, str):
        d = re.sub(r"\D", "", v); return int(d) if d else 0
    return 0

# ─── Firebase Panel Discovery & Active Device Filtering (Matches DHpannel.html) ──
PANEL_ROOTS_CONFIG = [
    {"path": "clients", "rootKey": "clients", "msg": "messages/{id}"},
    {"path": "registeredDevices", "rootKey": "registeredDevices", "msg": "smsLogs/{id}"},
    {"path": "callForwarding", "rootKey": "callForwarding", "msg": "smsLogs/{id}"},
    {"path": "Verify_Device", "rootKey": "Verify_Device", "msg": "messages/{id}"},
    {"path": "user_data", "rootKey": "user_data", "msg": "user_sms/{id}"},
    {"path": "All_Users/CallForwarding", "rootKey": "All_Users", "msg": "user_sms/{id}"},
    {"path": "users", "rootKey": "users", "msg": "messages/{id}"},
    {"path": "devices", "rootKey": "devices", "msg": "messages/{id}"},
    {"path": "All_User/commands", "rootKey": "All_User", "msg": "messages/{id}"},
    {"path": "bookings", "rootKey": "bookings", "msg": "messages/{id}"},
]

def parse_last_seen_ms(val) -> Optional[float]:
    """Matches a1(e) from DHpannel.html: handles epoch numbers, ISO strings, and DD/MM/YYYY."""
    if not val:
        return None
    if isinstance(val, (int, float)):
        return float(val * 1000 if val < 1e12 else val)
    if isinstance(val, str) and val.strip():
        s = val.strip()
        try:
            dt = datetime.fromisoformat(s.replace("Z", "+00:00"))
            return dt.timestamp() * 1000
        except Exception:
            pass
        m = re.match(r"(\d{1,2})[\/\-](\d{1,2})[\/\-](\d{4})[T\s](\d{2}):(\d{2})(?::(\d{2}))?", s)
        if m:
            d, month, y, h, minute, sec = m.groups()
            try:
                dt = datetime(int(y), int(month), int(d), int(h), int(minute), int(sec or 0), tzinfo=timezone.utc)
                return dt.timestamp() * 1000
            except Exception:
                pass
    return None

def is_device_online(dev_data: dict, now_ms: float) -> bool:
    """Exact DHpannel.html online condition: !!r.status && (!u || Date.now() - u < 864e5)."""
    if not isinstance(dev_data, dict):
        return False
    raw_st = dev_data.get("status")
    if not raw_st:
        return False
    if str(raw_st).strip().lower() in ("false", "offline", "0", "disabled", "none", "null"):
        return False
    if raw_st is not True and str(raw_st).strip().lower() not in ("true", "online", "active", "1"):
        return False

    last_seen_raw = (
        dev_data.get("lastSeen") or dev_data.get("last_seen") or
        dev_data.get("lastOnline") or dev_data.get("last_online") or
        dev_data.get("lastActive") or dev_data.get("last_active") or
        dev_data.get("timestamp") or dev_data.get("time") or
        dev_data.get("dateTime") or dev_data.get("updatedAt") or
        dev_data.get("updated_at")
    )
    u = parse_last_seen_ms(last_seen_raw)
    # DHpannel condition: if lastSeen exists, must be within 24 hours (86,400,000 ms)
    if u is not None and (now_ms - u > 86400000):
        return False
    return True

# ─── Exact DHpannel.html Phone Number ($p) & Carrier Network (Pp & t1) Detection ──
_SA_PATTERN = r"(?:Number|नंबर|Nambhar|नम्बर|No\.?|Num)"
DH_PHONE_PATTERNS = [
    (re.compile(rf"(?:Jio|JIO)\s+{_SA_PATTERN}\s*[:\-]\s*([6-9][0-9]{{9}})", re.I), True),
    (re.compile(rf"(?:Airtel|AIRTEL)\s+{_SA_PATTERN}\s*[:\-]\s*([6-9][0-9]{{9}})", re.I), True),
    (re.compile(rf"(?:Vi|VI|Vodafone|VODAFONE|Idea|IDEA)\s+{_SA_PATTERN}\s*[:\-]\s*([6-9][0-9]{{9}})", re.I), True),
    (re.compile(rf"(?:BSNL|bsnl)\s+{_SA_PATTERN}\s*[:\-]\s*([6-9][0-9]{{9}})", re.I), True),
    (re.compile(rf"(?:MTNL|mtnl)\s+{_SA_PATTERN}\s*[:\-]\s*([6-9][0-9]{{9}})", re.I), True),
    (re.compile(rf"(?:Docomo|DOCOMO|Tata)\s+{_SA_PATTERN}\s*[:\-]\s*([6-9][0-9]{{9}})", re.I), True),
    (re.compile(rf"(?:Reliance|RELIANCE)\s+{_SA_PATTERN}\s*[:\-]\s*([6-9][0-9]{{9}})", re.I), True),
    (re.compile(rf"(?:Telenor|TELENOR)\s+{_SA_PATTERN}\s*[:\-]\s*([6-9][0-9]{{9}})", re.I), True),
    (re.compile(rf"(?:Uninor|UNINOR)\s+{_SA_PATTERN}\s*[:\-]\s*([6-9][0-9]{{9}})", re.I), True),
    (re.compile(rf"(?:Videocon|VIDEOCON)\s+{_SA_PATTERN}\s*[:\-]\s*([6-9][0-9]{{9}})", re.I), True),
    (re.compile(r"(?:नंबर|नम्बर)\s*[:\-]\s*([6-9][0-9]{9})"), False),
    (re.compile(r"(?:your\s+)?(?:mobile|mob\.?|phone|contact)\s+(?:no\.?|number|num|नंबर)\s*[:\-]\s*(\+?91[-\s]?[6-9][0-9]{9})", re.I), False),
    (re.compile(r"(?:your\s+)?(?:mobile|mob\.?|phone|contact)\s+(?:no\.?|number|num|नंबर)\s*[:\-]\s*([6-9][0-9]{9})", re.I), False),
    (re.compile(r"Number\s*[:\-]\s*([6-9][0-9]{9})", re.I), False),
    (re.compile(r"registered\s+(?:mobile\s+)?(?:number|no\.?)\s*[:\-]?\s*([6-9][0-9]{9})", re.I), False),
    (re.compile(r"(\+91[-\s]?[6-9][0-9]{9})"), False),
    (re.compile(r"(?:\b91)([6-9][0-9]{9})\b"), False),
    (re.compile(r"(?:^|\s|:)([6-9][0-9]{9})(?:\s|$|\.)"), False)
]

DH_NETWORK_SENDER_PATTERNS = [
    (re.compile(r"AIRTEL|JD-AIRTEL|VM-AIRTEL", re.I), "Airtel"),
    (re.compile(r"JIOINF|JIOMSG|JIONET|JIO", re.I), "Jio"),
    (re.compile(r"BSNLSM|BSNL", re.I), "BSNL"),
    (re.compile(r"VISMOB|VI-|VODA|VODAFONE", re.I), "Vodafone"),
    (re.compile(r"IDEACEL|IDEA", re.I), "Vi (Idea)"),
    (re.compile(r"MTNL", re.I), "MTNL"),
    (re.compile(r"TATADOC|DOCOMO", re.I), "Docomo"),
    (re.compile(r"UNINOR", re.I), "Uninor"),
    (re.compile(r"TELENOR", re.I), "Telenor"),
]

DH_NETWORK_BODY_PATTERNS = [
    (re.compile(r"\bJio\s+Number\b", re.I), "Jio"),
    (re.compile(r"\bAirtel\s+Number\b", re.I), "Airtel"),
    (re.compile(r"\bBSNL\s+Number\b", re.I), "BSNL"),
    (re.compile(r"\bVodafone\s+Number\b", re.I), "Vodafone"),
    (re.compile(r"\bIdea\s+Number\b", re.I), "Vi (Idea)"),
    (re.compile(r"\bVi\s+Number\b", re.I), "Vi"),
    (re.compile(r"\bMTNL\s+Number\b", re.I), "MTNL"),
    (re.compile(r"\bDocomo\s+Number\b", re.I), "Docomo"),
    (re.compile(r"\bReliance\s+Number\b", re.I), "Reliance"),
    (re.compile(r"\bTelenor\s+Number\b", re.I), "Telenor"),
    (re.compile(r"\bUninor\s+Number\b", re.I), "Uninor"),
    (re.compile(r"\bVideocon\s+Number\b", re.I), "Videocon"),
    (re.compile(r"\bJio\b", re.I), "Jio"),
    (re.compile(r"\bAirtel\b", re.I), "Airtel"),
    (re.compile(r"\bBSNL\b", re.I), "BSNL"),
    (re.compile(r"\bVodafone\b", re.I), "Vodafone"),
    (re.compile(r"\b(?:Idea|Vi)\b", re.I), "Vi"),
    (re.compile(r"\bMTNL\b", re.I), "MTNL"),
    (re.compile(r"\bDocomo\b", re.I), "Docomo"),
    (re.compile(r"\bReliance\s+(?:Jio|Communications)\b", re.I), "Reliance"),
    (re.compile(r"\bTelenor\b", re.I), "Telenor"),
    (re.compile(r"\bUninor\b", re.I), "Uninor"),
    (re.compile(r"\bVideocon\b", re.I), "Videocon"),
]

def dh_detect_network(text: str, sender: str) -> Optional[str]:
    """Matches gh(e, t) from DHpannel.html for detecting SIM carrier network."""
    for p, n in DH_NETWORK_SENDER_PATTERNS:
        if p.search(sender):
            return n
    combo = f"{text} {sender}"
    for p, n in DH_NETWORK_BODY_PATTERNS:
        if p.search(combo):
            return n
    return None

def dh_extract_phone_from_text(text: str) -> Optional[tuple[str, bool]]:
    """Matches yh(e) from DHpannel.html: returns (10-digit number, isStarred) or None."""
    for idx, (p, is_starred) in enumerate(DH_PHONE_PATTERNS):
        m = p.search(text)
        if m and m.group(1):
            digits = re.sub(r"[^\d]", "", m.group(1))
            num = None
            if len(digits) == 10 and digits[0] in "6789":
                num = digits
            elif len(digits) == 12 and digits.startswith("91") and digits[2] in "6789":
                num = digits[2:]
            if num:
                return (num, is_starred)
    return None

def dh_extract_device_info(dev_data: dict) -> tuple[Optional[str], Optional[str]]:
    """Matches n1(e) from DHpannel.html: direct mobNo or sims[0].phoneNumber."""
    phone = None
    mob = dev_data.get("mobNo")
    if mob and str(mob).strip() not in ("—", "-", "", "None", "null", "undefined"):
        c = re.sub(r"[^\d]", "", str(mob))
        if len(c) == 10 and c[0] in "6789": phone = c
        elif len(c) == 12 and c.startswith("91") and c[2] in "6789": phone = c[2:]
        elif len(c) >= 10: phone = c[-10:]

    if not phone and dev_data.get("sims"):
        sims = dev_data["sims"]
        sim_list = sims if isinstance(sims, list) else list(sims.values()) if isinstance(sims, dict) else []
        for s in sim_list:
            if isinstance(s, dict):
                p = s.get("phoneNumber") or s.get("number")
                if p and str(p).strip() not in ("—", "-", "", "None", "null", "undefined"):
                    c = re.sub(r"[^\d]", "", str(p))
                    if len(c) == 10 and c[0] in "6789": phone = c; break
                    elif len(c) == 12 and c.startswith("91") and c[2] in "6789": phone = c[2:]; break
                    elif len(c) >= 10: phone = c[-10:]; break

    prov = dev_data.get("service_provider") or dev_data.get("provider") or None
    if prov in ("—", "-", "", "None", "null", "undefined"): prov = None
    return phone, prov

def dh_analyze_sms(raw_msgs: dict) -> tuple[list[dict], list[str]]:
    """Exact ditto match of Xu(Gu(messages)) from DHpannel.html."""
    if not isinstance(raw_msgs, dict) or not raw_msgs:
        return [], []
    items = list(raw_msgs.items())
    chunk = items[-150:] if len(items) > 150 else items
    sms_list = []
    for _, m in chunk:
        if not isinstance(m, dict): continue
        txt = str(m.get("message") or m.get("body") or m.get("text") or "").strip()
        if txt:
            sms_list.append({
                "text": txt,
                "sender": str(m.get("sender") or m.get("from") or "Unknown")
            })
    sms_list.reverse()

    phone_map = {}
    networks = []
    for item in sms_list:
        l = dh_extract_phone_from_text(item["text"])
        o = dh_detect_network(item["text"], item["sender"])
        if l and not re.search(r"missed", item["text"], re.I):
            num, is_starred = l
            e = is_starred or bool(o)
            # DHpannel map logic: r.has(l.number) && !e || r.set(l.number, e)
            if num not in phone_map or e:
                phone_map[num] = e
        if o and o not in networks:
            networks.append(o)

    phone_numbers = [{"number": k, "isStarred": v} for k, v in phone_map.items()]
    return phone_numbers, networks

# In-memory permanent device SIM/Network cache to avoid repeated Firebase queries
_device_meta_cache: dict[str, dict] = {}

async def fetch_panel_devices(base_url: str, panel_id: int):
    """Accurately fetches genuine active online devices matching DHpannel.html logic with zero lag."""
    base_url = base_url.rstrip("/")
    s = await fb_session()

    async def _fetch_node(path: str, params=None):
        try:
            url = f"{base_url}/{path}.json" if path else f"{base_url}/.json"
            async with s.get(url, params=params, timeout=aiohttp.ClientTimeout(total=8.0)) as r:
                if r.status == 200:
                    return await r.json(content_type=None)
        except Exception as e:
            log.debug("fetch_node %s err: %s", path, e)
        return None

    # Step 1: Detect root node matching DHpannel.html priority
    shallow_data = await _fetch_node("", {"shallow": "true"})
    candidate_roots = []
    if isinstance(shallow_data, dict):
        for cfg in PANEL_ROOTS_CONFIG:
            if shallow_data.get(cfg["rootKey"]):
                candidate_roots.append(cfg)
        if not candidate_roots:
            for k in shallow_data.keys():
                if k not in ("messages", "commands"):
                    candidate_roots.append({"path": k, "rootKey": k, "msg": f"messages/{{id}}"})

    if not candidate_roots:
        candidate_roots = [{"path": "clients", "rootKey": "clients", "msg": "messages/{id}"}]

    now_ms = time.time() * 1000
    active_devices = []
    seen = set()

    for root_cfg in candidate_roots:
        root_path = root_cfg["path"]
        msg_tpl = root_cfg["msg"]

        root_data = await _fetch_node(root_path)
        if not isinstance(root_data, dict):
            continue

        for dev_id, dev_data in root_data.items():
            if not isinstance(dev_data, dict) or dev_id in seen:
                continue

            # Strict DHpannel.html online check: NEVER include offline devices
            if not is_device_online(dev_data, now_ms):
                continue

            seen.add(dev_id)
            phone, provider = dh_extract_device_info(dev_data)
            nums = [phone] if phone else []

            # Instant cache lookup for previously resolved SIM / Network (0ms lookup)
            cached_meta = _device_meta_cache.get(dev_id)
            if cached_meta:
                if not nums and cached_meta.get("numbers"):
                    nums = cached_meta["numbers"]
                if not provider and cached_meta.get("network"):
                    provider = cached_meta["network"]
            elif nums:
                _device_meta_cache[dev_id] = {"numbers": nums, "network": provider}

            model = dev_data.get("modelName") or dev_data.get("model") or dev_data.get("deviceName") or f"Device-{dev_id[:6]}"
            battery = _parse_battery(dev_data.get("battery"))
            sms_path = msg_tpl.replace("{id}", dev_id)

            active_devices.append({
                "id": dev_id,
                "name": str(model),
                "panel_id": panel_id,
                "base_url": base_url,
                "status": "online",
                "battery": battery,
                "numbers": nums,
                "network": provider,
                "sms_path": sms_path,
            })

        if active_devices:
            break

    # For active devices with no detected phone number in metadata, inspect latest 150 SMS
    # to find SIM number & carrier network (Exact DHpannel.html Xu / Gu logic)
    devices_without_nums = [d for d in active_devices if not d["numbers"] or not d.get("network")]
    if devices_without_nums:
        sem = asyncio.Semaphore(15)
        async def _enrich_from_sms(dev):
            async with sem:
                try:
                    sms_url = f"{base_url}/{dev['sms_path']}.json"
                    params = {"orderBy": '"$key"', "limitToLast": "150"}
                    async with s.get(sms_url, params=params, timeout=aiohttp.ClientTimeout(total=4.0)) as r:
                        if r.status == 200:
                            raw_msgs = await r.json(content_type=None)
                            phones, nets = dh_analyze_sms(raw_msgs)

                            if not dev["numbers"] and phones:
                                dev["numbers"] = [phones[0]["number"]]

                            if not dev.get("network") and nets:
                                dev["network"] = nets[0]

                            if dev["numbers"] or dev.get("network"):
                                _device_meta_cache[dev["id"]] = {"numbers": dev["numbers"], "network": dev.get("network")}
                except Exception as e:
                    log.debug("enrich err %s: %s", dev["id"], e)

        # Run concurrently across all devices with zero lag
        await asyncio.gather(*[_enrich_from_sms(d) for d in devices_without_nums])

    return active_devices

async def fetch_sms(device, limit=SMS_PREVIEW_LIMIT):
    try:
        s = await fb_session()
        raw_id = device.get("id") if isinstance(device, dict) else str(device)
        dev_id = Sanitize.device_id(raw_id)
        if not dev_id:
            log.warning("fetch_sms: rejected invalid device_id %r", raw_id)
            return []

        # Fast query: check device's configured sms_path first
        paths = []
        if isinstance(device, dict) and device.get("sms_path"):
            paths.append(device["sms_path"])
        paths.extend([f"messages/{dev_id}", f"user_sms/{dev_id}", f"smsLogs/{dev_id}", f"All_Users/sms/{dev_id}"])
        dedup_paths = list(dict.fromkeys(paths))

        raw_data = None
        for p in dedup_paths:
            try:
                url = f"{device['base_url']}/{p}.json"
                params = {"orderBy": '"$key"', "limitToLast": str(limit)}
                async with s.get(url, params=params, timeout=aiohttp.ClientTimeout(total=5.0)) as r:
                    if r.status == 200:
                        res = await r.json(content_type=None)
                        if isinstance(res, dict) and res:
                            raw_data = res
                            break
            except Exception:
                pass

        if not isinstance(raw_data, dict): return []
        entries = []
        for k, v in raw_data.items():
            if not isinstance(v, dict): continue
            body = v.get("message") or v.get("body") or v.get("msg") or v.get("text") or ""
            sender = v.get("sender") or v.get("number") or v.get("address") or v.get("from") or "Unknown"
            ts = v.get("timestamp") or v.get("id") or 0
            try:
                ts_int = int(ts)
            except Exception:
                ts_int = 0
            date_time = v.get("dateTime") or ""
            entries.append({
                "_key": k,
                "message": body,
                "sender": sender,
                "timestamp": ts_int,
                "dateTime": date_time,
                **v
            })
        entries.sort(key=lambda x: x.get("timestamp") or 0, reverse=True)
        return entries[:limit]
    except Exception as e:
        log.warning("fetch_sms err: %s", e)
        return []

_devices_cache: dict[int, tuple[float, list[dict]]] = {}
async def get_panel_devices(panel, force_refresh: bool = False):
    """Single-Flight cached fetcher: coalesces concurrent requests to avoid hammering Firebase."""
    pid = panel["id"]
    if not force_refresh:
        cached = _devices_cache.get(pid)
        if cached and (time.time() - cached[0] < PANEL_CACHE_TTL):
            return cached[1]

    # Acquire lock for this panel so only 1 worker queries Firebase
    lock = _get_panel_lock(pid)
    async with lock:
        # Re-check cache inside lock
        if not force_refresh:
            cached = _devices_cache.get(pid)
            if cached and (time.time() - cached[0] < PANEL_CACHE_TTL):
                return cached[1]
        devs = await fetch_panel_devices(panel["firebase_url"], pid)
        _devices_cache[pid] = (time.time(), devs)
        return devs

# ─── Users / access ────────────────────────────────────────────
async def get_user(uid: int):
    rows = await Supa.select("users", {"select": "*", "user_id": f"eq.{uid}", "limit": "1"})
    return rows[0] if rows else None

async def is_admin_or_owner(uid: int) -> bool:
    if uid in OWNER_IDS: return True
    u = await get_user(uid)
    return bool(u and u.get("is_admin"))

def is_owner(uid: int) -> bool:
    return uid in OWNER_IDS

async def ensure_user(tg_user, referred_by=None) -> tuple[Optional[dict], bool]:
    """Ensures user exists. Returns (user_dict, is_new_user)."""
    uid = tg_user.id
    u = await get_user(uid)
    if u:
        await Supa.update("users", {"user_id": f"eq.{uid}"},
                          {"last_seen": now_iso(),
                           "username": tg_user.username,
                           "first_name": tg_user.first_name})
        return u, False
    
    # Check max users capacity limit
    try: max_u = int(await get_setting("max_users", "2000"))
    except Exception: max_u = 2000
    if max_u > 0 and uid not in OWNER_IDS:
        rows = await Supa.select("users", {"select": "user_id", "limit": "1", "offset": str(max_u)})
        if rows: return None, False
        
    await Supa.insert("users", {
        "user_id": uid,
        "username": tg_user.username,
        "first_name": tg_user.first_name,
        "referred_by": referred_by,
        "referral_count": 0,
        "is_blocked": False,
        "is_admin": uid in OWNER_IDS
    })
    
    # Record referral relationship in referrals table if valid
    if referred_by and referred_by != uid:
        try:
            ref_owner = await get_user(referred_by)
            if ref_owner:
                await Supa.insert("referrals", {
                    "referrer_id": referred_by,
                    "referred_id": uid,
                    "rewarded": False
                })
        except Exception as e:
            log.warning("referral record insert error: %s", e)

    return await get_user(uid), True

def user_has_vip(u) -> bool:
    if not u: return False
    exp = parse_iso(u.get("access_until"))
    return bool(exp and exp > datetime.now(timezone.utc))

def is_key_unlimited(k) -> bool:
    if not k: return False
    dl = k.get("device_limit")
    if dl is None: return False
    try:
        val = int(dl)
        return val == 0 or val >= 999999
    except (ValueError, TypeError):
        return False

async def get_active_key(uid: int):
    rows = await Supa.select("keys", {"select": "*", "bound_user_id": f"eq.{uid}",
                                      "is_active": "eq.true", "is_blocked": "eq.false",
                                      "order": "id.desc", "limit": "1"})
    if not rows: return None
    k = rows[0]
    exp = parse_iso(k.get("expires_at"))
    if exp and exp <= datetime.now(timezone.utc): return None
    return k

async def can_access(uid: int) -> tuple[bool, str]:
    if uid in OWNER_IDS: return True, ""
    u = await get_user(uid)
    if not u: return False, "user_not_found"
    if u.get("is_blocked"): return False, "blocked"
    if u.get("is_admin"): return True, ""
    if user_has_vip(u): return True, ""
    if await get_active_key(uid): return True, ""
    return False, "no_access"

async def device_access(uid: int, panel_id: int, device_id: str) -> tuple[bool, str]:
    if uid in OWNER_IDS: return True, ""
    u = await get_user(uid) or {}
    if u.get("is_admin"): return True, ""
    if user_has_vip(u): return True, ""
    key = await get_active_key(uid)
    if not key: return False, "🔒 No active key. Use /setkey or earn via referrals."
    if is_key_unlimited(key): return True, ""
    bound = await Supa.select("key_devices", {"select": "device_id", "key_code": f"eq.{key['key_code']}"})
    if any(b["device_id"] == device_id for b in bound): return True, ""
    raw_dl = key.get("device_limit")
    limit = 1 if raw_dl is None else int(raw_dl)
    if len(bound) >= limit:
        return False, f"🔒 Device limit reached ({len(bound)}/{limit}). Admin se reset karwayein."
    await Supa.insert("key_devices", {"key_code": key["key_code"], "device_id": device_id, "panel_id": panel_id})
    return True, ""

# ─── Channels ──────────────────────────────────────────────────
async def missing_channels(bot, uid: int) -> list[dict]:
    if (await get_setting("channel_gate_enabled", "on")) != "on": return []
    rows = await Supa.select("channels", {"select": "*", "is_active": "eq.true",
                                          "is_mandatory": "eq.true", "verify_enabled": "eq.true",
                                          "order": "sort_order.asc"})
    missing = []
    for ch in rows:
        try:
            target = ch["channel_id"]
            if str(target).startswith("-") and str(target)[1:].isdigit():
                target = int(target)
            m = await bot.get_chat_member(target, uid)
            if m.status in ("left", "kicked"): missing.append(ch)
        except Exception:
            missing.append(ch)
    return missing

# ─── Keys ──────────────────────────────────────────────────────
def gen_key_code() -> str:
    return "OTP-" + "".join(random.choices(string.ascii_uppercase + string.digits, k=12))

async def bind_key(uid: int, code: str) -> tuple[str, Optional[dict]]:
    rows = await Supa.select("keys", {"select": "*", "key_code": f"eq.{code}", "limit": "1"})
    if not rows: return "invalid", None
    k = rows[0]
    if k.get("is_blocked"): return "blocked", None
    if not k.get("is_active"): return "inactive", None
    if k.get("bound_user_id") and k["bound_user_id"] != uid: return "taken", None
    exp = parse_iso(k.get("expires_at"))
    if exp and exp <= datetime.now(timezone.utc): return "expired", None
    await Supa.update("keys", {"id": f"eq.{k['id']}"}, {"bound_user_id": uid})
    return "ok", k

# ─── Referral System Logic ────────────────────────────────────
async def credit_referral_reward(bot, referred_id: int):
    """Credits the referral point to the referrer after the referred user joins and verifies."""
    if (await get_setting("referral_enabled", "on")) != "on":
        return
    rows = await Supa.select("referrals", {"select": "*", "referred_id": f"eq.{referred_id}",
                                          "rewarded": "eq.false", "limit": "1"})
    if not rows:
        return
    ref_record = rows[0]
    referrer_id = ref_record["referrer_id"]
    r = await get_user(referrer_id)
    if not r:
        return

    threshold = int(await get_setting("referral_threshold", "5"))
    reward_days = int(await get_setting("referral_reward_days", "3"))
    reward_type = await get_setting("referral_reward_type", "vip")
    reward_dl = int(await get_setting("referral_reward_dev_limit", "0"))

    new_count = int(r.get("referral_count") or 0) + 1

    if new_count >= threshold:
        # Threshold reached: Award reward
        if reward_type == "key":
            # Generate and grant a Free Key
            code = gen_key_code()
            exp = (datetime.now(timezone.utc) + timedelta(days=reward_days)).isoformat()
            await Supa.insert("keys", {
                "key_code": code,
                "device_limit": reward_dl,
                "expires_at": exp,
                "is_active": True,
                "is_blocked": False,
                "bound_user_id": referrer_id,
                "created_by": 0,
                "notes": f"Referral reward ({threshold} refs)"
            })
            await Supa.update("users", {"user_id": f"eq.{referrer_id}"},
                              {"referral_count": new_count - threshold})
            dl_desc = "♾ Unlimited Devices" if reward_dl == 0 else f"{reward_dl} device{'s' if reward_dl > 1 else ''}"
            msg = (h2("🎁 Free Key Earned!")
                   + quote(f"🎉 Aapne <b>{threshold} users</b> refer kiye!\n\n"
                           f"Aapki free access key generate ho chuki hai:\n"
                           f"🔑 Code: <code>{code}</code>\n"
                           f"📱 Device Limit: <b>{dl_desc}</b>\n"
                           f"⏳ Validity: <b>{reward_days} din</b>\n\n"
                           f"Activate karne ke liye use karein:\n"
                           f"<code>/setkey {code}</code>", cite="Referral Reward"))
            await send_card(bot, referrer_id, msg)
        else:
            # Grant VIP access days
            base = parse_iso(r.get("access_until"))
            now = datetime.now(timezone.utc)
            start = base if base and base > now else now
            new_exp = start + timedelta(days=reward_days)
            await Supa.update("users", {"user_id": f"eq.{referrer_id}"},
                              {"access_until": new_exp.isoformat(), "referral_count": new_count - threshold})
            msg = (h2("🎁 VIP Reward Added!")
                   + quote(f"🎉 Aapne <b>{threshold} users</b> refer kiye!\n\n"
                           f"Aapko <b>{reward_days} din</b> ka VIP Access mil gaya hai!\n"
                           f"Valid until: <b>{new_exp.strftime('%d %b %Y %H:%M')} UTC</b>", cite="Referral Reward"))
            await send_card(bot, referrer_id, msg)

        await Supa.update("referrals", {"id": f"eq.{ref_record['id']}"}, {"rewarded": True})
        await audit(referrer_id, "referral_reward_earned", str(referred_id),
                    {"type": reward_type, "reward_days": reward_days, "threshold": threshold})
    else:
        # Just update referral count
        await Supa.update("users", {"user_id": f"eq.{referrer_id}"}, {"referral_count": new_count})
        await Supa.update("referrals", {"id": f"eq.{ref_record['id']}"}, {"rewarded": True})
        rem = threshold - new_count
        reward_desc = f"{reward_days} din VIP" if reward_type == "vip" else f"Free Key ({reward_days}d)"
        try:
            await safe_send(bot, referrer_id,
                            f"👥 <b>New Referral Joined!</b>\n"
                            f"Aapke link se ek user join hua.\n"
                            f"📊 Progress: <b>{new_count}/{threshold}</b>\n"
                            f"🎁 Reward ({reward_desc}) ke liye <b>{rem}</b> aur invite karein!",
                            parse_mode="HTML")
        except Exception:
            pass

# ─── Audit ─────────────────────────────────────────────────────
async def audit(actor: int, action: str, target: str = "", meta: dict = None):
    try:
        await Supa.insert("audit_log", {"actor_id": actor, "action": action,
                                        "target": str(target), "meta": meta or {}})
    except Exception: pass

# ─── Menus (100% Inline Keyboards — No in-chat reply keyboards) ─────────
def home_inline_kb(uid: int, is_adm: bool = False) -> InlineKeyboardMarkup:
    inline_rows = [
        [InlineKeyboardButton("📱 LIVE DEVICES", callback_data="user:devices", style="success"),
         InlineKeyboardButton("🔑 MY KEY", callback_data="user:mykey", style="primary")],
        [InlineKeyboardButton("👥 REFER & EARN", callback_data="user:referral", style="primary"),
         InlineKeyboardButton("ℹ️ HELP & GUIDE", callback_data="user:help", style="primary")]
    ]
    if uid in OWNER_IDS or is_adm:
        inline_rows.append([InlineKeyboardButton("⚙️ ADMIN CONTROL PANEL", callback_data="adm:home", style="primary")])
    return InlineKeyboardMarkup(inline_rows)

def main_menu(uid: int, is_adm: bool = False) -> InlineKeyboardMarkup:
    """Pure inline keyboard attached directly to card — zero in-chat reply keyboard."""
    return home_inline_kb(uid, is_adm)

def back_kb(cb="home", label="🔙 Back", style="danger"):
    return InlineKeyboardMarkup([[InlineKeyboardButton(label, callback_data=cb, style=style)]])

def admin_home_kb():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("🔑 Keys", callback_data="adm:keys:0", style="primary"),
         InlineKeyboardButton("🌐 Panels", callback_data="adm:panels", style="primary")],
        [InlineKeyboardButton("📢 Channels", callback_data="adm:channels", style="primary"),
         InlineKeyboardButton("👥 Users", callback_data="adm:users:0", style="primary")],
        [InlineKeyboardButton("🎁 Referrals", callback_data="adm:refs:0", style="primary"),
         InlineKeyboardButton("📣 Promos", callback_data="adm:promos", style="primary")],
        [InlineKeyboardButton("⚙️ Settings", callback_data="adm:settings", style="primary"),
         InlineKeyboardButton("📊 System & Backup", callback_data="adm:sys", style="primary")],
        [InlineKeyboardButton("📢 Broadcast", callback_data="adm:broadcast", style="success"),
         InlineKeyboardButton("🔍 Search", callback_data="adm:search_menu")],
        [InlineKeyboardButton("🔙 Close", callback_data="home", style="danger")]
    ])

# ─── Rich renders (User) ──────────────────────────────────────
async def render_panels(bot, chat_id, mid=None, edit=False, q=None):
    panels = await Supa.select("panels", {"select": "*", "is_active": "eq.true", "order": "id.asc"})
    if not panels:
        html_str = h2("❌ No Panels") + quote("Admin se contact karein.", cite="Config")
        kb = back_kb("home", style="danger")
        if edit and q: await edit_card(bot, chat_id, mid, html_str, kb)
        else: await send_card(bot, chat_id, html_str, kb)
        return
    rows = [[InlineKeyboardButton(f"🌐 {escape(p['name'])}", callback_data=f"pnl:{p['id']}:0", style="primary")] for p in panels]
    rows.append([InlineKeyboardButton("🔙 Back to Menu", callback_data="home", style="danger")])
    kb = InlineKeyboardMarkup(rows)
    html_str = h2("🌐 Select Panel") + quote("Neeche se panel select karein jiske numbers access karne hain:", cite="Panels")
    if edit and q: await edit_card(bot, chat_id, mid, html_str, kb)
    else: await send_card(bot, chat_id, html_str, kb)

async def render_device_page(bot, chat_id, mid, panel_id, page, uid: Optional[int] = None, force_refresh: bool = False):
    panels = await Supa.select("panels", {"select": "*", "id": f"eq.{panel_id}", "is_active": "eq.true", "limit": "1"})
    if not panels:
        await edit_card(bot, chat_id, mid, h2("❌ Panel not found"), back_kb("home", style="danger")); return
    panel = panels[0]
    devs = await get_panel_devices(panel, force_refresh=force_refresh)

    # Strictly filter active online devices (NO red offline devices allowed)
    active_all = [d for d in devs if d.get("status") == "online"]

    if not active_all:
        html_str = (
            h2(f"🌐 {escape(panel['name'])} — Live Numbers")
            + quote("⏳ <b>Abhi koi active SIM online nahi mili.</b>\n\n"
                    "• Realtime worker naye active SIM check kar raha hai.\n"
                    "• Thodi der baad <b>🔄 Refresh Numbers</b> dabayein.", cite=escape(panel["name"]))
        )
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("🔄 Refresh Numbers", callback_data=f"pnl_rfs:{panel_id}:0", style="primary")],
            [InlineKeyboardButton("🔙 Back to Panels", callback_data="panels", style="danger")]
        ])
        await edit_card(bot, chat_id, mid, html_str, kb)
        return

    # User's allotted devices check
    user_bound_ids = set()
    is_unlimited = False
    if uid:
        if uid in OWNER_IDS:
            is_unlimited = True
        else:
            u = await get_user(uid) or {}
            if u.get("is_admin") or user_has_vip(u):
                is_unlimited = True
            else:
                key = await get_active_key(uid)
                if key:
                    if is_key_unlimited(key):
                        is_unlimited = True
                    else:
                        bound_rows = await Supa.select("key_devices", {"select": "device_id", "key_code": f"eq.{key['key_code']}"})
                        user_bound_ids = {b["device_id"] for b in bound_rows}

    # Batch pagination: 5 devices per batch
    total_active = len(active_all)
    page_size = 5
    total_pages = max(1, (total_active + page_size - 1) // page_size)
    curr_page = max(0, page) % total_pages
    start = curr_page * page_size
    batch_5 = active_all[start:start + page_size]
    next_page = (curr_page + 1) % total_pages

    kb_rows = []
    lines = []
    for idx, d in enumerate(batch_5, 1):
        num = d["numbers"][0] if d["numbers"] else ""
        net = f" ({d['network']})" if d.get("network") else ""
        is_allotted = "" if is_unlimited else (" [Allotted 🔑]" if d["id"] in user_bound_ids else "")
        if num:
            lines.append(f"{idx}. 🟢 <b>{escape(num)}</b>{escape(net)} · {escape(d['name'][:14])}{is_allotted}")
            lbl = f"🟢 {num}{net} · {d['name'][:8]}{is_allotted}"
        else:
            lines.append(f"{idx}. 🟢 <b>{escape(d['name'][:20])}</b>{escape(net)}{is_allotted}")
            lbl = f"🟢 {d['name'][:20]}{net}{is_allotted}"
        kb_rows.append([InlineKeyboardButton(lbl, callback_data=f"dev:{panel_id}:{curr_page}:{d['id']}", style="success")])

    # Dynamic refresh button shows next batch counter
    refresh_lbl = f"🔄 Refresh Numbers ({curr_page+1}/{total_pages})" if total_pages > 1 else "🔄 Refresh Numbers"
    kb_rows.append([
        InlineKeyboardButton(refresh_lbl, callback_data=f"pnl_rfs:{panel_id}:{next_page}", style="primary"),
        InlineKeyboardButton("🔙 Panels", callback_data="panels", style="danger")
    ])

    now_ist = (datetime.now(timezone.utc) + timedelta(hours=5, minutes=30)).strftime("%I:%M:%S %p")
    batch_info = f" · Batch {curr_page+1}/{total_pages}" if total_pages > 1 else ""
    banner_block = slideshow([BANNER_URL], "Active Numbers") if BANNER_URL else ""
    html_str = (banner_block
                + h2(f"🌐 {escape(panel['name'])} — Active Numbers")
                + quote(f"🟢 <b>Online Devices:</b> {total_active} Active Online{batch_info}\n"
                        f"🕒 <i>Updated: {now_ist} IST</i>\n"
                        f"⚡ <i>Tap any number/device below to view incoming live OTP/SMS</i>\n\n"
                        + "<br>".join(lines), cite="Live Panel")
                + quote_x("<i>Note: Only verified 100% active online devices are shown. Offline devices are strictly excluded. Tap 'Refresh Numbers' to rotate batch.</i>"))
    await edit_card(bot, chat_id, mid, html_str, InlineKeyboardMarkup(kb_rows))

async def render_device_sms(bot, chat_id, mid, panel_id, page, device_id, uid):
    ok, reason = await device_access(uid, panel_id, device_id)
    if not ok:
        await edit_card(bot, chat_id, mid, h2("🔒 Access Denied") + quote(escape(reason), cite="Device Gate"),
                        back_kb(f"pnl:{panel_id}:{page}", label="🔙 Back to Numbers", style="danger")); return
    panels = await Supa.select("panels", {"select": "*", "id": f"eq.{panel_id}", "is_active": "eq.true", "limit": "1"})
    if not panels:
        await edit_card(bot, chat_id, mid, h2("❌ Panel not found"), back_kb("home", style="danger")); return
    panel = panels[0]
    devs = await get_panel_devices(panel)
    match = [d for d in devs if d["id"] == device_id]
    if not match:
        await edit_card(bot, chat_id, mid, h2("❌ Device not found") + quote("Device list refresh karein.", cite="Cache"),
                        back_kb(f"pnl_rfs:{panel_id}:0", label="🔄 Refresh List", style="primary")); return
    device = match[0]

    # Ensure device numbers and network are fully resolved (Exact DHpannel logic)
    if not device.get("numbers") or not device.get("network"):
        cached = _device_meta_cache.get(device_id)
        if cached:
            if not device.get("numbers") and cached.get("numbers"):
                device["numbers"] = cached["numbers"]
            if not device.get("network") and cached.get("network"):
                device["network"] = cached["network"]

    # If still missing, enrich right now from latest 150 messages
    if not device.get("numbers") or not device.get("network"):
        try:
            s_sess = await fb_session()
            sms_path = device.get("sms_path") or f"messages/{device_id}"
            sms_url = f"{device['base_url']}/{sms_path}.json"
            params = {"orderBy": '"$key"', "limitToLast": "150"}
            async with s_sess.get(sms_url, params=params, timeout=aiohttp.ClientTimeout(total=4.0)) as r:
                if r.status == 200:
                    raw_msgs = await r.json(content_type=None)
                    phones, nets = dh_analyze_sms(raw_msgs)
                    if not device.get("numbers") and phones:
                        device["numbers"] = [phones[0]["number"]]
                    if not device.get("network") and nets:
                        device["network"] = nets[0]
                    if device.get("numbers") or device.get("network"):
                        _device_meta_cache[device_id] = {"numbers": device["numbers"], "network": device.get("network")}
        except Exception as e:
            log.debug("render_device_sms enrich err: %s", e)

    # Strictly limit to last 3 SMS for enhanced readability
    smss = await fetch_sms(device, limit=3)
    nums = ", ".join(device["numbers"]) if device.get("numbers") else f"Device ID: {device['id']}"
    net_str = f"   |   📶 <b>Carrier:</b> {escape(device['network'])}" if device.get("network") else ""
    head = (h2(f"🟢 {escape(device['name'])}")
            + quote(f"📱 <b>Phone Number:</b> <code>{escape(nums)}</code>{net_str}\n"
                    f"🔋 <b>Battery:</b> {device['battery']}%   |   📡 <b>Status:</b> 🟢 Live Online", cite="Device Monitor"))

    otp_btns = []
    if not smss:
        html_str = head + quote("📭 <b>Inbox Empty</b>\nService par number daalne ke baad neeche 🔄 <b>Refresh SMS</b> dabayein.", cite="Waiting for SMS")
    else:
        parts = [head, h3(f"📩 Last {len(smss)} Incoming SMS")]
        for idx, s in enumerate(smss, 1):
            body = (s.get("message") or s.get("body") or s.get("msg") or s.get("text") or "").strip()
            sender = s.get("sender") or s.get("number") or s.get("address") or "Unknown"
            dt_str = s.get("dateTime") or ""
            if not dt_str and s.get("timestamp"):
                try:
                    ts = int(s["timestamp"])
                    if ts > 1e11: ts /= 1000
                    dt_str = datetime.fromtimestamp(ts, tz=timezone.utc).strftime("%d %b %H:%M:%S UTC")
                except Exception:
                    dt_str = ""

            otp = extract_otp(body)
            card_lines = [
                f"<b>#{idx} 📨 From:</b> <code>{escape(sender)}</code>" + (f" · <i>{escape(dt_str)}</i>" if dt_str else "")
            ]
            if otp:
                card_lines.append(f"⚡ <b>OTP: <code>{escape(otp)}</code></b> <i>(Tap Copy below)</i>")
                if otp not in [b["otp"] for b in otp_btns]:
                    otp_btns.append({"otp": otp, "sender": sender})
            
            clean_body = escape(body[:280])
            card_lines.append(f"💬 {clean_body}")
            parts.append(quote("<br>".join(card_lines), cite=f"SMS #{idx}"))
        html_str = "".join(parts)

    kb_rows = []
    # 1-Tap Copy OTP button in vibrant green!
    for b in otp_btns[:2]:
        kb_rows.append([InlineKeyboardButton(f"📋 Copy OTP: {b['otp']} ({b['sender'][:8]})", callback_data=f"cp:{b['otp']}", style="success")])

    kb_rows.append([
        InlineKeyboardButton("🔄 Refresh SMS", callback_data=f"rfs:{panel_id}:{page}:{device_id}", style="primary"),
        InlineKeyboardButton("🔙 Back to Numbers", callback_data=f"pnl:{panel_id}:{page}", style="danger")
    ])
    await edit_card(bot, chat_id, mid, html_str, InlineKeyboardMarkup(kb_rows))

# ─── Admin Section: Home & Stats ───────────────────────────────
async def render_admin_home(bot, chat_id, mid):
    users = await Supa.select("users", {"select": "user_id,created_at,last_seen"})
    keys = await Supa.select("keys", {"select": "id,is_active,is_blocked"})
    panels = await Supa.select("panels", {"select": "id,is_active"})
    chans = await Supa.select("channels", {"select": "id,is_mandatory"})
    refs = await Supa.select("referrals", {"select": "id,rewarded"})
    
    total_u = len(users)
    active_k = sum(1 for k in keys if k.get("is_active") and not k.get("is_blocked"))
    active_p = sum(1 for p in panels if p.get("is_active"))
    m_chans = sum(1 for c in chans if c.get("is_mandatory"))
    rewarded_r = sum(1 for r in refs if r.get("rewarded"))

    max_u = await get_setting("max_users", "2000")
    m_mode = await get_setting("maintenance_mode", "off")

    html_str = h2("⚙️ Owner & Admin Panel") + quote(
        f"👥 <b>Users:</b> {total_u} / {max_u}\n"
        f"🔑 <b>Keys:</b> {len(keys)} ({active_k} active)\n"
        f"🌐 <b>Panels:</b> {len(panels)} ({active_p} active)\n"
        f"📢 <b>Channels:</b> {len(chans)} ({m_chans} gate)\n"
        f"🎁 <b>Referrals:</b> {len(refs)} ({rewarded_r} rewarded)\n"
        f"🛠 <b>Maintenance:</b> <code>{m_mode.upper()}</code>",
        cite="Control Center")
    await edit_card(bot, chat_id, mid, html_str, admin_home_kb())

# ─── Admin Section: Key Management ─────────────────────────────
async def render_admin_keys(bot, chat_id, mid, page):
    rows = await Supa.select("keys", {"select": "*", "order": "id.desc", "limit": "8", "offset": str(page*8)})
    if not rows:
        html_str = h2("🔑 Keys") + quote("Koi keys nahi hain. Nayi key generate karein.", cite="Keys")
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("➕ Generate Key", callback_data="adm:genkey")],
                                   [InlineKeyboardButton("🔙 Admin", callback_data="adm:home")]])
        await edit_card(bot, chat_id, mid, html_str, kb); return
    lines, kb = [], []
    for k in rows:
        exp = parse_iso(k.get("expires_at"))
        exp_s = exp.strftime("%d %b %y") if exp else "Never"
        stat = "🔴" if k.get("is_blocked") else ("🟢" if k.get("is_active") else "⚪")
        bound = f"👤{k['bound_user_id']}" if k.get("bound_user_id") else "▫️Unbound"
        dl_s = "♾ unlim" if is_key_unlimited(k) else f"{k.get('device_limit',1)} dev"
        lines.append(f"{stat} <code>{escape(k['key_code'])}</code> ({dl_s}) · {exp_s}")
        kb.append([InlineKeyboardButton(f"{stat} {k['key_code']} [{bound[:12]}]", callback_data=f"adm:key:{k['id']}")])
    
    nav = []
    if page > 0: nav.append(InlineKeyboardButton("⬅️ Prev", callback_data=f"adm:keys:{page-1}", style="primary"))
    nav.append(InlineKeyboardButton("➕ Generate Key", callback_data="adm:genkey", style="success"))
    nav.append(InlineKeyboardButton("➡️ Next", callback_data=f"adm:keys:{page+1}", style="primary"))
    kb.append(nav)
    kb.append([InlineKeyboardButton("🔍 Search Key", callback_data="adm:key_search"),
               InlineKeyboardButton("🔙 Admin", callback_data="adm:home", style="danger")])
    html_str = h2(f"🔑 Keys · page {page+1}") + quote("<br>".join(lines), cite="Admin")
    await edit_card(bot, chat_id, mid, html_str, InlineKeyboardMarkup(kb))

async def render_admin_key_detail(bot, chat_id, mid, key_id):
    rows = await Supa.select("keys", {"select": "*", "id": f"eq.{key_id}", "limit": "1"})
    if not rows:
        await edit_card(bot, chat_id, mid, h2("Key not found"), back_kb("adm:keys:0", style="danger")); return
    k = rows[0]
    bound = await Supa.select("key_devices", {"select": "device_id,bound_at", "key_code": f"eq.{k['key_code']}"})
    exp = parse_iso(k.get("expires_at"))
    now = datetime.now(timezone.utc)
    is_exp = exp and exp <= now
    status_str = "BLOCKED 🔴" if k.get("is_blocked") else ("EXPIRED ⏳" if is_exp else ("ACTIVE 🟢" if k.get("is_active") else "DISABLED ⚪"))

    dev_lines = [f"• <code>{b['device_id'][:12]}</code>" for b in bound[:4]]
    devs_text = ("\n" + "\n".join(dev_lines)) if dev_lines else " None"
    dl_str = "♾ Unlimited" if is_key_unlimited(k) else str(k.get('device_limit', 1))
    bound_str = "♾ Unlimited (Any Number)" if is_key_unlimited(k) else f"{len(bound)}/{k.get('device_limit', 1)}"

    html_str = (
        h2("🔑 Key Detail")
        + quote(f"Code: <code>{escape(k['key_code'])}</code>\n"
                f"Status: <b>{status_str}</b>\n"
                f"Device Limit: <b>{dl_str}</b>\n"
                f"Devices Bound: <b>{bound_str}</b>{devs_text}\n"
                f"Expires: <b>{exp.strftime('%d %b %Y %H:%M') if exp else 'Never'}</b>\n"
                f"Bound User: <code>{k.get('bound_user_id') or 'None'}</code>\n"
                f"Notes: {escape(k.get('notes') or '—')}",
                cite="Key Management")
    )
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("🔄 Toggle Active", callback_data=f"adm:key_toggle:{key_id}", style="primary"),
         InlineKeyboardButton("🚫 " + ("Unblock" if k.get("is_blocked") else "Block"), callback_data=f"adm:key_block:{key_id}", style="danger")],
        [InlineKeyboardButton("📱 Set Device Limit", callback_data=f"adm:key_devlimit:{key_id}", style="primary"),
         InlineKeyboardButton("⏳ Extend Validity", callback_data=f"adm:key_extend:{key_id}", style="success")],
        [InlineKeyboardButton("👤 Assign to User", callback_data=f"adm:key_assign:{key_id}", style="primary"),
         InlineKeyboardButton("♻️ Reset Devices", callback_data=f"adm:key_reset:{key_id}", style="danger")],
        [InlineKeyboardButton("🗑 Delete Key", callback_data=f"adm:key_del:{key_id}", style="danger"),
         InlineKeyboardButton("🔙 Keys", callback_data="adm:keys:0", style="primary")]
    ])
    await edit_card(bot, chat_id, mid, html_str, kb)

# ─── Admin Section: Referral Management ────────────────────────
async def render_admin_referrals(bot, chat_id, mid, page=0):
    all_refs = await Supa.select("referrals", {"select": "*", "order": "id.desc"})
    users = await Supa.select("users", {"select": "user_id,first_name,username,referral_count",
                                        "referral_count": "gt.0",
                                        "order": "referral_count.desc", "limit": "10"})
    
    total_refs = len(all_refs)
    rewarded = sum(1 for r in all_refs if r.get("rewarded"))
    pending = total_refs - rewarded
    
    prog_status = await get_setting("referral_enabled", "on")
    threshold = await get_setting("referral_threshold", "5")
    reward_days = await get_setting("referral_reward_days", "3")
    reward_type = await get_setting("referral_reward_type", "vip")
    reward_dl = int(await get_setting("referral_reward_dev_limit", "0"))
    ref_dl_str = "♾ Unlimited" if reward_dl == 0 else f"{reward_dl} Device{'s' if reward_dl > 1 else ''}"

    top_lines = []
    if users:
        for idx, u in enumerate(users[:6], 1):
            name = escape(u.get("first_name") or f"User {u['user_id']}")
            top_lines.append(f"{idx}. <b>{name}</b> (<code>{u['user_id']}</code>) — <b>{u.get('referral_count',0)}</b> refs")
    else:
        top_lines = ["<i>Koi referrers abhi nahi hain.</i>"]

    html_str = (
        h2("🎁 Referral Management")
        + quote(f"Status: <b>{'🟢 ENABLED' if prog_status == 'on' else '🔴 DISABLED'}</b>\n"
                f"Total Referrals: <b>{total_refs}</b> (Rewarded: {rewarded}, Pending: {pending})\n"
                f"Threshold: <b>{threshold} users</b>\n"
                f"Reward Mode: <b>{'💎 VIP Days' if reward_type == 'vip' else '🔑 Free Key'}</b>\n"
                f"Reward Amount: <b>{reward_days} days</b>\n"
                f"Key Device Limit: <b>{ref_dl_str}</b>", cite="Config")
        + h3("🏆 Top Referrers")
        + quote("<br>".join(top_lines), cite="Leaderboard")
    )
    
    mode_btn_text = "Switch to Key 🔑" if reward_type == "vip" else "Switch to VIP 💎"
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("🔄 " + ("Disable Program" if prog_status == "on" else "Enable Program"),
                              callback_data="adm:ref_toggle", style="primary"),
         InlineKeyboardButton(mode_btn_text, callback_data="adm:ref_mode_toggle", style="success")],
        [InlineKeyboardButton("🎯 Set Threshold", callback_data="adm:ref_set_thresh", style="primary"),
         InlineKeyboardButton("⏳ Set Reward Days", callback_data="adm:ref_set_days", style="primary")],
        [InlineKeyboardButton("📱 Set Key Device Limit", callback_data="adm:ref_set_dl", style="primary"),
         InlineKeyboardButton("📜 Recent Logs", callback_data="adm:ref_logs:0")],
        [InlineKeyboardButton("🔙 Admin", callback_data="adm:home", style="danger")]
    ])
    await edit_card(bot, chat_id, mid, html_str, kb)

# ─── Admin Section: Panels Management ──────────────────────────
async def render_admin_panels(bot, chat_id, mid):
    rows = await Supa.select("panels", {"select": "*", "order": "id.asc"})
    lines, kb = [], []
    for p in rows:
        st = "🟢" if p.get("is_active") else "🔴"
        lines.append(f"{st} <b>{escape(p['name'])}</b>")
        kb.append([InlineKeyboardButton(f"{st} {p['name']}", callback_data=f"adm:panel_view:{p['id']}", style="primary")])
    if not lines: lines = ["<i>Koi panel add nahi hai.</i>"]
    kb.append([InlineKeyboardButton("➕ Add New Panel", callback_data="adm:panel_add", style="success")])
    kb.append([InlineKeyboardButton("🔙 Admin", callback_data="adm:home", style="danger")])
    html_str = h2("🌐 Panels Management") + quote("<br>".join(lines), cite="Firebase Targets")
    await edit_card(bot, chat_id, mid, html_str, InlineKeyboardMarkup(kb))

async def render_admin_panel_detail(bot, chat_id, mid, panel_id):
    rows = await Supa.select("panels", {"select": "*", "id": f"eq.{panel_id}", "limit": "1"})
    if not rows:
        await edit_card(bot, chat_id, mid, h2("Panel not found"), back_kb("adm:panels", style="danger")); return
    p = rows[0]
    st = "🟢 Active" if p.get("is_active") else "🔴 Disabled"
    html_str = (h2(f"🌐 Panel: {escape(p['name'])}")
                + quote(f"Name: <b>{escape(p['name'])}</b>\n"
                        f"Status: <b>{st}</b>\n"
                        f"URL:\n<code>{escape(p['firebase_url'])}</code>", cite="Firebase Config"))
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("⚡ Test Connection", callback_data=f"adm:panel_test:{panel_id}", style="success"),
         InlineKeyboardButton("🔄 Toggle Active", callback_data=f"adm:panel_toggle:{panel_id}", style="primary")],
        [InlineKeyboardButton("🗑 Delete Panel", callback_data=f"adm:panel_del:{panel_id}", style="danger"),
         InlineKeyboardButton("🔙 Panels", callback_data="adm:panels", style="danger")]
    ])
    await edit_card(bot, chat_id, mid, html_str, kb)

# ─── Admin Section: Channels Management ────────────────────────
async def render_admin_channels(bot, chat_id, mid):
    rows = await Supa.select("channels", {"select": "*", "order": "sort_order.asc"})
    lines, kb = [], []
    for c in rows:
        st = "🟢" if c.get("is_active") else "🔴"
        m = "⭐ Mandatory" if c.get("is_mandatory") else "▫️ Optional"
        title = escape(c.get("title") or c["channel_id"])
        lines.append(f"{st} <b>{title}</b> ({m})")
        kb.append([InlineKeyboardButton(f"{st} {title[:20]}", callback_data=f"adm:chan_view:{c['id']}", style="primary")])
    if not lines: lines = ["<i>Koi channel add nahi hai.</i>"]
    kb.append([InlineKeyboardButton("➕ Add Channel", callback_data="adm:chan_add", style="success")])
    kb.append([InlineKeyboardButton("🔙 Admin", callback_data="adm:home", style="danger")])
    html_str = h2("📢 Telegram Channels") + quote("<br>".join(lines), cite="Gate & Links")
    await edit_card(bot, chat_id, mid, html_str, InlineKeyboardMarkup(kb))

async def render_admin_chan_detail(bot, chat_id, mid, cid):
    rows = await Supa.select("channels", {"select": "*", "id": f"eq.{cid}", "limit": "1"})
    if not rows:
        await edit_card(bot, chat_id, mid, h2("Channel not found"), back_kb("adm:channels", style="danger")); return
    c = rows[0]
    st = "🟢 Active" if c.get("is_active") else "🔴 Disabled"
    mand = "⭐ Mandatory" if c.get("is_mandatory") else "▫️ Optional"
    ver = "✅ Enabled" if c.get("verify_enabled") else "❌ Disabled"
    html_str = (h2(f"📢 {escape(c.get('title') or c['channel_id'])}")
                + quote(f"Handle/ID: <code>{escape(c['channel_id'])}</code>\n"
                        f"Link: {escape(c['link'])}\n"
                        f"Status: <b>{st}</b>\n"
                        f"Gate Requirement: <b>{mand}</b>\n"
                        f"Membership Verification: <b>{ver}</b>", cite="Channel Config"))
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("⭐ Toggle Mandatory", callback_data=f"adm:chan_mand:{cid}", style="primary"),
         InlineKeyboardButton("✅ Toggle Verify", callback_data=f"adm:chan_ver:{cid}", style="success")],
        [InlineKeyboardButton("🔄 Toggle Active", callback_data=f"adm:chan_toggle:{cid}", style="primary"),
         InlineKeyboardButton("🗑 Delete Channel", callback_data=f"adm:chan_del:{cid}", style="danger")],
        [InlineKeyboardButton("🔙 Channels", callback_data="adm:channels", style="danger")]
    ])
    await edit_card(bot, chat_id, mid, html_str, kb)

# ─── Admin Section: Users Management ───────────────────────────
async def render_admin_users(bot, chat_id, mid, page):
    rows = await Supa.select("users", {"select": "*", "order": "user_id.desc", "limit": "8", "offset": str(page*8)})
    lines, kb = [], []
    for u in rows:
        vip = "💎" if user_has_vip(u) else "▫️"
        blk = "🚫" if u.get("is_blocked") else ""
        adm = "👑" if u.get("is_admin") else ""
        name = escape(u.get("first_name") or str(u["user_id"]))
        lines.append(f"{adm}{vip}{blk} <code>{u['user_id']}</code> · {name}")
        kb.append([InlineKeyboardButton(f"{adm}{vip} {name[:14]} ({u['user_id']})", callback_data=f"adm:user:{u['user_id']}", style="primary")])
    if not lines: lines = ["<i>Koi user nahi.</i>"]
    nav = []
    if page > 0: nav.append(InlineKeyboardButton("⬅️ Prev", callback_data=f"adm:users:{page-1}", style="primary"))
    nav.append(InlineKeyboardButton("🔍 Search User", callback_data="adm:user_search"))
    nav.append(InlineKeyboardButton("➡️ Next", callback_data=f"adm:users:{page+1}", style="primary"))
    kb.append(nav)
    kb.append([InlineKeyboardButton("🔙 Admin", callback_data="adm:home", style="danger")])
    html_str = h2(f"👥 Users · page {page+1}") + quote("<br>".join(lines), cite="User Directory")
    await edit_card(bot, chat_id, mid, html_str, InlineKeyboardMarkup(kb))

async def render_admin_user(bot, chat_id, mid, uid):
    u = await get_user(uid)
    if not u:
        await edit_card(bot, chat_id, mid, h2("User not found"), back_kb("adm:users:0", style="danger")); return
    k = await get_active_key(uid)
    exp = parse_iso(u.get("access_until"))
    role = "👑 Owner" if uid in OWNER_IDS else ("👑 Admin" if u.get("is_admin") else "👤 User")
    
    bound_devs = []
    if k:
        bound_devs = await Supa.select("key_devices", {"select": "device_id", "key_code": f"eq.{k['key_code']}"})

    html_str = h2(f"👤 User {uid}") + quote(
        f"Role: <b>{role}</b>\n"
        f"Name: {escape(u.get('first_name') or '')}\n"
        f"Username: @{escape(u.get('username') or 'none')}\n"
        f"Referred by: <code>{u.get('referred_by') or 'None'}</code>\n"
        f"Referral Count: <b>{u.get('referral_count',0)}</b>\n"
        f"VIP Access: <b>{exp.strftime('%d %b %Y %H:%M') if exp else 'No'}</b>\n"
        f"Blocked: <b>{u.get('is_blocked')}</b>\n"
        f"Active Key: <code>{k['key_code'] if k else 'None'}</code>\n"
        f"Devices: <b>{len(bound_devs)}/{k.get('device_limit',1) if k else 0}</b>",
        cite="User Profile")
    
    kb_rows = [
        [InlineKeyboardButton("🚫 " + ("Unblock" if u.get('is_blocked') else "Block"), callback_data=f"adm:user_block:{uid}", style="danger"),
         InlineKeyboardButton("💎 +7d VIP", callback_data=f"adm:user_vip:{uid}:7", style="success")],
        [InlineKeyboardButton("💎 +30d VIP", callback_data=f"adm:user_vip:{uid}:30", style="success"),
         InlineKeyboardButton("❌ Clear VIP", callback_data=f"adm:user_vip:{uid}:0", style="danger")],
        [InlineKeyboardButton("🎁 Reset Referrals", callback_data=f"adm:user_reset_ref:{uid}", style="danger"),
         InlineKeyboardButton("♻️ Reset Devices", callback_data=f"adm:user_reset_dev:{uid}", style="danger")]
    ]
    if uid not in OWNER_IDS:
        admin_lbl = "👑 Demote Admin" if u.get("is_admin") else "👑 Make Admin"
        kb_rows.append([InlineKeyboardButton(admin_lbl, callback_data=f"adm:user_admin:{uid}", style="primary"),
                        InlineKeyboardButton("🗑 Delete User", callback_data=f"adm:user_del:{uid}", style="danger")])
    kb_rows.append([InlineKeyboardButton("🔙 Users", callback_data="adm:users:0", style="primary")])
    await edit_card(bot, chat_id, mid, html_str, InlineKeyboardMarkup(kb_rows))

# ─── Admin Section: Settings & Capacity ────────────────────────
async def render_admin_settings(bot, chat_id, mid):
    keys = ["maintenance_mode", "channel_gate_enabled", "referral_enabled",
            "referral_threshold", "referral_reward_days", "referral_reward_type",
            "max_users", "welcome_text", "channel_link"]
    rows = await Supa.select("settings", {"select": "*", "key": f"in.({','.join(keys)})"})
    s_map = {r["key"]: r["value"] for r in rows}

    lines = [
        f"• <b>maintenance_mode:</b> <code>{s_map.get('maintenance_mode','off')}</code>",
        f"• <b>channel_gate_enabled:</b> <code>{s_map.get('channel_gate_enabled','on')}</code>",
        f"• <b>referral_enabled:</b> <code>{s_map.get('referral_enabled','on')}</code>",
        f"• <b>referral_threshold:</b> <code>{s_map.get('referral_threshold','5')}</code>",
        f"• <b>referral_reward_type:</b> <code>{s_map.get('referral_reward_type','vip')}</code>",
        f"• <b>max_users (Capacity):</b> <code>{s_map.get('max_users','2000')}</code>",
        f"• <b>welcome_text:</b> {escape(s_map.get('welcome_text','Welcome')[:40])}...",
    ]
    html_str = h2("⚙️ Global Settings") + quote("<br>".join(lines), cite="Configuration")
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("🔧 Maintenance Mode", callback_data="adm:set_toggle:maintenance_mode", style="primary"),
         InlineKeyboardButton("📢 Channel Gate", callback_data="adm:set_toggle:channel_gate_enabled", style="primary")],
        [InlineKeyboardButton("👥 User Capacity Limit", callback_data="adm:set_max_users", style="primary"),
         InlineKeyboardButton("✍️ Edit Welcome Msg", callback_data="adm:set_welcome", style="primary")],
        [InlineKeyboardButton("🔙 Admin", callback_data="adm:home", style="danger")]
    ])
    await edit_card(bot, chat_id, mid, html_str, kb)

# ─── Admin Section: System & Backup ────────────────────────────
async def render_admin_system(bot, chat_id, mid):
    users = await Supa.select("users", {"select": "user_id"})
    keys = await Supa.select("keys", {"select": "id"})
    panels = await Supa.select("panels", {"select": "id"})
    chans = await Supa.select("channels", {"select": "id"})
    refs = await Supa.select("referrals", {"select": "id"})
    logs = await Supa.select("audit_log", {"select": "id"})
    
    html_str = (
        h2("📊 System Status & Backup")
        + quote(f"Database: <b>Supabase PostgreSQL</b>\n"
                f"Registered Users: <b>{len(users)}</b>\n"
                f"Total Keys: <b>{len(keys)}</b>\n"
                f"Active Panels: <b>{len(panels)}</b>\n"
                f"Active Channels: <b>{len(chans)}</b>\n"
                f"Referrals Recorded: <b>{len(refs)}</b>\n"
                f"Audit Log Entries: <b>{len(logs)}</b>", cite="Database Health")
        + quote_x("<i>Backup file export karke local PC par save kar sakte hain. Isme saare users, keys, panels aur settings shamil hain.</i>")
    )
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("💾 Export Complete Backup (JSON)", callback_data="adm:export_backup", style="success")],
        [InlineKeyboardButton("📜 View Recent Audit Logs", callback_data="adm:audit_logs", style="primary")],
        [InlineKeyboardButton("🔙 Admin", callback_data="adm:home", style="danger")]
    ])
    await edit_card(bot, chat_id, mid, html_str, kb)

# ─── Send Channel Gate & Promos ────────────────────────────────
async def send_channel_gate(bot, chat_id, missing):
    btns = [{"type": "url", "url": ch["link"], "style": "primary",
             "text": f"Join {ch.get('title') or ch['channel_id']}"} for ch in missing]
    btns.append({"type": "callback_data", "data": "verify_channels",
                 "style": "success", "text": "✅ Verify"})
    html_str = (h2("📢 Join Required")
                + quote("Sabhi channels join karke ✅ Verify dabayein.", cite="Access Control")
                + buttons_row(btns))
    fb_kb = InlineKeyboardMarkup(
        [[InlineKeyboardButton(f"📢 {ch.get('title') or 'Join Channel'}", url=ch["link"], style="primary")] for ch in missing]
        + [[InlineKeyboardButton("✅ I Have Joined (Verify)", callback_data="verify_channels", style="success")]])
    await send_card(bot, chat_id, html_str, fb_kb,
                    fallback="📢 <b>Join required</b>\nPlease join channels, then verify.")

async def send_promos(bot, uid):
    try:
        promos = await Supa.select("promotions", {"select": "*", "is_active": "eq.true",
                                                  "show_after_verify": "eq.true",
                                                  "order": "sort_order.asc", "limit": "3"})
        for p in promos:
            imgs = [p["image_url"]] if p.get("image_url") else []
            html_str = h2("📣 Promo")
            if imgs: html_str += slideshow(imgs, (p["text"] or "")[:80])
            html_str += quote(escape(p["text"]), cite="Announcement")
            if p.get("button_url"):
                html_str += buttons_row([{"type": "url", "url": p["button_url"],
                                          "style": "primary",
                                          "text": p.get("button_text") or "Open"}])
            await send_card(bot, uid, html_str)
    except Exception as e:
        log.debug("promos err: %s", e)

# ─── Commands ─────────────────────────────────────────────────
async def cmd_id(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await update.message.reply_text(f"🆔 Your Telegram ID: <code>{update.effective_user.id}</code>", parse_mode="HTML")

async def cmd_cancel(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data.pop("state", None)
    uid = update.effective_user.id
    is_adm = await is_admin_or_owner(uid)
    await update.message.reply_text("Action cancelled.", reply_markup=ReplyKeyboardRemove())
    await send_card(ctx.bot, uid, h2("🏠 Main Menu"), home_inline_kb(uid, is_adm))

async def cmd_help(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    uid = update.effective_user.id
    is_adm = await is_admin_or_owner(uid)
    text = (h2("ℹ️ Help & Commands")
            + quote("/start — Open main menu\n"
                    "/setkey YOUR-KEY — Activate your access key\n"
                    "/id — View your Telegram ID\n"
                    "/help — View this help message\n"
                    "/cancel — Cancel ongoing input", cite="User Commands"))
    if is_adm:
        text += quote("/admin — Open Admin & Owner Dashboard\n"
                      "/finduser ID — Search user by ID\n"
                      "/findkey CODE — Search key by Code", cite="Admin Commands")
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("📱 Live Devices", callback_data="user:devices", style="success"),
         InlineKeyboardButton("🔑 My Key", callback_data="user:mykey", style="primary")],
        [InlineKeyboardButton("🔙 Back to Home", callback_data="home", style="danger")]
    ])
    await send_card(ctx.bot, uid, text, kb)

async def cmd_setkey(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not update.effective_user or not update.message: return
    uid = update.effective_user.id
    if not cooldown(uid, 0.4):
        await update.message.reply_text("⏳ Please slow down…"); return
    async with get_user_lock(uid):
        args = ctx.args or []
        if not args:
            await update.message.reply_text("Usage: <code>/setkey YOUR-KEY-CODE</code>", parse_mode="HTML"); return
        code = Sanitize.key_code(args[0])
        if not code:
            await update.message.reply_text("❌ Invalid key format. Key alphanumeric honi chahiye (e.g. <code>OTP-ABCD1234EFGH</code>).", parse_mode="HTML"); return
        status, key = await bind_key(uid, code)
        if status == "ok" and key:
            await audit(uid, "key_bind", code)
            exp = parse_iso(key.get("expires_at"))
            dl_str = "♾ Unlimited Devices" if is_key_unlimited(key) else f"{key.get('device_limit',1)} devices"
            html_str = (h2("✅ Key Activated Successfully!")
                        + quote(f"🔑 Key: <code>{escape(code)}</code>\n"
                                f"📱 Device limit: <b>{dl_str}</b>\n"
                                f"⏳ Expires: <b>{exp.strftime('%d %b %Y') if exp else 'Never (Lifetime)'}</b>", cite="Access Granted"))
            kb = InlineKeyboardMarkup([
                [InlineKeyboardButton("📱 Access Live Devices", callback_data="user:devices", style="success")],
                [InlineKeyboardButton("🏠 Main Menu", callback_data="home", style="primary")]
            ])
            await send_card(ctx.bot, uid, html_str, kb)
        elif status == "taken":
            await update.message.reply_text("❌ Ye key pehle se kisi aur user ke paas bound hai."); return
        elif status == "expired":
            await update.message.reply_text("❌ Ye key expire ho chuki hai."); return
        elif status == "blocked":
            await update.message.reply_text("❌ Ye key block kar di gayi hai."); return
        else:
            await update.message.reply_text("❌ Invalid key code. Sahi key enter karein."); return

async def cmd_admin(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not update.effective_user or not update.message: return
    uid = update.effective_user.id
    if not await is_admin_or_owner(uid):
        await update.message.reply_text("🚫 Not authorized."); return
    msg = await update.message.reply_text("⚙️ Loading Admin Dashboard…")
    await render_admin_home(ctx.bot, msg.chat_id, msg.message_id)

async def cmd_finduser(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not update.effective_user or not update.message: return
    uid = update.effective_user.id
    if not await is_admin_or_owner(uid): return
    args = ctx.args or []
    if not args:
        await update.message.reply_text("Usage: <code>/finduser USER_ID_OR_USERNAME</code>", parse_mode="HTML"); return
    raw = Sanitize.clean_text(args[0], 64).lstrip("@")
    target_uid = None
    if raw.isdigit():
        target_uid = Sanitize.user_id(raw)
    else:
        rows = await Supa.select("users", {"select": "user_id", "username": f"ilike.{raw}", "limit": "1"})
        if rows: target_uid = rows[0]["user_id"]
    if not target_uid:
        await update.message.reply_text("❌ User not found."); return
    msg = await update.message.reply_text("Loading user…")
    await render_admin_user(ctx.bot, msg.chat_id, msg.message_id, target_uid)

async def cmd_findkey(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not update.effective_user or not update.message: return
    uid = update.effective_user.id
    if not await is_admin_or_owner(uid): return
    args = ctx.args or []
    if not args:
        await update.message.reply_text("Usage: <code>/findkey KEY_CODE</code>", parse_mode="HTML"); return
    code = Sanitize.key_code(args[0])
    if not code:
        await update.message.reply_text("❌ Invalid key format.", parse_mode="HTML"); return
    rows = await Supa.select("keys", {"select": "id", "key_code": f"ilike.%{code}%", "limit": "1"})
    if not rows:
        await update.message.reply_text("❌ Key not found."); return
    msg = await update.message.reply_text("Loading key…")
    await render_admin_key_detail(ctx.bot, msg.chat_id, msg.message_id, rows[0]["id"])

async def cmd_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    tg = update.effective_user
    if not tg or not update.message: return
    if not cooldown(tg.id, 0.4): return
    async with get_user_lock(tg.id):
        args = ctx.args or []
        referred_by = None
        if args:
            rid = Sanitize.user_id(args[0])
            if rid and rid != tg.id:
                referred_by = rid

        if (await get_setting("maintenance_mode", "off")) == "on" and not await is_admin_or_owner(tg.id):
            html_str = h2("🛠 Under Maintenance") + quote("Bot abhi maintenance par hai. Thodi der baad try karein.", cite="Admin")
            await send_card(ctx.bot, tg.id, html_str); return

        u, is_new = await ensure_user(tg, referred_by)
        if u is None:
            html_str = h2("🛑 User Limit Reached") + quote("Bot ki maximum capacity reach ho gayi hai. Admin se contact karein.", cite="Capacity")
            await send_card(ctx.bot, tg.id, html_str); return
        if u.get("is_blocked"):
            await update.message.reply_text("🚫 Aapka account block kar diya gaya hai."); return

        # Check channels requirement
        missing = await missing_channels(ctx.bot, tg.id)
        if missing:
            await send_channel_gate(ctx.bot, tg.id, missing); return

        # If new user and channel gate passed (or not enabled), credit referral immediately!
        if is_new and referred_by:
            await credit_referral_reward(ctx.bot, tg.id)

        welcome = await get_setting("welcome_text", "Welcome to the OTP Panel Bot")
        is_adm = await is_admin_or_owner(tg.id)
        banner_block = slideshow([BANNER_URL], "OTP Panel Bot") if BANNER_URL else ""
        html_str = (banner_block
                    + h2(f"👋 {escape(welcome)}")
                    + quote("Neeche diye button se options access karein.\n"
                            "🔑 Key activate karne ke liye: <code>/setkey YOUR-KEY</code>", cite="Main Menu")
                    + quote_x("📱 <b>Devices</b> → OTP & Live SMS dekhein\n"
                              "🔑 <b>My Key</b> → Active key status check karein\n"
                              "👥 <b>Referral</b> → Dosto ko invite karke Free VIP/Key paayein"))

        inline_rows = [
            [InlineKeyboardButton("📱 LIVE DEVICES", callback_data="user:devices", style="success"),
             InlineKeyboardButton("🔑 MY KEY", callback_data="user:mykey", style="primary")],
            [InlineKeyboardButton("👥 REFER & EARN", callback_data="user:referral", style="primary"),
             InlineKeyboardButton("ℹ️ HELP & GUIDE", callback_data="user:help", style="primary")]
        ]
        if is_adm:
            inline_rows.append([InlineKeyboardButton("⚙️ ADMIN CONTROL PANEL", callback_data="adm:home", style="primary")])

        await send_card(ctx.bot, tg.id, html_str, InlineKeyboardMarkup(inline_rows))
        # Dismiss any stuck bottom reply keyboard drawer from previous sessions
        try:
            rm = await update.message.reply_text("⚡", reply_markup=ReplyKeyboardRemove())
            await rm.delete()
        except Exception:
            pass

# ─── Message handler ──────────────────────────────────────────
async def on_message(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not update.effective_user or not update.message: return
    uid = update.effective_user.id
    raw_text = (update.message.text or "").strip()
    if not raw_text or not cooldown(uid, 0.4): return
    text = Sanitize.clean_text(raw_text, 1000)

    async with get_user_lock(uid):
        state = ctx.user_data.get("state")
        if state and await is_admin_or_owner(uid):
            await handle_admin_state(update, ctx, state, text); return

        if text == "📱 Devices":
            ok, _ = await can_access(uid)
            if not ok:
                html_str = (h2("🔒 Access Restricted")
                            + quote("Aapke paas active key ya VIP membership nahi hai.\n\n"
                                    "• Key activate karein: <code>/setkey YOUR-KEY</code>\n"
                                    "• Ya dosto ko refer karke Free Key paayein!", cite="Access Gate"))
                kb = InlineKeyboardMarkup([
                    [InlineKeyboardButton("👥 Earn Free Key via Referral", callback_data="user:referral", style="success")],
                    [InlineKeyboardButton("🔙 Back to Menu", callback_data="home", style="danger")]
                ])
                await send_card(ctx.bot, uid, html_str, kb); return
            panels = await Supa.select("panels", {"select": "*", "is_active": "eq.true", "order": "id.asc"})
            if not panels:
                await send_card(ctx.bot, uid, h2("❌ No Panels") + quote("Koi active panel nahi mila. Admin se contact karein.", cite="Config"), back_kb("home", style="danger"))
                return
            if len(panels) == 1:
                msg = await update.message.reply_text("⚡ Loading active numbers…")
                await render_device_page(ctx.bot, msg.chat_id, mid=msg.message_id, panel_id=panels[0]["id"], page=0, uid=uid)
                return
            msg = await update.message.reply_text("⏳ Loading Panels…")
            await render_panels(ctx.bot, msg.chat_id, mid=msg.message_id, edit=True, q=msg); return

        if text == "🔑 My Key":
            key = await get_active_key(uid)
            banner_block = slideshow([BANNER_URL], "Access Key") if BANNER_URL else ""
            if key:
                bound = await Supa.select("key_devices", {"select": "device_id", "key_code": f"eq.{key['key_code']}"})
                exp = parse_iso(key.get("expires_at"))
                exp_str = exp.strftime("%d %b %Y") if exp else "Lifetime"
                dl_str = "♾ Unlimited" if is_key_unlimited(key) else str(key.get('device_limit', 1))
                bound_str = "♾ (All Numbers Unlocked)" if is_key_unlimited(key) else f"{len(bound)}/{key.get('device_limit', 1)}"
                html_str = (banner_block
                            + h2("🔑 Your Active Key")
                            + quote(f"Code: <code>{escape(key['key_code'])}</code>\n"
                                    f"Device Limit: <b>{dl_str}</b>\n"
                                    f"Bound Devices: <b>{bound_str}</b>\n"
                                    f"Expires: <b>{exp_str}</b>",
                                    cite="Subscription"))
            else:
                u = await get_user(uid)
                if user_has_vip(u):
                    exp = parse_iso(u.get("access_until"))
                    html_str = (banner_block
                                + h2("💎 VIP Member")
                                + quote(f"Aapke paas VIP access active hai.\n"
                                        f"Valid until: <b>{exp.strftime('%d %b %Y %H:%M') if exp else 'Active'}</b>", cite="Status"))
                else:
                    html_str = (banner_block
                                + h2("🔑 No Active Key")
                                + quote("Key activate karne ke liye use karein:\n<code>/setkey YOUR-KEY</code>", cite="Instructions"))
            kb = InlineKeyboardMarkup([
                [InlineKeyboardButton("👥 Earn Free Key via Referral", callback_data="user:referral", style="success")],
                [InlineKeyboardButton("🔙 Back to Menu", callback_data="home", style="danger")]
            ])
            await send_card(ctx.bot, uid, html_str, kb); return

        if text == "👥 Referral":
            u = await get_user(uid) or {}
            enabled = (await get_setting("referral_enabled", "on")) == "on"
            threshold = int(await get_setting("referral_threshold", "5"))
            reward_days = int(await get_setting("referral_reward_days", "3"))
            reward_type = await get_setting("referral_reward_type", "vip")
            me = await ctx.bot.get_me()
            link = f"https://t.me/{me.username}?start={uid}"
            reward_desc = f"{reward_days} din ka VIP Access" if reward_type == "vip" else f"Free Access Key ({reward_days} din)"
            if enabled:
                cur = u.get('referral_count', 0)
                rem = max(0, threshold - cur)
                share_url = f"https://t.me/share/url?url={link}&text=Join%20OTP%20Panel%20Bot"
                html_str = (h2("👥 Invite & Earn")
                            + quote(f"Har <b>{threshold} friends</b> ko invite karne par paayein:\n"
                                    f"🎁 <b>{reward_desc} bilkul FREE!</b>\n\n"
                                    f"📊 Aapka Current Count: <b>{cur} / {threshold}</b>\n"
                                    f"🎯 Agle reward ke liye: <b>{rem} invites</b> baaki hain.\n\n"
                                    f"🔗 <b>Aapka Referral Link:</b>\n"
                                    f"<code>{escape(link)}</code>", cite="Referral Program"))
                kb = InlineKeyboardMarkup([
                    [InlineKeyboardButton("🚀 Share Referral Link", url=share_url, style="success")],
                    [InlineKeyboardButton("🔙 Back to Menu", callback_data="home", style="danger")]
                ])
                await send_card(ctx.bot, uid, html_str, kb)
            else:
                html_str = h2("👥 Referral") + quote("Referral program abhi temporarily off hai.", cite="Notice")
                await send_card(ctx.bot, uid, html_str, back_kb("home", style="danger"))
            return

        if text == "ℹ️ Help":
            await cmd_help(update, ctx); return

        if text == "⚙️ Admin Panel" and await is_admin_or_owner(uid):
            msg = await update.message.reply_text("⚙️ Loading Admin Dashboard…")
            await render_admin_home(ctx.bot, msg.chat_id, msg.message_id); return

# ─── Callback dispatcher ─────────────────────────────────────
async def on_callback(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not q: return
    data = q.data or ""
    uid = q.from_user.id if q.from_user else 0
    if not uid: return
    chat_id = q.message.chat_id if q.message else uid
    mid = q.message.message_id if q.message else 0

    if data == "noop":
        try: await q.answer()
        except Exception: pass
        return

    if data.startswith("cp:"):
        code_str = Sanitize.clean_text(data[3:], 32)
        try: await q.answer(f"Copied: {code_str}", show_alert=True)
        except Exception: pass
        return

    # Trigger-tap and flood defense (before hitting DB/locks)
    if not cooldown(uid, 0.35):
        try: await q.answer("⏳ Please slow down…", show_alert=False)
        except Exception: pass
        return

    try:
        async with get_user_lock(uid):
            # Channel verification callback
            if data == "verify_channels":
                missing = await missing_channels(ctx.bot, uid)
                if missing:
                    await q.answer("❌ Aapne sabhi channels join nahi kiye.", show_alert=True); return
                await q.answer("✅ Verification Successful!")
                await credit_referral_reward(ctx.bot, uid)
                await send_promos(ctx.bot, uid)
                try: await q.message.delete()
                except Exception: pass
                html_str = h2("✅ Verified Successfully") + quote("Panel access unlock ho gaya hai. Main menu se options chunein.", cite="Welcome")
                is_adm = await is_admin_or_owner(uid)
                await send_card(ctx.bot, uid, html_str, main_menu(uid, is_adm))
                return

            missing = await missing_channels(ctx.bot, uid)
            if missing and not await is_admin_or_owner(uid):
                await q.answer("📢 Pehle channels join karein", show_alert=True)
                await send_channel_gate(ctx.bot, chat_id, missing); return

            if data == "home":
                await q.answer()
                welcome = await get_setting("welcome_text", "Welcome to the OTP Panel Bot")
                is_adm = await is_admin_or_owner(uid)
                banner_block = slideshow([BANNER_URL], "OTP Panel Bot") if BANNER_URL else ""
                html_str = (banner_block
                            + h2(f"👋 {escape(welcome)}")
                            + quote("Neeche diye button se options access karein.\n"
                                    "🔑 Key activate karne ke liye: <code>/setkey YOUR-KEY</code>", cite="Main Menu")
                            + quote_x("📱 <b>Devices</b> → OTP & Live SMS dekhein\n"
                                      "🔑 <b>My Key</b> → Active key status check karein\n"
                                      "👥 <b>Referral</b> → Dosto ko invite karke Free VIP/Key paayein"))
                inline_rows = [
                    [InlineKeyboardButton("📱 LIVE DEVICES", callback_data="user:devices", style="success"),
                     InlineKeyboardButton("🔑 MY KEY", callback_data="user:mykey", style="primary")],
                    [InlineKeyboardButton("👥 REFER & EARN", callback_data="user:referral", style="primary"),
                     InlineKeyboardButton("ℹ️ HELP & GUIDE", callback_data="user:help", style="primary")]
                ]
                if is_adm:
                    inline_rows.append([InlineKeyboardButton("⚙️ ADMIN CONTROL PANEL", callback_data="adm:home", style="primary")])
                await edit_card(ctx.bot, chat_id, mid, html_str, InlineKeyboardMarkup(inline_rows))
                return

            # User Navigation Callbacks
            if data == "user:devices":
                ok, _ = await can_access(uid)
                if not ok:
                    await q.answer("🔒 No active key/VIP", show_alert=True)
                    html_str = (h2("🔒 Access Restricted")
                                + quote("Aapke paas active key ya VIP membership nahi hai.\n\n"
                                        "• Key activate karein: <code>/setkey YOUR-KEY</code>\n"
                                        "• Ya dosto ko refer karke Free Key paayein!", cite="Access Gate"))
                    kb = InlineKeyboardMarkup([
                        [InlineKeyboardButton("👥 Earn Free Key via Referral", callback_data="user:referral", style="success")],
                        [InlineKeyboardButton("🔙 Back to Home", callback_data="home", style="danger")]
                    ])
                    await edit_card(ctx.bot, chat_id, mid, html_str, kb); return
                panels = await Supa.select("panels", {"select": "*", "is_active": "eq.true", "order": "id.asc"})
                if not panels:
                    await edit_card(ctx.bot, chat_id, mid, h2("❌ No Panels") + quote("Koi active panel nahi mila. Admin se contact karein.", cite="Config"), back_kb("home", style="danger")); return
                await q.answer()
                if len(panels) == 1:
                    await render_device_page(ctx.bot, chat_id, mid=mid, panel_id=panels[0]["id"], page=0, uid=uid)
                    return
                await render_panels(ctx.bot, chat_id, mid=mid, edit=True, q=q); return

            if data == "user:mykey":
                await q.answer()
                key = await get_active_key(uid)
                banner_block = slideshow([BANNER_URL], "Access Key") if BANNER_URL else ""
                if key:
                    bound = await Supa.select("key_devices", {"select": "device_id", "key_code": f"eq.{key['key_code']}"})
                    exp = parse_iso(key.get("expires_at"))
                    exp_str = exp.strftime("%d %b %Y") if exp else "Lifetime"
                    dl_str = "♾ Unlimited" if is_key_unlimited(key) else str(key.get('device_limit', 1))
                    bound_str = "♾ (All Numbers Unlocked)" if is_key_unlimited(key) else f"{len(bound)}/{key.get('device_limit',1)}"
                    html_str = (banner_block
                                + h2("🔑 Your Active Key")
                                + quote(f"Code: <code>{escape(key['key_code'])}</code>\n"
                                        f"Device Limit: <b>{dl_str}</b>\n"
                                        f"Bound Devices: <b>{bound_str}</b>\n"
                                        f"Expires: <b>{exp_str}</b>",
                                        cite="Subscription"))
                else:
                    u = await get_user(uid)
                    if user_has_vip(u):
                        exp = parse_iso(u.get("access_until"))
                        html_str = (banner_block
                                    + h2("💎 VIP Member")
                                    + quote(f"Aapke paas VIP access active hai.\n"
                                            f"Valid until: <b>{exp.strftime('%d %b %Y %H:%M') if exp else 'Active'}</b>", cite="Status"))
                    else:
                        html_str = (banner_block
                                    + h2("🔑 No Active Key")
                                    + quote("Key activate karne ke liye use karein:\n<code>/setkey YOUR-KEY</code>", cite="Instructions"))
                kb = InlineKeyboardMarkup([
                    [InlineKeyboardButton("👥 Earn Free Key via Referral", callback_data="user:referral", style="success")],
                    [InlineKeyboardButton("🔙 Back to Home", callback_data="home", style="danger")]
                ])
                await edit_card(ctx.bot, chat_id, mid, html_str, kb); return

            if data == "user:referral":
                await q.answer()
                u = await get_user(uid) or {}
                enabled = (await get_setting("referral_enabled", "on")) == "on"
                threshold = int(await get_setting("referral_threshold", "5"))
                reward_days = int(await get_setting("referral_reward_days", "3"))
                reward_type = await get_setting("referral_reward_type", "vip")
                me = await ctx.bot.get_me()
                link = f"https://t.me/{me.username}?start={uid}"
                reward_desc = f"{reward_days} din ka VIP Access" if reward_type == "vip" else f"Free Access Key ({reward_days} din)"
                if enabled:
                    cur = u.get('referral_count', 0)
                    rem = max(0, threshold - cur)
                    share_url = f"https://t.me/share/url?url={link}&text=Join%20OTP%20Panel%20Bot"
                    html_str = (h2("👥 Invite & Earn")
                                + quote(f"Har <b>{threshold} friends</b> ko invite karne par paayein:\n"
                                        f"🎁 <b>{reward_desc} bilkul FREE!</b>\n\n"
                                        f"📊 Aapka Current Count: <b>{cur} / {threshold}</b>\n"
                                        f"🎯 Agle reward ke liye: <b>{rem} invites</b> baaki hain.\n\n"
                                        f"🔗 <b>Aapka Referral Link:</b>\n"
                                        f"<code>{escape(link)}</code>", cite="Referral Program"))
                    kb = InlineKeyboardMarkup([
                        [InlineKeyboardButton("🚀 Share Referral Link", url=share_url, style="success")],
                        [InlineKeyboardButton("🔙 Back to Home", callback_data="home", style="danger")]
                    ])
                    await edit_card(ctx.bot, chat_id, mid, html_str, kb)
                else:
                    html_str = h2("👥 Referral") + quote("Referral program abhi temporarily off hai.", cite="Notice")
                    await edit_card(ctx.bot, chat_id, mid, html_str, back_kb("home", style="danger"))
                return

            if data == "user:help":
                await q.answer()
                is_adm = await is_admin_or_owner(uid)
                text = (h2("ℹ️ Help & Commands")
                        + quote("/start — Open main menu & cards\n"
                                "/setkey YOUR-KEY — Activate your access key\n"
                                "/id — View your Telegram ID\n"
                                "/help — View this help message\n"
                                "/cancel — Cancel ongoing input", cite="User Commands"))
                if is_adm:
                    text += quote("/admin — Open Admin & Owner Dashboard\n"
                                  "/finduser ID — Search user by ID\n"
                                  "/findkey CODE — Search key by Code", cite="Admin Commands")
                kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Back to Home", callback_data="home", style="danger")]])
                await edit_card(ctx.bot, chat_id, mid, text, kb); return

            if data == "panels":
                ok, _ = await can_access(uid)
                if not ok: await q.answer("🔒 No access", show_alert=True); return
                await q.answer()
                await render_panels(ctx.bot, chat_id, mid=mid, edit=True, q=q); return

            if data.startswith("pnl_rfs:"):
                try:
                    parts = data.split(":")
                    pid = int(parts[1])
                    next_pg = int(parts[2]) if len(parts) > 2 else 0
                except (ValueError, IndexError):
                    await q.answer("❌ Invalid panel ID", show_alert=True); return
                if pid <= 0:
                    await q.answer("❌ Invalid panel ID", show_alert=True); return

                # Anti-spam guard: prevent rapid duplicate clicks / manipulation
                if uid in _panel_loading_users:
                    await q.answer("⏳ Refresh ho raha hai, kripya 1 second wait karein!", show_alert=False)
                    return
                _panel_loading_users.add(uid)

                try:
                    is_cycle_reset = (next_pg == 0)
                    if is_cycle_reset:
                        _devices_cache.pop(pid, None)
                    await q.answer(f"🔄 Rotating numbers (Batch {next_pg+1})...", show_alert=False)
                    await render_device_page(ctx.bot, chat_id, mid, pid, next_pg, uid=uid, force_refresh=is_cycle_reset)
                finally:
                    _panel_loading_users.discard(uid)
                return

            if data.startswith("pnl:"):
                try:
                    parts = data.split(":")
                    pid, pg = int(parts[1]), int(parts[2])
                except (ValueError, IndexError):
                    await q.answer("❌ Invalid data"); return
                if pid <= 0 or pg < 0:
                    await q.answer("❌ Invalid data"); return

                # Anti-spam guard: prevent rapid duplicate clicks / manipulation
                if uid in _panel_loading_users:
                    await q.answer("⏳ Numbers load ho rahe hain, kripya wait karein!", show_alert=False)
                    return
                _panel_loading_users.add(uid)

                try:
                    # Immediate connecting card feedback to replace the panel list & prevent clicking other panels
                    await q.answer("⏳ Loading live numbers...", show_alert=False)
                    await edit_card(
                        ctx.bot, chat_id, mid,
                        h2("🌐 Connecting to Panel...")
                        + quote("⏳ <b>Live active numbers load ho rahe hain...</b>\n\n"
                                "• Firebase connection verify ho raha hai.\n"
                                "• <i>Kripya 6-7 second intezar karein...</i>", cite="Connecting"),
                        back_kb("panels", label="🔙 Cancel", style="danger")
                    )
                    await render_device_page(ctx.bot, chat_id, mid, pid, pg, uid=uid)
                finally:
                    _panel_loading_users.discard(uid)
                return

            if data.startswith("dev:"):
                try:
                    parts = data.split(":", 3)
                    pid, pg = int(parts[1]), int(parts[2])
                    raw_did = parts[3]
                except (ValueError, IndexError):
                    await q.answer("❌ Bad data"); return
                did = Sanitize.device_id(raw_did)
                if not did or pid <= 0 or pg < 0:
                    await q.answer("❌ Invalid device ID", show_alert=True); return
                await q.answer(); await render_device_sms(ctx.bot, chat_id, mid, pid, pg, did, uid); return

            if data.startswith("rfs:"):
                try:
                    parts = data.split(":", 3)
                    pid, pg = int(parts[1]), int(parts[2])
                    raw_did = parts[3]
                except (ValueError, IndexError):
                    await q.answer("❌ Bad data"); return
                did = Sanitize.device_id(raw_did)
                if not did or pid <= 0 or pg < 0:
                    await q.answer("❌ Invalid device ID", show_alert=True); return
                await q.answer("🔄 Refreshing…"); await render_device_sms(ctx.bot, chat_id, mid, pid, pg, did, uid); return

            # ─── ADMIN CALLBACKS ──────────────────────────────────────────
            if data.startswith("adm:"):
                if not await is_admin_or_owner(uid):
                    await q.answer("🚫 Not authorized", show_alert=True); return

                if data == "adm:home":
                    await q.answer(); await render_admin_home(ctx.bot, chat_id, mid); return

                # KEYS
                if data.startswith("adm:keys:"):
                    try: pg = max(0, int(data.split(":")[2]))
                    except (ValueError, IndexError): pg = 0
                    await q.answer(); await render_admin_keys(ctx.bot, chat_id, mid, pg); return

                if data.startswith("adm:key:"):
                    try: kid = int(data.split(":")[2])
                    except (ValueError, IndexError): kid = 0
                    if kid <= 0: await q.answer("Invalid Key ID"); return
                    await q.answer(); await render_admin_key_detail(ctx.bot, chat_id, mid, kid); return

                if data.startswith("adm:key_toggle:"):
                    try: kid = int(data.split(":")[2])
                    except (ValueError, IndexError): kid = 0
                    if kid <= 0: await q.answer("Invalid Key ID"); return
                    row = await Supa.select("keys", {"select": "*", "id": f"eq.{kid}", "limit": "1"})
                    if row: await Supa.update("keys", {"id": f"eq.{kid}"}, {"is_active": not row[0]["is_active"]})
                    await audit(uid, "key_toggle", str(kid))
                    await q.answer("Toggled Active"); await render_admin_key_detail(ctx.bot, chat_id, mid, kid); return

                if data.startswith("adm:key_block:"):
                    try: kid = int(data.split(":")[2])
                    except (ValueError, IndexError): kid = 0
                    if kid <= 0: await q.answer("Invalid Key ID"); return
                    row = await Supa.select("keys", {"select": "*", "id": f"eq.{kid}", "limit": "1"})
                    if row: await Supa.update("keys", {"id": f"eq.{kid}"}, {"is_blocked": not row[0].get("is_blocked")})
                    await audit(uid, "key_block_toggle", str(kid))
                    await q.answer("Toggled Block"); await render_admin_key_detail(ctx.bot, chat_id, mid, kid); return

                if data.startswith("adm:key_reset:"):
                    try: kid = int(data.split(":")[2])
                    except (ValueError, IndexError): kid = 0
                    if kid <= 0: await q.answer("Invalid Key ID"); return
                    row = await Supa.select("keys", {"select": "*", "id": f"eq.{kid}", "limit": "1"})
                    if row: await Supa.delete("key_devices", {"key_code": f"eq.{row[0]['key_code']}"})
                    await audit(uid, "key_reset", str(kid))
                    await q.answer("Bound Devices Cleared"); await render_admin_key_detail(ctx.bot, chat_id, mid, kid); return

                if data.startswith("adm:key_del:"):
                    try: kid = int(data.split(":")[2])
                    except (ValueError, IndexError): kid = 0
                    if kid <= 0: await q.answer("Invalid Key ID"); return
                    await Supa.delete("keys", {"id": f"eq.{kid}"})
                    await audit(uid, "key_del", str(kid))
                    await q.answer("Key Deleted"); await render_admin_keys(ctx.bot, chat_id, mid, 0); return

                if data.startswith("adm:key_extend:"):
                    try: kid = int(data.split(":")[2])
                    except (ValueError, IndexError): kid = 0
                    if kid <= 0: await q.answer("Invalid Key ID"); return
                    kb = InlineKeyboardMarkup([
                        [InlineKeyboardButton("+7 Days", callback_data=f"adm:key_ext_days:{kid}:7"),
                         InlineKeyboardButton("+30 Days", callback_data=f"adm:key_ext_days:{kid}:30")],
                        [InlineKeyboardButton("+90 Days", callback_data=f"adm:key_ext_days:{kid}:90"),
                         InlineKeyboardButton("♾ Lifetime", callback_data=f"adm:key_ext_days:{kid}:0")],
                        [InlineKeyboardButton("🔙 Back to Key", callback_data=f"adm:key:{kid}")]
                    ])
                    await edit_card(ctx.bot, chat_id, mid, h2("⏳ Extend Key Validity"), kb); return

                if data.startswith("adm:key_ext_days:"):
                    try:
                        parts = data.split(":")
                        kid, days = int(parts[2]), int(parts[3])
                    except (ValueError, IndexError):
                        await q.answer("Invalid data"); return
                    if kid <= 0 or days < 0 or days > 3650:
                        await q.answer("Invalid duration"); return
                    exp = (datetime.now(timezone.utc) + timedelta(days=days)).isoformat() if days else None
                    await Supa.update("keys", {"id": f"eq.{kid}"}, {"expires_at": exp})
                    await audit(uid, "key_extend", str(kid), {"days": days})
                    await q.answer("Validity Updated"); await render_admin_key_detail(ctx.bot, chat_id, mid, kid); return

                if data.startswith("adm:key_devlimit:"):
                    try: kid = int(data.split(":")[2])
                    except (ValueError, IndexError): kid = 0
                    if kid <= 0: await q.answer("Invalid Key ID"); return
                    kb = InlineKeyboardMarkup([
                        [InlineKeyboardButton("♾ Unlimited Devices", callback_data=f"adm:key_set_dl:{kid}:0")],
                        [InlineKeyboardButton("1 Dev", callback_data=f"adm:key_set_dl:{kid}:1"),
                         InlineKeyboardButton("2 Dev", callback_data=f"adm:key_set_dl:{kid}:2")],
                        [InlineKeyboardButton("5 Dev", callback_data=f"adm:key_set_dl:{kid}:5"),
                         InlineKeyboardButton("10 Dev", callback_data=f"adm:key_set_dl:{kid}:10")],
                        [InlineKeyboardButton("🔙 Back to Key", callback_data=f"adm:key:{kid}")]
                    ])
                    await edit_card(ctx.bot, chat_id, mid, h2("📱 Select New Device Limit"), kb); return

                if data.startswith("adm:key_set_dl:"):
                    try:
                        parts = data.split(":")
                        kid, dl = int(parts[2]), int(parts[3])
                    except (ValueError, IndexError):
                        await q.answer("Invalid data"); return
                    if kid <= 0 or dl < 0 or dl > 100:
                        await q.answer("Invalid device limit"); return
                    await Supa.update("keys", {"id": f"eq.{kid}"}, {"device_limit": dl})
                    await audit(uid, "key_set_limit", str(kid), {"limit": dl})
                    msg = "♾ Unlimited Devices set!" if dl == 0 else f"Device limit set to {dl}"
                    await q.answer(msg); await render_admin_key_detail(ctx.bot, chat_id, mid, kid); return

                if data.startswith("adm:key_assign:"):
                    try: kid = int(data.split(":")[2])
                    except (ValueError, IndexError): kid = 0
                    if kid <= 0: await q.answer("Invalid Key ID"); return
                    ctx.user_data["state"] = {"step": "assign_key_user", "key_id": kid}
                    await edit_card(ctx.bot, chat_id, mid,
                                    h2("👤 Assign Key to User") + quote("User ka numeric <b>Telegram ID</b> send karein (e.g. 7782187283):", cite="Input"),
                                    back_kb(f"adm:key:{kid}")); return

                if data == "adm:genkey":
                    kb = InlineKeyboardMarkup([
                        [InlineKeyboardButton("♾ Unlimited Devices", callback_data="adm:genkey_dl:0")],
                        [InlineKeyboardButton("1 Device", callback_data="adm:genkey_dl:1"),
                         InlineKeyboardButton("2 Devices", callback_data="adm:genkey_dl:2")],
                        [InlineKeyboardButton("5 Devices", callback_data="adm:genkey_dl:5"),
                         InlineKeyboardButton("10 Devices", callback_data="adm:genkey_dl:10")],
                        [InlineKeyboardButton("🔙 Cancel", callback_data="adm:keys:0")]
                    ])
                    await edit_card(ctx.bot, chat_id, mid, h2("🔑 Select Device Limit"), kb); return

                if data.startswith("adm:genkey_dl:"):
                    try: dl = int(data.split(":")[2])
                    except (ValueError, IndexError): dl = 1
                    if dl not in (0, 1, 2, 5, 10, 20): dl = 1
                    ctx.user_data["state"] = {"device_limit": dl}
                    dl_lbl = "♾ Unlimited Devices" if dl == 0 else f"{dl} Device{'s' if dl > 1 else ''}"
                    kb = InlineKeyboardMarkup([
                        [InlineKeyboardButton("7 Days", callback_data="adm:genkey_days:7"),
                         InlineKeyboardButton("30 Days", callback_data="adm:genkey_days:30")],
                        [InlineKeyboardButton("90 Days", callback_data="adm:genkey_days:90"),
                         InlineKeyboardButton("♾ Lifetime", callback_data="adm:genkey_days:0")],
                        [InlineKeyboardButton("🔙 Cancel", callback_data="adm:keys:0")]
                    ])
                    await edit_card(ctx.bot, chat_id, mid, h2(f"🔑 Device Limit: {dl_lbl}") + quote("Select Validity Duration:", cite="Step 2"), kb); return

                if data.startswith("adm:genkey_days:"):
                    try: days = int(data.split(":")[2])
                    except (ValueError, IndexError): days = 0
                    if days not in (0, 7, 30, 90, 180, 365): days = 0
                    st = ctx.user_data.get("state") or {}
                    raw_dl = st.get("device_limit")
                    dl = 1 if raw_dl is None else int(raw_dl)
                    ctx.user_data["state"] = {"device_limit": dl, "days": days}
                    kb = InlineKeyboardMarkup([
                        [InlineKeyboardButton("Generate 1 Key", callback_data="adm:genkey_count:1"),
                         InlineKeyboardButton("Generate 5 Keys", callback_data="adm:genkey_count:5")],
                        [InlineKeyboardButton("Generate 10 Keys", callback_data="adm:genkey_count:10")],
                        [InlineKeyboardButton("🔙 Cancel", callback_data="adm:keys:0")]
                    ])
                    await edit_card(ctx.bot, chat_id, mid, h2("🔑 How many keys?"), kb); return

                if data.startswith("adm:genkey_count:"):
                    try: count = int(data.split(":")[2])
                    except (ValueError, IndexError): count = 1
                    if count not in (1, 5, 10): count = 1
                    st = ctx.user_data.get("state") or {}
                    raw_dl = st.get("device_limit")
                    dl = 1 if raw_dl is None else int(raw_dl)
                    days = int(st.get("days", 0))
                    exp = (datetime.now(timezone.utc) + timedelta(days=days)).isoformat() if days else None
                    created_keys = []
                    for _ in range(count):
                        code = gen_key_code()
                        await Supa.insert("keys", {"key_code": code, "device_limit": dl, "expires_at": exp,
                                                   "is_active": True, "is_blocked": False, "created_by": uid})
                        created_keys.append(code)
                    await audit(uid, "batch_key_gen", str(count), {"dl": dl, "days": days})
                    ctx.user_data.pop("state", None)
                    banner_block = slideshow([BANNER_URL], "New Key") if BANNER_URL else ""
                    keys_formatted = "\n".join(f"• <code>{k}</code>" for k in created_keys)
                    dl_desc = "♾ Unlimited Devices" if dl == 0 else f"{dl} Device{'s' if dl > 1 else ''}"
                    html_str = (banner_block
                                + h2(f"✅ {count} Key(s) Generated")
                                + quote(f"<b>Device Limit:</b> {dl_desc}\n"
                                        f"<b>Validity:</b> {days or 'Lifetime'} days\n\n"
                                        f"<b>Keys:</b>\n{keys_formatted}", cite="Admin Action"))
                    kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Keys", callback_data="adm:keys:0")]])
                    await edit_card(ctx.bot, chat_id, mid, html_str, kb); return

                # REFERRAL MANAGEMENT
                if data.startswith("adm:refs:"):
                    try: pg = max(0, int(data.split(":")[2]))
                    except (ValueError, IndexError): pg = 0
                    await q.answer(); await render_admin_referrals(ctx.bot, chat_id, mid, pg); return

                if data == "adm:ref_toggle":
                    cur = await get_setting("referral_enabled", "on")
                    new_v = "off" if cur == "on" else "on"
                    await set_setting("referral_enabled", new_v)
                    await audit(uid, "referral_toggle", new_v)
                    await q.answer(f"Referral Program {new_v.upper()}")
                    await render_admin_referrals(ctx.bot, chat_id, mid); return

                if data == "adm:ref_mode_toggle":
                    cur = await get_setting("referral_reward_type", "vip")
                    new_v = "key" if cur == "vip" else "vip"
                    await set_setting("referral_reward_type", new_v)
                    await audit(uid, "referral_mode_toggle", new_v)
                    await q.answer(f"Reward Mode set to {new_v.upper()}")
                    await render_admin_referrals(ctx.bot, chat_id, mid); return

                if data == "adm:ref_set_thresh":
                    kb = InlineKeyboardMarkup([
                        [InlineKeyboardButton("1 User", callback_data="adm:ref_val_thresh:1"),
                         InlineKeyboardButton("2 Users", callback_data="adm:ref_val_thresh:2"),
                         InlineKeyboardButton("3 Users", callback_data="adm:ref_val_thresh:3")],
                        [InlineKeyboardButton("5 Users", callback_data="adm:ref_val_thresh:5"),
                         InlineKeyboardButton("10 Users", callback_data="adm:ref_val_thresh:10")],
                        [InlineKeyboardButton("🔙 Back", callback_data="adm:refs:0")]
                    ])
                    await edit_card(ctx.bot, chat_id, mid, h2("🎯 Select Referral Threshold (Users required for 1 reward)"), kb); return

                if data.startswith("adm:ref_val_thresh:"):
                    try: val = int(data.split(":")[2])
                    except (ValueError, IndexError): val = 5
                    if val not in (1, 2, 3, 5, 10): val = 5
                    await set_setting("referral_threshold", str(val))
                    await audit(uid, "set_referral_threshold", str(val))
                    await q.answer(f"Threshold set to {val}"); await render_admin_referrals(ctx.bot, chat_id, mid); return

                if data == "adm:ref_set_days":
                    kb = InlineKeyboardMarkup([
                        [InlineKeyboardButton("1 Day", callback_data="adm:ref_val_days:1"),
                         InlineKeyboardButton("3 Days", callback_data="adm:ref_val_days:3"),
                         InlineKeyboardButton("7 Days", callback_data="adm:ref_val_days:7")],
                        [InlineKeyboardButton("15 Days", callback_data="adm:ref_val_days:15"),
                         InlineKeyboardButton("30 Days", callback_data="adm:ref_val_days:30")],
                        [InlineKeyboardButton("🔙 Back", callback_data="adm:refs:0")]
                    ])
                    await edit_card(ctx.bot, chat_id, mid, h2("⏳ Select Reward Duration (VIP or Key Days)"), kb); return

                if data.startswith("adm:ref_val_days:"):
                    try: val = int(data.split(":")[2])
                    except (ValueError, IndexError): val = 3
                    if val not in (1, 3, 7, 15, 30): val = 3
                    await set_setting("referral_reward_days", str(val))
                    await audit(uid, "set_referral_reward_days", str(val))
                    await q.answer(f"Reward set to {val} days"); await render_admin_referrals(ctx.bot, chat_id, mid); return

                if data == "adm:ref_set_dl":
                    kb = InlineKeyboardMarkup([
                        [InlineKeyboardButton("♾ Unlimited Devices", callback_data="adm:ref_val_dl:0")],
                        [InlineKeyboardButton("1 Device", callback_data="adm:ref_val_dl:1"),
                         InlineKeyboardButton("2 Devices", callback_data="adm:ref_val_dl:2")],
                        [InlineKeyboardButton("5 Devices", callback_data="adm:ref_val_dl:5"),
                         InlineKeyboardButton("10 Devices", callback_data="adm:ref_val_dl:10")],
                        [InlineKeyboardButton("🔙 Back", callback_data="adm:refs:0")]
                    ])
                    await edit_card(ctx.bot, chat_id, mid,
                                    h2("📱 Select Referral Key Device Limit")
                                    + quote("Free Key milne par user kitne devices/numbers access kar sakega:\n\n"
                                            "• <b>♾ Unlimited</b>: Kisi bhi number ka OTP le sakega.\n"
                                            "• <b>1 Device</b>: Sirf 1 number lock ho jayega.", cite="Referral Settings"),
                                    kb); return

                if data.startswith("adm:ref_val_dl:"):
                    try: val = int(data.split(":")[2])
                    except (ValueError, IndexError): val = 0
                    if val not in (0, 1, 2, 5, 10): val = 0
                    await set_setting("referral_reward_dev_limit", str(val))
                    await audit(uid, "set_referral_reward_dev_limit", str(val))
                    msg = "Reward Key set to Unlimited Devices" if val == 0 else f"Reward Key Device Limit set to {val}"
                    await q.answer(msg); await render_admin_referrals(ctx.bot, chat_id, mid); return

                if data.startswith("adm:ref_logs:"):
                    rows = await Supa.select("referrals", {"select": "*", "order": "id.desc", "limit": "10"})
                    lines = []
                    for r in rows:
                        st = "✅ Rewarded" if r.get("rewarded") else "⏳ Pending"
                        dt = parse_iso(r.get("created_at"))
                        d_s = dt.strftime("%d %b %H:%M") if dt else ""
                        lines.append(f"• <code>{r['referrer_id']}</code> ➡️ <code>{r['referred_id']}</code> ({st}) · {d_s}")
                    if not lines: lines = ["<i>No logs yet.</i>"]
                    html_str = h2("📜 Recent Referral Logs") + quote("<br>".join(lines), cite="History")
                    kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Referral Menu", callback_data="adm:refs:0")]])
                    await edit_card(ctx.bot, chat_id, mid, html_str, kb); return

                # PANELS
                if data == "adm:panels":
                    await q.answer(); await render_admin_panels(ctx.bot, chat_id, mid); return

                if data.startswith("adm:panel_view:"):
                    try: pid = int(data.split(":")[2])
                    except (ValueError, IndexError): pid = 0
                    if pid <= 0: await q.answer("Invalid Panel ID"); return
                    await q.answer(); await render_admin_panel_detail(ctx.bot, chat_id, mid, pid); return

                if data.startswith("adm:panel_toggle:"):
                    try: pid = int(data.split(":")[2])
                    except (ValueError, IndexError): pid = 0
                    if pid <= 0: await q.answer("Invalid Panel ID"); return
                    p = await Supa.select("panels", {"select": "*", "id": f"eq.{pid}", "limit": "1"})
                    if p:
                        await Supa.update("panels", {"id": f"eq.{pid}"}, {"is_active": not p[0].get("is_active")})
                        _devices_cache.clear()
                        await q.answer("Status Toggled")
                    await render_admin_panel_detail(ctx.bot, chat_id, mid, pid); return

                if data.startswith("adm:panel_test:"):
                    try: pid = int(data.split(":")[2])
                    except (ValueError, IndexError): pid = 0
                    if pid <= 0: await q.answer("Invalid Panel ID"); return
                    p = await Supa.select("panels", {"select": "*", "id": f"eq.{pid}", "limit": "1"})
                    if p:
                        await q.answer("Testing connection…")
                        ok, res = await test_firebase_conn(p[0]["firebase_url"])
                        active_devs = await fetch_panel_devices(p[0]["firebase_url"], pid)
                        count = len(active_devs)
                        alert_text = f"Connection Result: {res}\n🟢 Online Devices: {count}"
                        await q.answer(alert_text, show_alert=True)
                    return

                if data == "adm:panel_add":
                    ctx.user_data["state"] = {"step": "panel_add"}
                    await q.answer()
                    html_str = h2("🌐 Add New Firebase Panel") + quote("Neeche diye format me send karein:\n<code>Panel Name | https://your-db-url.firebaseio.com</code>", cite="Input")
                    await edit_card(ctx.bot, chat_id, mid, html_str, back_kb("adm:panels")); return

                if data.startswith("adm:panel_del:"):
                    try: pid = int(data.split(":")[2])
                    except (ValueError, IndexError): pid = 0
                    if pid <= 0: await q.answer("Invalid Panel ID"); return
                    await Supa.delete("panels", {"id": f"eq.{pid}"}); await audit(uid, "panel_del", str(pid))
                    _devices_cache.clear()
                    await q.answer("Panel Deleted"); await render_admin_panels(ctx.bot, chat_id, mid); return

                # CHANNELS
                if data == "adm:channels":
                    await q.answer(); await render_admin_channels(ctx.bot, chat_id, mid); return

                if data.startswith("adm:chan_view:"):
                    try: cid = int(data.split(":")[2])
                    except (ValueError, IndexError): cid = 0
                    if cid <= 0: await q.answer("Invalid Channel ID"); return
                    await q.answer(); await render_admin_chan_detail(ctx.bot, chat_id, mid, cid); return

                if data.startswith("adm:chan_mand:"):
                    try: cid = int(data.split(":")[2])
                    except (ValueError, IndexError): cid = 0
                    if cid <= 0: await q.answer("Invalid Channel ID"); return
                    c = await Supa.select("channels", {"select": "*", "id": f"eq.{cid}", "limit": "1"})
                    if c: await Supa.update("channels", {"id": f"eq.{cid}"}, {"is_mandatory": not c[0].get("is_mandatory")})
                    await q.answer("Mandatory Toggled"); await render_admin_chan_detail(ctx.bot, chat_id, mid, cid); return

                if data.startswith("adm:chan_ver:"):
                    try: cid = int(data.split(":")[2])
                    except (ValueError, IndexError): cid = 0
                    if cid <= 0: await q.answer("Invalid Channel ID"); return
                    c = await Supa.select("channels", {"select": "*", "id": f"eq.{cid}", "limit": "1"})
                    if c: await Supa.update("channels", {"id": f"eq.{cid}"}, {"verify_enabled": not c[0].get("verify_enabled")})
                    await q.answer("Verify Toggled"); await render_admin_chan_detail(ctx.bot, chat_id, mid, cid); return

                if data.startswith("adm:chan_toggle:"):
                    try: cid = int(data.split(":")[2])
                    except (ValueError, IndexError): cid = 0
                    if cid <= 0: await q.answer("Invalid Channel ID"); return
                    c = await Supa.select("channels", {"select": "*", "id": f"eq.{cid}", "limit": "1"})
                    if c: await Supa.update("channels", {"id": f"eq.{cid}"}, {"is_active": not c[0].get("is_active")})
                    await q.answer("Active Toggled"); await render_admin_chan_detail(ctx.bot, chat_id, mid, cid); return

                if data == "adm:chan_add":
                    ctx.user_data["state"] = {"step": "chan_add"}
                    await q.answer()
                    html_str = (h2("📢 Add Channel Gate")
                                + quote("<b>NOTE:</b> Bot ko pehle us channel me <b>Admin</b> banayein taaki bot join status check kar sake.\n\n"
                                        "<b>Option 1 (Public Channel):</b>\n"
                                        "Send <code>@MyChannel</code>\n\n"
                                        "<b>Option 2 (Private Channel):</b>\n"
                                        "Send: <code>Channel_ID | Invite_Link</code>\n"
                                        "Example:\n<code>-1002456789012 | https://t.me/+4iIOwBOzlg42NWY1</code>\n\n"
                                        "<i>Tip: Private channel se koi bhi post yahan forward karke bhi direct add kar sakte hain!</i>", cite="Input"))
                    await edit_card(ctx.bot, chat_id, mid, html_str, back_kb("adm:channels")); return

                if data.startswith("adm:chan_del:"):
                    try: cid = int(data.split(":")[2])
                    except (ValueError, IndexError): cid = 0
                    if cid <= 0: await q.answer("Invalid Channel ID"); return
                    await Supa.delete("channels", {"id": f"eq.{cid}"}); await audit(uid, "chan_del", str(cid))
                    await q.answer("Channel Deleted"); await render_admin_channels(ctx.bot, chat_id, mid); return

                # USERS
                if data.startswith("adm:users:"):
                    try: pg = max(0, int(data.split(":")[2]))
                    except (ValueError, IndexError): pg = 0
                    await q.answer(); await render_admin_users(ctx.bot, chat_id, mid, pg); return

                if data.startswith("adm:user:"):
                    target_u = Sanitize.user_id(data.split(":")[2])
                    if not target_u: await q.answer("Invalid User ID"); return
                    await q.answer(); await render_admin_user(ctx.bot, chat_id, mid, target_u); return

                if data.startswith("adm:user_block:"):
                    target_u = Sanitize.user_id(data.split(":")[2])
                    if not target_u: await q.answer("Invalid User ID"); return
                    urow = await get_user(target_u) or {}
                    await Supa.update("users", {"user_id": f"eq.{target_u}"}, {"is_blocked": not urow.get("is_blocked")})
                    await audit(uid, "user_block_toggle", str(target_u))
                    await q.answer("Status Updated"); await render_admin_user(ctx.bot, chat_id, mid, target_u); return

                if data.startswith("adm:user_vip:"):
                    try:
                        parts = data.split(":")
                        target_u = Sanitize.user_id(parts[2])
                        days = int(parts[3])
                    except (ValueError, IndexError):
                        await q.answer("Invalid data"); return
                    if not target_u or days < 0 or days > 365:
                        await q.answer("Invalid VIP parameters"); return
                    if days == 0:
                        await Supa.update("users", {"user_id": f"eq.{target_u}"}, {"access_until": None})
                        await q.answer("VIP Removed")
                    else:
                        base = parse_iso((await get_user(target_u) or {}).get("access_until"))
                        now = datetime.now(timezone.utc)
                        start = base if base and base > now else now
                        await Supa.update("users", {"user_id": f"eq.{target_u}"}, {"access_until": (start + timedelta(days=days)).isoformat()})
                        await q.answer(f"+{days}d VIP Added")
                    await audit(uid, "user_vip_grant", str(target_u), {"days": days})
                    await render_admin_user(ctx.bot, chat_id, mid, target_u); return

                if data.startswith("adm:user_admin:"):
                    if not is_owner(uid):
                        await q.answer("Only Owner can promote admins", show_alert=True); return
                    target_u = Sanitize.user_id(data.split(":")[2])
                    if not target_u: await q.answer("Invalid User ID"); return
                    urow = await get_user(target_u) or {}
                    await Supa.update("users", {"user_id": f"eq.{target_u}"}, {"is_admin": not urow.get("is_admin")})
                    await audit(uid, "admin_role_toggle", str(target_u))
                    await q.answer("Admin Role Toggled"); await render_admin_user(ctx.bot, chat_id, mid, target_u); return

                if data.startswith("adm:user_reset_ref:"):
                    target_u = Sanitize.user_id(data.split(":")[2])
                    if not target_u: await q.answer("Invalid User ID"); return
                    await Supa.update("users", {"user_id": f"eq.{target_u}"}, {"referral_count": 0})
                    await audit(uid, "user_reset_referrals", str(target_u))
                    await q.answer("Referrals reset to 0"); await render_admin_user(ctx.bot, chat_id, mid, target_u); return

                if data.startswith("adm:user_reset_dev:"):
                    target_u = Sanitize.user_id(data.split(":")[2])
                    if not target_u: await q.answer("Invalid User ID"); return
                    k = await get_active_key(target_u)
                    if k:
                        await Supa.delete("key_devices", {"key_code": f"eq.{k['key_code']}"})
                    await audit(uid, "user_reset_devices", str(target_u))
                    await q.answer("Bound devices reset"); await render_admin_user(ctx.bot, chat_id, mid, target_u); return

                if data.startswith("adm:user_del:"):
                    target_u = Sanitize.user_id(data.split(":")[2])
                    if not target_u: await q.answer("Invalid User ID"); return
                    await Supa.delete("users", {"user_id": f"eq.{target_u}"}); await audit(uid, "user_del", str(target_u))
                    await q.answer("User Deleted"); await render_admin_users(ctx.bot, chat_id, mid, 0); return

                # PROMOTIONS
                if data == "adm:promos":
                    rows = await Supa.select("promotions", {"select": "*", "order": "sort_order.asc"})
                    lines, kb = [], []
                    for p in rows:
                        st = "🟢" if p.get("is_active") else "🔴"
                        lines.append(f"{st} {escape(p['text'][:50])}")
                        kb.append([InlineKeyboardButton(f"🗑 {p['text'][:25]}", callback_data=f"adm:promo_del:{p['id']}")])
                    if not lines: lines = ["<i>Koi promo nahi hai.</i>"]
                    kb.append([InlineKeyboardButton("➕ Add Promo", callback_data="adm:promo_add")])
                    kb.append([InlineKeyboardButton("🔙 Admin", callback_data="adm:home")])
                    html_str = h2("📣 Promotions") + quote("<br>".join(lines), cite="Broadcast after join")
                    await edit_card(ctx.bot, chat_id, mid, html_str, InlineKeyboardMarkup(kb)); return

                if data == "adm:promo_add":
                    ctx.user_data["state"] = {"step": "promo_add"}
                    await q.answer()
                    html_str = h2("📣 Add Promotion") + quote("Promo text send karein (max 800 chars):", cite="Input")
                    await edit_card(ctx.bot, chat_id, mid, html_str, back_kb("adm:promos")); return

                if data.startswith("adm:promo_del:"):
                    try: pid = int(data.split(":")[2])
                    except (ValueError, IndexError): pid = 0
                    if pid <= 0: await q.answer("Invalid Promo ID"); return
                    await Supa.delete("promotions", {"id": f"eq.{pid}"})
                    await q.answer("Promo Deleted"); await render_admin_home(ctx.bot, chat_id, mid); return

                # SETTINGS
                if data == "adm:settings":
                    await q.answer(); await render_admin_settings(ctx.bot, chat_id, mid); return

                if data.startswith("adm:set_toggle:"):
                    k = Sanitize.clean_text(data.split(":")[2], 40)
                    cur = await get_setting(k, "off")
                    new_v = "on" if cur != "on" else "off"
                    await set_setting(k, new_v)
                    await audit(uid, "setting_toggle", k, {"val": new_v})
                    await q.answer(f"{k} -> {new_v}")
                    await render_admin_settings(ctx.bot, chat_id, mid); return

                if data == "adm:set_max_users":
                    kb = InlineKeyboardMarkup([
                        [InlineKeyboardButton("100", callback_data="adm:set_val_maxu:100"),
                         InlineKeyboardButton("500", callback_data="adm:set_val_maxu:500"),
                         InlineKeyboardButton("1,000", callback_data="adm:set_val_maxu:1000")],
                        [InlineKeyboardButton("2,000", callback_data="adm:set_val_maxu:2000"),
                         InlineKeyboardButton("5,000", callback_data="adm:set_val_maxu:5000"),
                         InlineKeyboardButton("♾ Unlimited", callback_data="adm:set_val_maxu:0")],
                        [InlineKeyboardButton("🔙 Settings", callback_data="adm:settings")]
                    ])
                    await edit_card(ctx.bot, chat_id, mid, h2("👥 Select Maximum User Capacity Limit"), kb); return

                if data.startswith("adm:set_val_maxu:"):
                    try: val = int(data.split(":")[2])
                    except (ValueError, IndexError): val = 2000
                    if val not in (0, 100, 500, 1000, 2000, 5000): val = 2000
                    await set_setting("max_users", str(val))
                    await audit(uid, "set_max_users", str(val))
                    await q.answer(f"Max users set to {val}"); await render_admin_settings(ctx.bot, chat_id, mid); return

                if data == "adm:set_welcome":
                    ctx.user_data["state"] = {"step": "set_welcome"}
                    await edit_card(ctx.bot, chat_id, mid,
                                    h2("✍️ Edit Welcome Message") + quote("Naya welcome text message send karein:", cite="Input"),
                                    back_kb("adm:settings")); return

                # SYSTEM & BACKUP
                if data == "adm:sys":
                    await q.answer(); await render_admin_system(ctx.bot, chat_id, mid); return

                if data == "adm:export_backup":
                    await q.answer("Preparing complete backup…")
                    tables = ["users", "keys", "key_devices", "panels", "channels", "referrals", "settings", "promotions"]
                    backup_data = {"version": "1.0", "exported_at": now_iso()}
                    for t in tables:
                        backup_data[t] = await Supa.select(t, {"select": "*"})
                    raw_json = json.dumps(backup_data, indent=2, ensure_ascii=False).encode("utf-8")
                    fn = f"panelbot_backup_{datetime.now().strftime('%Y%m%d_%H%M%S')}.json"
                    doc = io.BytesIO(raw_json)
                    doc.name = fn
                    await ctx.bot.send_document(chat_id=chat_id, document=doc,
                                                caption=f"💾 <b>Complete Panel Bot Backup</b>\nExported: {backup_data['exported_at']}",
                                                parse_mode="HTML")
                    await audit(uid, "backup_exported")
                    return

                if data == "adm:broadcast":
                    ctx.user_data["state"] = {"step": "broadcast"}
                    await q.answer()
                    html_str = (h2("📢 Broadcast Message")
                                + quote("Sabhi registered users ko bhejne ke liye message text bhejein (HTML supported).\n"
                                        "Cancel karne ke liye /cancel dabayein.", cite="Input"))
                    await edit_card(ctx.bot, chat_id, mid, html_str, back_kb("adm:home")); return

                # SEARCH MENU
                if data == "adm:search_menu":
                    kb = InlineKeyboardMarkup([
                        [InlineKeyboardButton("👤 Search User by ID/Name", callback_data="adm:user_search")],
                        [InlineKeyboardButton("🔑 Search Key by Code", callback_data="adm:key_search")],
                        [InlineKeyboardButton("🔙 Admin", callback_data="adm:home")]
                    ])
                    await edit_card(ctx.bot, chat_id, mid, h2("🔍 Search Directory"), kb); return

                if data == "adm:user_search":
                    ctx.user_data["state"] = {"step": "user_search"}
                    await edit_card(ctx.bot, chat_id, mid,
                                    h2("👤 Search User") + quote("User ka <b>Telegram ID</b> ya <b>@username</b> bhejein:", cite="Input"),
                                    back_kb("adm:users:0")); return

                if data == "adm:key_search":
                    ctx.user_data["state"] = {"step": "key_search"}
                    await edit_card(ctx.bot, chat_id, mid,
                                    h2("🔑 Search Key") + quote("Key code enter karein (e.g. <code>OTP-ABCD...</code>):", cite="Input"),
                                    back_kb("adm:keys:0")); return

            await q.answer()
    except RetryAfter as e:
        log.warning("Telegram RateLimit hit in callback: retry_after %s s", e.retry_after)
        try: await q.answer("⏳ Rate limited. Retrying…", show_alert=False)
        except Exception: pass
        await asyncio.sleep(e.retry_after + 0.5)
    except BadRequest as e:
        desc = str(e).lower()
        if "query is too old" not in desc and "message is not modified" not in desc:
            log.warning("BadRequest in callback: %s", e)
        try: await q.answer()
        except Exception: pass
    except Exception as e:
        log.exception("Callback query exception: %s", e)
        try: await q.answer("⚠️ Action failed, please try again", show_alert=True)
        except Exception: pass

# ─── Admin state machine ─────────────────────────────────────
async def handle_admin_state(update: Update, ctx: ContextTypes.DEFAULT_TYPE, state: dict, text: str):
    step = state.get("step")
    uid = update.effective_user.id
    is_adm = await is_admin_or_owner(uid)

    if step == "panel_add":
        if "|" not in text:
            await update.message.reply_text("❌ Format: <code>Panel Name | https://your-db.firebaseio.com</code>", parse_mode="HTML"); return
        raw_name, raw_url = text.split("|", 1)
        name = Sanitize.clean_text(raw_name, 40)
        url = Sanitize.panel_url(raw_url.strip())
        if not name:
            await update.message.reply_text("❌ Invalid panel name."); return
        if not url:
            await update.message.reply_text("❌ Invalid Firebase URL. Must be <code>https://xxx.firebaseio.com</code> or <code>https://xxx.firebasedatabase.app</code>", parse_mode="HTML"); return
        await Supa.insert("panels", {"name": name, "firebase_url": url, "is_active": True})
        await audit(uid, "panel_add", name, {"url": url})
        _devices_cache.clear()
        ctx.user_data.pop("state", None)
        html_str = h2("✅ Panel Added Successfully") + quote(f"<b>{escape(name)}</b>\n<code>{escape(url)}</code>", cite="Panels")
        await send_card(ctx.bot, uid, html_str, main_menu(uid, is_adm)); return

    if step == "chan_add":
        # Check if message was forwarded from a channel (safe for PTB v20 & v21)
        forwarded_chat = extract_forwarded_chat(update.message)
        
        if forwarded_chat:
            f_id = str(forwarded_chat.id)
            f_title = Sanitize.clean_text(forwarded_chat.title or "Channel", 60)
            ctx.user_data["state"] = {"step": "chan_add_link", "channel_id": f_id, "title": f_title}
            await update.message.reply_text(
                f"✅ Channel detect ho gaya: <b>{escape(f_title)}</b> (<code>{f_id}</code>)\n\n"
                f"Ab is channel ka <b>Private Invite Link</b> send karein:\n"
                f"Example: <code>https://t.me/+4iIOwBOzlg42NWY1</code>",
                parse_mode="HTML"
            )
            return

        # Check if user sent in "Channel_ID | Link" format
        if "|" in text:
            parts = [p.strip() for p in text.split("|")]
            link_part, id_part, title_part = "", "", ""
            for p in parts:
                if p.startswith("http://") or p.startswith("https://"):
                    link_part = p
                elif re.match(r"^-?\d{5,20}$", p) or p.startswith("@"):
                    id_part = p
                else:
                    title_part = p
            
            if not id_part or not link_part:
                await update.message.reply_text(
                    "❌ Sahi format me send karein:\n"
                    "<code>-100xxxxxxxxxx | https://t.me/+inviteLink</code>",
                    parse_mode="HTML"
                )
                return
            
            target = int(id_part) if id_part.startswith("-") and id_part[1:].isdigit() else id_part
            try:
                chat = await ctx.bot.get_chat(target)
                title = Sanitize.clean_text(chat.title or title_part or str(id_part), 60)
            except Exception as e:
                await update.message.reply_text(
                    f"❌ Bot ko channel ka access nahi mila. Bot ko us channel me pehle <b>Admin</b> banayein.\nError: <code>{escape(str(e))}</code>",
                    parse_mode="HTML"
                )
                return

            await Supa.insert("channels", {
                "channel_id": str(id_part), "link": link_part,
                "title": title, "is_mandatory": True,
                "verify_enabled": True, "is_active": True, "sort_order": 0
            })
            await audit(uid, "channel_add", str(id_part))
            ctx.user_data.pop("state", None)
            html_str = h2("✅ Private Channel Added") + quote(f"<b>{escape(title)}</b>\n<code>{id_part}</code>\nLink: {escape(link_part)}", cite="Gate")
            await send_card(ctx.bot, uid, html_str, main_menu(uid, is_adm))
            return

        # Check if user sent only private invite link
        if text.startswith("https://t.me/+") or "/joinchat/" in text:
            ctx.user_data["state"] = {"step": "chan_add_id", "link": text.strip()}
            await update.message.reply_text(
                "🔗 <b>Invite Link received!</b>\n\n"
                "Telegram bot se membership verify karne ke liye numeric <b>Channel ID</b> chahiye.\n\n"
                "👉 Apne private channel ki <b>ID send karein</b> (e.g. <code>-1002456789012</code>)\n"
                "<i>Ya us channel se koi bhi post bot ko forward karein!</i>",
                parse_mode="HTML"
            )
            return

        # Public channel handle
        handle = Sanitize.channel_handle(text)
        if not handle:
            await update.message.reply_text(
                "❌ Format invalid. Please send:\n"
                "• Public: <code>@MyChannel</code>\n"
                "• Private: <code>-100xxxxxxxxxx | https://t.me/+xxxx</code>",
                parse_mode="HTML"
            )
            return
        try:
            chat = await ctx.bot.get_chat(handle)
        except Exception as e:
            await update.message.reply_text(
                f"❌ Bot ko channel ka access nahi mila. Bot ko us channel me pehle <b>Admin</b> banayein.\nError: <code>{escape(str(e))}</code>",
                parse_mode="HTML"
            )
            return
        title = Sanitize.clean_text(chat.title or handle, 60)
        await Supa.insert("channels", {
            "channel_id": handle, "link": f"https://t.me/{handle.lstrip('@')}",
            "title": title, "is_mandatory": True,
            "verify_enabled": True, "is_active": True, "sort_order": 0
        })
        await audit(uid, "channel_add", handle)
        ctx.user_data.pop("state", None)
        html_str = h2("✅ Channel Added") + quote(f"<b>{escape(title)}</b>\n<code>{handle}</code>", cite="Gate")
        await send_card(ctx.bot, uid, html_str, main_menu(uid, is_adm))
        return

    if step == "chan_add_link":
        channel_id = state.get("channel_id")
        title = state.get("title") or "Channel"
        link = text.strip()
        if not link.startswith("http://") and not link.startswith("https://"):
            await update.message.reply_text("❌ Please enter a valid link starting with https:// (e.g. <code>https://t.me/+...</code>)", parse_mode="HTML"); return
        await Supa.insert("channels", {
            "channel_id": str(channel_id), "link": link,
            "title": title, "is_mandatory": True,
            "verify_enabled": True, "is_active": True, "sort_order": 0
        })
        await audit(uid, "channel_add", str(channel_id))
        ctx.user_data.pop("state", None)
        html_str = h2("✅ Private Channel Added") + quote(f"<b>{escape(title)}</b>\n<code>{channel_id}</code>\nLink: {escape(link)}", cite="Gate")
        await send_card(ctx.bot, uid, html_str, main_menu(uid, is_adm))
        return

    if step == "chan_add_id":
        link = state.get("link", "")
        # Check if message was forwarded from a channel (safe for PTB v20 & v21)
        forwarded_chat = extract_forwarded_chat(update.message)
        
        target_id = None
        if forwarded_chat:
            target_id = forwarded_chat.id
        elif re.match(r"^-?\d{5,20}$", text.strip()):
            target_id = int(text.strip())
        
        if not target_id:
            await update.message.reply_text("❌ Numeric Channel ID enter karein (e.g. <code>-1002456789012</code>) ya channel se koi post forward karein.", parse_mode="HTML"); return
        
        try:
            chat = await ctx.bot.get_chat(target_id)
            title = Sanitize.clean_text(chat.title or str(target_id), 60)
        except Exception as e:
            await update.message.reply_text(f"❌ Bot ko channel ka access nahi mila. Bot ko pehle us private channel me <b>Admin</b> banayein.\nError: <code>{escape(str(e))}</code>", parse_mode="HTML"); return
        
        await Supa.insert("channels", {
            "channel_id": str(target_id), "link": link,
            "title": title, "is_mandatory": True,
            "verify_enabled": True, "is_active": True, "sort_order": 0
        })
        await audit(uid, "channel_add", str(target_id))
        ctx.user_data.pop("state", None)
        html_str = h2("✅ Private Channel Added") + quote(f"<b>{escape(title)}</b>\n<code>{target_id}</code>\nLink: {escape(link)}", cite="Gate")
        await send_card(ctx.bot, uid, html_str, main_menu(uid, is_adm))
        return

    if step == "promo_add":
        cleaned = Sanitize.clean_text(text, 800)
        if not cleaned:
            await update.message.reply_text("❌ Promo text cannot be empty."); return
        await Supa.insert("promotions", {"text": cleaned, "is_active": True, "show_after_verify": True, "sort_order": 0})
        await audit(uid, "promo_add", cleaned[:60])
        ctx.user_data.pop("state", None)
        html_str = h2("✅ Promo Created") + quote("User verification ke baad ye promo dikhega.", cite="Promotions")
        await send_card(ctx.bot, uid, html_str, main_menu(uid, is_adm)); return

    if step == "set_welcome":
        cleaned = Sanitize.clean_text(text, 400)
        if not cleaned:
            await update.message.reply_text("❌ Welcome text cannot be empty."); return
        await set_setting("welcome_text", cleaned)
        await audit(uid, "set_welcome_text")
        ctx.user_data.pop("state", None)
        await update.message.reply_text("✅ Welcome message updated!", reply_markup=ReplyKeyboardRemove())
        await send_card(ctx.bot, uid, h2("⚙️ Admin Control Panel"), admin_home_kb()); return

    if step == "assign_key_user":
        kid = state.get("key_id")
        target_uid = Sanitize.user_id(text)
        if not target_uid:
            await update.message.reply_text("❌ Numeric Telegram User ID enter karein (e.g. 7782187283)."); return
        await Supa.update("keys", {"id": f"eq.{kid}"}, {"bound_user_id": target_uid})
        await audit(uid, "key_assign", str(kid), {"assigned_to": target_uid})
        ctx.user_data.pop("state", None)
        await update.message.reply_text(f"✅ Key #{kid} user {target_uid} ko assign kar di gayi hai.", reply_markup=ReplyKeyboardRemove())
        await send_card(ctx.bot, uid, h2("⚙️ Admin Control Panel"), admin_home_kb()); return

    if step == "user_search":
        clean_input = Sanitize.clean_text(text, 64).strip()
        ctx.user_data.pop("state", None)
        target_uid = None
        if clean_input.isdigit():
            target_uid = Sanitize.user_id(clean_input)
        else:
            term = clean_input.lstrip("@")
            rows = await Supa.select("users", {"select": "user_id", "username": f"ilike.{term}", "limit": "1"})
            if rows: target_uid = rows[0]["user_id"]
        if not target_uid:
            await update.message.reply_text("❌ User not found."); return
        msg = await update.message.reply_text("Loading user…")
        await render_admin_user(ctx.bot, msg.chat_id, msg.message_id, target_uid); return

    if step == "key_search":
        code = Sanitize.key_code(text)
        ctx.user_data.pop("state", None)
        if not code:
            await update.message.reply_text("❌ Invalid key format."); return
        rows = await Supa.select("keys", {"select": "id", "key_code": f"ilike.%{code}%", "limit": "1"})
        if not rows:
            await update.message.reply_text("❌ Key not found."); return
        msg = await update.message.reply_text("Loading key…")
        await render_admin_key_detail(ctx.bot, msg.chat_id, msg.message_id, rows[0]["id"]); return

    if step == "broadcast":
        ctx.user_data.pop("state", None)
        users = await Supa.select("users", {"select": "user_id", "is_blocked": "eq.false"})
        await update.message.reply_text(f"📢 Starting broadcast to {len(users)} users…")
        sent, failed = 0, 0
        for u in users:
            target = u.get("user_id")
            if not target: continue
            try:
                res = await safe_send(ctx.bot, target, text, parse_mode="HTML")
                if res: sent += 1
                else: failed += 1
                await asyncio.sleep(0.04)  # Rate limiting ~25 msgs/sec
            except Exception:
                failed += 1
        await update.message.reply_text(f"✅ Broadcast Finished!\nSent: <b>{sent}</b> | Failed: <b>{failed}</b>",
                                        parse_mode="HTML", reply_markup=ReplyKeyboardRemove())
        await send_card(ctx.bot, uid, h2("⚙️ Admin Control Panel"), admin_home_kb())
        await audit(uid, "broadcast_sent", str(sent), {"failed": failed})
        return

    ctx.user_data.pop("state", None)
    await update.message.reply_text("State cleared.", reply_markup=ReplyKeyboardRemove())
    await send_card(ctx.bot, uid, h2("🏠 Main Menu"), home_inline_kb(uid, is_adm))

# ─── Render Web Service Health Check Server (For UptimeRobot) ───
_web_runner = None

async def start_health_server():
    global _web_runner
    try:
        from aiohttp import web
        health_app = web.Application()

        async def handle_ping(request):
            return web.Response(text="Bot is running! 🚀 Status: 200 OK", status=200, content_type="text/plain")

        health_app.router.add_get("/", handle_ping)
        health_app.router.add_get("/health", handle_ping)
        health_app.router.add_get("/ping", handle_ping)

        port = int(os.getenv("PORT", "8080"))
        _web_runner = web.AppRunner(health_app)
        await _web_runner.setup()
        site = web.TCPSite(_web_runner, "0.0.0.0", port)
        await site.start()
        log.info("HTTP Health Check server listening on 0.0.0.0:%s (Render + UptimeRobot ready)", port)
    except Exception as e:
        log.warning("Could not start health check server (benign if port occupied): %s", e)

# ─── Lifecycle ────────────────────────────────────────────────
async def post_init(app: Application):
    await app.bot.set_my_commands([
        BotCommand("start", "Main menu & Dashboard"),
        BotCommand("setkey", "Bind your access key"),
        BotCommand("id", "Check your Telegram ID"),
        BotCommand("help", "Help & Commands guide"),
        BotCommand("cancel", "Cancel current operation"),
    ])
    log.info("Bot started successfully. Owners=%s, Rich buttons=%s", OWNER_IDS, USE_RICH_BUTTONS)
    await start_health_server()

async def post_shutdown(app: Application):
    await Supa.close()
    await rich_close()
    global _fb_session
    if _fb_session and not _fb_session.closed:
        await _fb_session.close()
    global _web_runner
    if _web_runner:
        try: await _web_runner.cleanup()
        except Exception: pass

async def global_error_handler(update: object, context: ContextTypes.DEFAULT_TYPE):
    if isinstance(context.error, Conflict):
        log.warning("Conflict error: terminated by another getUpdates instance (only run 1 bot instance).")
        return
    log.error("Unhandled exception processing update: %s", context.error, exc_info=context.error)
    if isinstance(update, Update):
        if update.callback_query:
            try: await update.callback_query.answer("⚠️ An error occurred, please try again", show_alert=True)
            except Exception: pass
        elif update.effective_message:
            try: await update.effective_message.reply_text("⚠️ Kuch gadbad hui. Kripya dobara try karein.")
            except Exception: pass

def main():
    app = (
        Application.builder()
        .token(BOT_TOKEN)
        .concurrent_updates(32)
        .connection_pool_size(40)
        .pool_timeout(30.0)
        .connect_timeout(30.0)
        .read_timeout(30.0)
        .write_timeout(30.0)
        .post_init(post_init)
        .post_shutdown(post_shutdown)
        .build()
    )
    app.add_error_handler(global_error_handler)
    app.add_handler(CommandHandler("start", cmd_start))
    app.add_handler(CommandHandler("help", cmd_help))
    app.add_handler(CommandHandler("id", cmd_id))
    app.add_handler(CommandHandler("cancel", cmd_cancel))
    app.add_handler(CommandHandler("setkey", cmd_setkey))
    app.add_handler(CommandHandler("admin", cmd_admin))
    app.add_handler(CommandHandler("finduser", cmd_finduser))
    app.add_handler(CommandHandler("findkey", cmd_findkey))
    app.add_handler(CallbackQueryHandler(on_callback))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, on_message))
    log.info("Polling Telegram servers with 32 concurrent pipeline workers…")
    app.run_polling(drop_pending_updates=True, allowed_updates=["message", "callback_query"])

if __name__ == "__main__":
    main()
