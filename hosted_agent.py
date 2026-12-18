"""FreeToken Scout - Agentverse hosted single-file agent.
Paste this whole file into the Agentverse hosted agent editor.
Dependencies: uagents, uagents-core (add in editor if prompted).
Optional secret: AGENT_SEED (if unset, Agentverse manages identity).
"""
import asyncio, hashlib, os, threading, urllib.request
from collections import OrderedDict
from uuid import uuid4

import json
import re
import time
import urllib.request
from datetime import datetime, timedelta, timezone
from urllib.parse import parse_qsl, urlencode, urlsplit, urlunsplit

FEED_URL = "https://hao.bx9y.com.cn/api/token-deals?page=1&limit=100"
FEED_LABEL = "hao.bx9y.com.cn token-deals feed"
FETCH_TIMEOUT_SECONDS = 6.0
CACHE_TTL_SECONDS = 600.0  # 10 minutes
MAX_RESULTS = 5
MAX_REPLY_CHARS = 2400

# Query params that exist only to credit a referrer; always stripped so the
# claim links we hand out are clean. Functional params are kept.
_TRACKING_PARAMS = {
    "ref", "referrer", "referral", "invite", "inviter", "invite_code",
    "invitecode", "icode", "refcode", "ref_code", "referral_code",
    "aff", "affiliate", "aff_id", "partner", "promo_ref", "from_user",
    "spm", "scm",
}

MODEL_FAMILIES = {
    "DeepSeek": ("deepseek",),
    "GLM": ("glm", "zhipu", "智谱"),
    "Gemini": ("gemini",),
    "GPT": ("gpt", "openai", "chatgpt"),
    "Claude": ("claude", "anthropic"),
    "Qwen": ("qwen", "通义", "千问"),
    "Kimi": ("kimi", "moonshot", "月之暗面"),
    "Llama": ("llama",),
    "Mistral": ("mistral",),
    "MiniMax": ("minimax",),
    "Grok": ("grok",),
}

_NO_CARD_PATTERNS = (
    "no card", "no-card", "without a card", "without card",
    "no credit card", "without a credit card", "no payment method",
    "without payment", "免绑卡", "不用绑卡", "无需绑卡", "无卡",
)
_CARD_REQUIRED_MARKERS = (
    "credit card required", "card required", "requires a card",
    "requires credit card", "payment method required",
    "需要绑卡", "需绑卡", "绑定信用卡", "绑信用卡",
)
_NO_CARD_DEAL_MARKERS = (
    "免绑卡", "无需绑卡", "不用绑卡", "no card required",
    "no credit card required", "without a card",
)
_CHINA_MARKERS = ("china", "chinese", "domestic", "cn", "国内", "中国", "大陆")
_INTL_MARKERS = ("international", "global", "intl", "overseas", "海外", "国际", "国外")
_URGENCY_PATTERNS = (
    "expires soonest", "expiring soonest", "soonest expiry", "expire soon",
    "expiring soon", "urgent", "快过期", "最快过期", "即将过期",
)

# Used only when the live feed is unreachable/empty. Quotas are the well-known
# published free-tier figures; nothing here is invented per-request.
FALLBACK_DEALS = [
    {
        "provider": "Google AI Studio",
        "title": "Gemini API free tier",
        "url": "https://aistudio.google.com",
        "quota": "Free tier for Gemini Flash / Flash-Lite models",
        "models": ["Gemini"],
        "region": "international",
        "quality": "high",
        "expires_at": None,
        "requires_card": False,
    },
    {
        "provider": "OpenRouter",
        "title": "Free models",
        "url": "https://openrouter.ai",
        "quota": "50 free-model requests/day",
        "models": ["multiple free models"],
        "region": "international",
        "quality": "medium",
        "expires_at": None,
        "requires_card": False,
    },
    {
        "provider": "Cloudflare Workers AI",
        "title": "Workers AI free allocation",
        "url": "https://developers.cloudflare.com/workers-ai",
        "quota": "10,000 Neurons/day",
        "models": ["open models"],
        "region": "international",
        "quality": "medium",
        "expires_at": None,
        "requires_card": False,
    },
    {
        "provider": "Z.AI",
        "title": "GLM Flash free tier",
        "url": "https://z.ai",
        "quota": "Free GLM Flash access",
        "models": ["GLM Flash"],
        "region": "international",
        "quality": "medium",
        "expires_at": None,
        "requires_card": False,
    },
    {
        "provider": "AMD TokenFactory",
        "title": "Free DeepSeek / GLM quota",
        "url": "https://developer.amd.com.cn",
        "quota": "Free daily quota for DeepSeek and GLM models",
        "models": ["DeepSeek", "GLM"],
        "region": "china",
        "quality": "medium",
        "expires_at": None,
        "requires_card": False,
    },
]

_cache: dict = {"fetched_mono": None, "deals": None, "fetched_at": None}


def clear_cache() -> None:
    _cache.update(fetched_mono=None, deals=None, fetched_at=None)


def clean_url(url: str) -> str:
    """Strip referral/affiliate/tracking query params, keep functional ones."""
    if not url or not isinstance(url, str):
        return ""
    try:
        parts = urlsplit(url.strip())
    except ValueError:
        return url.strip()
    if not parts.scheme or not parts.netloc:
        return url.strip()
    kept = [
        (k, v) for k, v in parse_qsl(parts.query, keep_blank_values=True)
        if k.lower() not in _TRACKING_PARAMS and not k.lower().startswith("utm_")
        and "{" not in v and "}" not in v  # drop unfilled feed placeholders
    ]
    return urlunsplit((parts.scheme, parts.netloc, parts.path, urlencode(kept), ""))


def _parse_expiry(value) -> datetime | None:
    if value in (None, "", 0):
        return None
    if isinstance(value, (int, float)):
        ts = value / 1000.0 if value > 1e11 else float(value)
        try:
            return datetime.fromtimestamp(ts, tz=timezone.utc)
        except (OverflowError, OSError, ValueError):
            return None
    text = str(value).strip()
    if not text:
        return None
    try:
        return datetime.fromtimestamp(float(text), tz=timezone.utc)
    except ValueError:
        pass
    iso = text.replace("Z", "+00:00")
    try:
        parsed = datetime.fromisoformat(iso)
    except ValueError:
        for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d", "%Y/%m/%d"):
            try:
                parsed = datetime.strptime(text, fmt)
                break
            except ValueError:
                continue
        else:
            return None
    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=timezone.utc)
    return parsed


def _quality_score(value) -> float:
    if isinstance(value, (int, float)):
        return float(value)
    text = str(value or "").strip().lower()
    if not text:
        return 0.0
    try:
        return float(text)
    except ValueError:
        pass
    return {"high": 3.0, "good": 2.5, "medium": 2.0, "mid": 2.0,
            "low": 1.0, "高": 3.0, "中": 2.0, "低": 1.0,
            # Grades used by the live feed.
            "上上品": 5.0, "上品": 4.0, "中品": 3.0,
            "下品": 2.0, "下下品": 1.0}.get(text, 0.0)


def _as_text_list(value) -> list[str]:
    if isinstance(value, list):
        return [str(v).strip() for v in value if str(v).strip()]
    if isinstance(value, str) and value.strip():
        cleaned = value.strip().strip("[]")
        return [p.strip().strip("'\"") for p in re.split(r"[,/、;]", cleaned)
                if p.strip().strip("'\"")]
    return []


def normalize_deal(raw: dict) -> dict | None:
    if not isinstance(raw, dict):
        return None
    provider = str(raw.get("provider") or raw.get("name") or "").strip()
    title = str(raw.get("title") or raw.get("description") or "").strip()
    # url is the claim/signup page; call_url is the API base URL, so it is
    # only a fallback for the claim link.
    url = clean_url(str(raw.get("url") or raw.get("link") or raw.get("call_url") or ""))
    if not (provider or title) or not url:
        return None
    requires_card = None
    for key in ("requires_card", "card_required", "needs_card", "require_card"):
        if key in raw and raw[key] is not None:
            requires_card = bool(raw[key])
            break
    if requires_card is None:
        blob = " ".join(str(raw.get(k) or "") for k in
                        ("title", "quota", "requirements", "note", "summary")).lower()
        if any(marker in blob for marker in _NO_CARD_DEAL_MARKERS):
            requires_card = False
        elif any(marker in blob for marker in _CARD_REQUIRED_MARKERS):
            requires_card = True
    return {
        "provider": provider or title,
        "title": title,
        "url": url,
        "quota": str(raw.get("quota") or raw.get("amount") or "").strip(),
        "models": _as_text_list(raw.get("models") or raw.get("model")),
        "region": str(raw.get("region") or "").strip(),
        "quality": _quality_score(raw.get("quality") or raw.get("score")),
        "expires_at": _parse_expiry(raw.get("expires_at") or raw.get("expiry") or raw.get("deadline")),
        "is_expired": bool(raw.get("is_expired") or raw.get("expired")),
        "is_invalid": bool(raw.get("is_invalid") or raw.get("invalid")
                           or raw.get("is_hidden")),
        "requires_card": requires_card,
        "category": str(raw.get("category") or "token").strip().lower(),
        "verified_at": _parse_expiry(raw.get("verified_at")),
        "verify_stale": bool(raw.get("verify_stale")),
    }


def fetch_live_deals(timeout: float = FETCH_TIMEOUT_SECONDS) -> list[dict]:
    """GET the token-deals feed. Raises on any failure; caller falls back."""
    request = urllib.request.Request(
        FEED_URL,
        headers={"User-Agent": "FreeTokenScout/1.0", "Accept": "application/json"},
    )
    with urllib.request.urlopen(request, timeout=timeout) as response:
        payload = json.loads(response.read().decode("utf-8", "replace"))
    raw_deals = payload.get("deals") if isinstance(payload, dict) else payload
    if not isinstance(raw_deals, list):
        raise ValueError("unexpected feed shape: no deals[] list")
    deals = [d for d in (normalize_deal(r) for r in raw_deals) if d]
    if not deals:
        raise ValueError("feed returned no usable deals")
    return deals


def get_deals(fetcher=None) -> tuple[list[dict], bool, datetime]:
    """Return (deals, is_fallback, fetched_at_utc). Cached for 10 minutes."""
    now_mono = time.monotonic()
    if (
        _cache["deals"] is not None
        and _cache["fetched_mono"] is not None
        and now_mono - _cache["fetched_mono"] < CACHE_TTL_SECONDS
    ):
        return _cache["deals"], False, _cache["fetched_at"]
    fetched_at = datetime.now(timezone.utc)
    try:
        deals = (fetcher or fetch_live_deals)()
        if not deals:
            raise ValueError("empty deal list")
    except Exception:
        return [normalize_deal(d) for d in FALLBACK_DEALS], True, fetched_at
    _cache.update(fetched_mono=now_mono, deals=deals, fetched_at=fetched_at)
    return deals, False, fetched_at


def parse_intent(query: str, history: list[str] | None = None) -> dict:
    """Merge intent across turns. A model named in the latest turn replaces
    earlier model choices (so 'only GLM' refines a DeepSeek search);
    no-card / region / urgency constraints accumulate."""
    history = [h for h in (history or []) if isinstance(h, str) and h.strip()]
    current = (query or "").lower()
    combined = " ".join(history).lower() + " " + current

    def families_in(text: str) -> list[str]:
        return [name for name, keys in MODEL_FAMILIES.items()
                if any(k in text for k in keys)]

    models = families_in(current) or families_in(combined)

    exclude_china = any(p in combined for p in (
        "no chinese", "not chinese", "no china", "non-chinese",
        "不要国内", "不要中国", "非国内",
    ))
    region = None
    if exclude_china:
        region = "international"
    elif any(p in combined for p in ("domestic", "in china", "chinese sites",
                                      "china only", "国内", "中国大陆")):
        region = "china"
    elif any(p in combined for p in ("international", "global", "overseas",
                                      "outside china", "海外", "国际")):
        region = "international"

    window_hours = None
    m = re.search(r"(?:next|within|in the next)\s+(\d+)\s*(hour|day|week)s?", combined)
    if m:
        n = int(m.group(1))
        window_hours = n * {"hour": 1, "day": 24, "week": 168}[m.group(2)]
    elif "48 hours" in combined or "48小时" in combined:
        window_hours = 48
    english_only = any(p in combined for p in
                       ("english only", "english-only", "no chinese text"))
    country = None
    m = re.search(r"(?:from|in|usable in|based in)\s+([a-z][a-z ]{2,24}?)(?:[,.;]|$| no | english| without)", combined)
    if m and m.group(1).strip() not in ("china", "the next"):
        country = m.group(1).strip().title()
    if country or english_only:
        region = region or "international"
        exclude_china = exclude_china or bool(country) or english_only
    return {
        "models": models,
        "no_card": any(p in combined for p in _NO_CARD_PATTERNS),
        "region": region,
        "exclude_china": exclude_china,
        "urgency": any(p in combined for p in _URGENCY_PATTERNS) or window_hours is not None,
        "window_hours": window_hours,
        "english_only": english_only,
        "country": country,
        "want_cloud": any(p in combined for p in ("vps", "cloud server", "domain", "vpn")),
    }


def _is_china_deal(deal: dict) -> bool:
    region = deal["region"].lower()
    if any(m in region for m in _CHINA_MARKERS):
        return True
    host = urlsplit(deal["url"]).netloc.lower()
    return host.endswith(".cn") or ".com.cn" in host


def _is_intl_deal(deal: dict) -> bool:
    region = deal["region"].lower()
    if any(m in region for m in _INTL_MARKERS):
        return True
    return bool(region) and not _is_china_deal(deal)


def _model_match_score(deal: dict, families: list[str]) -> int:
    """2 = family named in models[], 1 = mentioned in provider/title, 0 = no."""
    if not families:
        return 1
    models_blob = " ".join(deal["models"]).lower()
    text_blob = f"{deal['provider']} {deal['title']}".lower()
    best = 0
    for family in families:
        keys = MODEL_FAMILIES[family]
        if any(k in models_blob for k in keys):
            best = max(best, 2)
        elif any(k in text_blob for k in keys):
            best = max(best, 1)
    return best


def filter_and_rank(deals: list[dict], intent: dict, now: datetime) -> list[dict]:
    kept = []
    for deal in deals:
        if deal["is_expired"] or deal["is_invalid"]:
            continue
        if deal["expires_at"] is not None and deal["expires_at"] <= now:
            continue
        if not intent.get("want_cloud") and deal.get("category", "token") not in ("token", ""):
            continue
        if intent.get("window_hours") is not None:
            if deal["expires_at"] is None or deal["expires_at"] > now + timedelta(hours=intent["window_hours"]):
                continue
        score = _model_match_score(deal, intent["models"])
        if intent["models"] and score == 0:
            continue
        if intent["no_card"] and deal["requires_card"]:
            continue
        if intent["exclude_china"] and _is_china_deal(deal):
            continue
        if intent["region"] == "china" and _is_intl_deal(deal):
            continue
        if intent["region"] == "international" and _is_china_deal(deal):
            continue
        kept.append((score, deal))

    far_future = datetime(9999, 1, 1, tzinfo=timezone.utc)
    epoch = datetime(1970, 1, 1, tzinfo=timezone.utc)

    def sort_key(item):
        score, deal = item
        expiry = deal["expires_at"]
        if intent["urgency"]:
            # Soonest expiry first; no-expiry deals last.
            expiry_key = (expiry or far_future).timestamp()
        else:
            # Later expiry (more time to claim) first; no-expiry counts as best.
            expiry_key = -(expiry or far_future).timestamp()
        card_key = 0 if (intent["no_card"] and deal["requires_card"] is False) else 1
        return (card_key, -score, -deal["quality"], expiry_key, deal["provider"].lower())

    kept.sort(key=sort_key)
    return [deal for _, deal in kept[:MAX_RESULTS]]


def _clip(text: str, limit: int) -> str:
    text = " ".join(str(text).split())
    return text if len(text) <= limit else text[: limit - 1].rstrip() + "…"


def format_reply(results: list[dict], intent: dict, *, is_fallback: bool,
                 fetched_at: datetime) -> str:
    stamp = fetched_at.strftime("%Y-%m-%d %H:%M UTC")
    if is_fallback:
        source_line = f"Source: fallback curated list, live feed unavailable (checked {stamp})."
    else:
        source_line = f"Source: {FEED_LABEL}, fetched {stamp}."

    wanted = []
    if intent["models"]:
        wanted.append("/".join(intent["models"]))
    if intent["no_card"]:
        wanted.append("no card")
    if intent["region"]:
        wanted.append(intent["region"])
    header = "FreeToken Scout"
    if wanted:
        header += f" — free credits matching: {', '.join(wanted)}"

    lines = [f"### {header}", source_line]
    if intent.get("country"):
        lines.append(f"Region filter: global/non-China listings only; eligibility in {intent['country']} is not verified per deal - check the claim page.")
    if intent["no_card"]:
        lines.append("Card status is shown per deal; 'not stated in feed' is NOT a no-card promise.")
    lines.append("")
    if not results:
        if intent.get("window_hours") is not None:
            lines.append(
                f"No offers with a feed-listed expiry in the next {intent['window_hours']} hours. "
                "Offers with no expiry date in the feed are excluded from this window, not assumed to expire soon."
            )
        else:
            lines.append(
                "No live offers match those constraints right now. "
                "Try dropping a filter (e.g. another model family or region)."
            )
    def clean(text):
        text = str(text or "")
        if intent.get("english_only"):
            text = re.sub(r"[\u4e00-\u9fff\u3000-\u30ff\uff00-\uffef]+", " ", text)
            text = " ".join(text.split()).strip(" -:·,")
        return text

    for i, deal in enumerate(results, 1):
        title = _clip(clean(deal["title"]) or clean(deal["quota"]) or "Free credits (original listing in Chinese)", 90)
        lines.append(f"{i}. **{_clip(clean(deal['provider']) or deal['provider'], 40)}** — {title}")
        details = []
        quota = clean(deal["quota"])
        if quota and quota.lower() not in title.lower():
            details.append(f"Quota: {_clip(quota, 80)}")
        if deal["models"]:
            details.append("Models: " + _clip(clean(", ".join(deal["models"][:4])), 70))
        if deal["region"]:
            details.append(f"Region: {_clip(clean(deal['region']), 24)}")
        if deal["expires_at"] is not None:
            details.append("Expires: " + deal["expires_at"].strftime("%Y-%m-%d"))
        else:
            details.append("Expires: not listed in feed (unverified)")
        if deal.get("verified_at") is not None and not deal.get("verify_stale"):
            details.append("Feed-verified " + deal["verified_at"].strftime("%Y-%m-%d"))
        elif deal.get("verified_at") is not None:
            details.append("Feed check stale (" + deal["verified_at"].strftime("%Y-%m-%d") + ")")
        else:
            details.append("Unverified in feed")
        if deal["requires_card"] is False:
            details.append("Card: none required (per feed)")
        elif deal["requires_card"] is True:
            details.append("Card: required (per feed)")
        else:
            details.append("Card: not stated in feed")
        lines.append("   " + " · ".join(details))
        lines.append(f"   Claim: {deal['url']}")
    lines.append("")
    lines.append("Refine: 'only GLM', 'no Chinese sites, English only', or 'what expires in the next 48 hours?'")
    reply = "\n".join(lines)
    if len(reply) > MAX_REPLY_CHARS:
        reply = reply[: MAX_REPLY_CHARS - 1].rstrip() + "…"
    return reply


def run_specialist_task(query: str, history: list[str] | None = None,
                        fetcher=None, now: datetime | None = None) -> str:
    """Answer one user turn. history = prior user texts, oldest first."""
    now = now or datetime.now(timezone.utc)
    intent = parse_intent(query or "", history)
    deals, is_fallback, fetched_at = get_deals(fetcher=fetcher)
    results = filter_and_rank(deals, intent, now)
    return format_reply(results, intent, is_fallback=is_fallback,
                        fetched_at=fetched_at)

# --- uAgents chat-protocol wiring (hosted) ---
from uagents import Agent, Context, Protocol
from uagents_core.contrib.protocols.chat import (
    ChatAcknowledgement, ChatMessage, EndSessionContent,
    StartSessionContent, TextContent, chat_protocol_spec,
)

SLA_SECONDS = 15.0
_histories = OrderedDict()

def _history(sender):
    return list(_histories.get(sender, []))

def _remember(sender, text):
    if not sender:
        return
    turns = (_history(sender) + [text[:600]])[-6:]
    _histories[sender] = turns
    while len(_histories) > 256:
        _histories.popitem(last=False)

async def handle_query(user_text, sender="local"):
    text = (user_text or "").strip()
    if not text:
        return ""
    try:
        reply = await asyncio.wait_for(
            asyncio.to_thread(run_specialist_task, text, _history(sender)),
            timeout=SLA_SECONDS,
        )
    except asyncio.TimeoutError:
        return ("### FreeToken Scout\nThe live deals feed is slower than my "
                "15-second reply budget, so I stopped early rather than hang. "
                "Please ask again - the feed is cached for 10 minutes once it responds.")
    except Exception:
        return "### FreeToken Scout\nSomething went wrong checking live offers. Please retry in a few seconds."
    _remember(sender, text)
    return reply

_seed = os.getenv("AGENT_SEED", "").strip()
agent = Agent(name="freetoken-scout", seed=_seed) if _seed else Agent(name="freetoken-scout")
chat = Protocol(spec=chat_protocol_spec)

@chat.on_message(ChatMessage)
async def on_chat(ctx: Context, sender: str, msg: ChatMessage):
    await ctx.send(sender, ChatAcknowledgement(
        timestamp=datetime.now(timezone.utc), acknowledged_msg_id=msg.msg_id))
    texts = []
    for item in msg.content:
        if isinstance(item, (StartSessionContent, EndSessionContent)):
            continue
        if getattr(item, "type", "") == "text" and getattr(item, "text", "").strip():
            texts.append(item.text.strip())
    user_text = "\n".join(texts).strip()
    if not user_text:
        return
    reply = await handle_query(user_text, sender=sender)
    await ctx.send(sender, ChatMessage(
        timestamp=datetime.now(timezone.utc), msg_id=uuid4(),
        content=[TextContent(type="text", text=reply)]))

@chat.on_message(ChatAcknowledgement)
async def on_ack(ctx: Context, sender: str, msg: ChatAcknowledgement):
    ctx.logger.info(f"ack for {msg.acknowledged_msg_id}")

agent.include(chat, publish_manifest=True)

if __name__ == "__main__":
    agent.run()
