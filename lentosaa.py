#!/usr/bin/env python3
"""Suomen lentosää. Kahdentoista EF-kentän METAR- ja TAF-vertailu.

    python lentosaa.py
    python lentosaa.py --seuraa
    python lentosaa.py --verkkoon --tulos public/index.html

Python 3.10+ ja verkkoyhteys. Verkkoversio hakee säät myös selaimessa.
Pidä verkkoversion meteomaatti-*.png-kuvakkeet tämän tiedoston vieressä.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import shutil
import sys
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, field, replace
from datetime import date, datetime, timedelta, timezone
from html import escape
from html.parser import HTMLParser
from http.client import HTTPException
from pathlib import Path
from tempfile import NamedTemporaryFile
from urllib.error import HTTPError
from urllib.parse import quote, urlencode, urljoin
from urllib.request import Request, urlopen
from xml.etree import ElementTree as ET
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError

UTC = timezone.utc
DAY = timedelta(days=1)
# Cover a rolling 24-hour browser view between successive Pages publications.
OPS_LOOKAHEAD = 2 * DAY
MAX_METAR_AGE = timedelta(minutes=90)
MAX_PIB_AGE = timedelta(minutes=90)
HOUR = timedelta(hours=1)
HALF_HOUR = timedelta(minutes=30)
TREND_WINDOW = 8 * HOUR
AIRPORTS = {
    "EFKU": "Kuopio",
    "EFJY": "Jyväskylä",
    "EFTP": "Tampere-Pirkkala",
    "EFRO": "Rovaniemi",
    "EFOU": "Oulu",
    "EFPO": "Pori",
    "EFVA": "Vaasa",
    "EFTU": "Turku",
    "EFHK": "Helsinki-Vantaa",
    "EFUT": "Utti",
    "EFJO": "Joensuu",
    "EFHA": "Halli",
}
FOCUS = ("EFKU", "EFTP", "EFJY", "EFRO")
FIELD_PRIORITY = {code: i for i, code in enumerate((*FOCUS, "EFHA", "EFOU", "EFUT"))}
AWC = "https://aviationweather.gov"
AIP = "https://www.ais.fi/eaip/"
PIB = "https://www.ais.fi/bulletins/efinen.htm"
SUP = "https://www.ais.fi/aipsup/AipSup_en.htm"
PORI_SUP = "https://www.ais.fi/aipsup/Sup/S2026/EF_SUP_A_2026_109_en.pdf"
RNP = {
    "EFHA": {"26": (400, 1400), "08": (500, 1200)},
    "EFHK": {
        "04L": (300, 1000),
        "04R": (300, 1000),
        "22R": (300, 1000),
        "33": (300, 1400),
        "15": (400, 1000),
        "22L": (400, 1000),
    },
    "EFJO": {"28": (300, 1000), "10": (400, 1400)},
    "EFJY": {"30": (400, 1000), "12": (500, 1200)},
    "EFKU": {"15": (300, 1400), "33": (300, 1000)},
    "EFOU": {"12": (300, 800), "30": (300, 800)},
    "EFPO": {"12": (300, 1500), "30": (300, 800)},
    "EFRO": {"21": (300, 1000), "03": (400, 1000)},
    "EFTP": {"06": (300, 1000), "24": (400, 1000)},
    "EFTU": {"26": (300, 1000), "08": (400, 1400)},
    "EFUT": {"07": (300, 1200), "25": (300, 1000)},
    "EFVA": {"16": (300, 1000), "34": (300, 1400)},
}
ILS_LIMIT = (200, 550)
UNKNOWN = -1
KEEP = -2  # A change group omits this element; inherit it from the prevailing forecast.
# A distinct value preserves the difference between BKN050 and no reported ceiling.
NO_CEILING = 100_000


def ceiling_score(value):
    return 5000 if value == NO_CEILING else value


class SourceError(Exception):
    """The source did not return usable data."""


def fetch(url: str) -> bytes:
    request = Request(url, headers={"User-Agent": "SuomenLentosaa/3.1 (aviation weather comparison)"})
    for attempt in range(3):
        try:
            with urlopen(request, timeout=22) as reply:
                return reply.read()
        except (OSError, HTTPException) as exc:
            retryable = not isinstance(exc, HTTPError) or exc.code in (408, 429, 500, 502, 503, 504)
            if attempt == 2 or not retryable:
                raise SourceError(f"{url.split('?')[0]} ({exc})") from exc
            time.sleep(2**attempt)
    raise AssertionError("unreachable")


@dataclass(frozen=True)
class Weather:
    ceiling: int
    visibility: int
    # Display provenance. Scoring and numerical weather comparisons use the two limits above.
    sky: str | None = field(default=None, compare=False)

    def changed(self, patch: Weather) -> Weather:
        ceiling = self.ceiling if patch.ceiling == KEEP else patch.ceiling
        visibility = self.visibility if patch.visibility == KEEP else patch.visibility
        sky = self.sky if patch.ceiling == KEEP else patch.sky
        if sky == "CAVOK" and (
            visibility < 10000 or (patch.ceiling == KEEP and (patch.visibility != KEEP or patch.sky == ""))
        ):
            sky = None
        return Weather(ceiling, visibility, sky)

    @property
    def known(self):
        return self.ceiling >= 0 and self.visibility >= 0

    @property
    def cavok(self):
        return self.sky == "CAVOK" and self.ceiling == NO_CEILING and self.visibility >= 10000

    def worse(self, other: Weather) -> Weather:
        ceiling = min((self.ceiling, other.ceiling), key=lambda h: (h == NO_CEILING, h))
        sky = self.sky if self.sky == other.sky else None
        if ceiling == NO_CEILING and not sky:
            labels = {w.sky for w in (self, other) if w.ceiling == ceiling and w.sky and w.sky != "CAVOK"}
            sky = labels.pop() if len(labels) == 1 else None
        return Weather(ceiling, min(self.visibility, other.visibility), sky)


MISSING = Weather(UNKNOWN, UNKNOWN)
CLOUD = re.compile(r"(FEW|SCT|BKN|OVC|VV|///)(\d{3}|///)(?:CB|TCU|///)?")
VIS = re.compile(r"(\d{4})(NDV|N|NE|E|SE|S|SW|W|NW)?")
PHENOMENON = re.compile(
    r"(?:[+-]|VC)?(?:MI|PR|BC|DR|BL|SH|TS|FZ)?"
    r"(?:DZ|RA|SN|SG|IC|PL|GR|GS|UP|BR|FG|FU|VA|DU|SA|HZ|PY|PO|SQ|FC|SS|DS|TS|SH)+"
)


def decode_weather(tokens, *, prevailing_only=False) -> Weather:
    """Decode Finnish metric TAC. Runway visual range and remarks are separate elements."""
    heights = []
    visibilities = []
    sky_tokens = []
    significant_weather = False
    for token in tokens:
        if token in {"RMK", "NOSIG", "BECMG", "TEMPO", "INTER"} or token.startswith("PROB"):
            break
        if token == "CAVOK":
            sky_tokens.append(token)
            visibilities.append(10000)
        elif token in {"NSC", "NCD", "SKC", "CLR"}:
            sky_tokens.append(token)
        elif match := CLOUD.fullmatch(token):
            cover, height = match.groups()
            sky_tokens.append(token)
            if cover == "///" or (cover in {"BKN", "OVC", "VV"} and height == "///"):
                heights.append(UNKNOWN)
            elif cover in {"BKN", "OVC", "VV"}:
                heights.append(int(height) * 100)
        elif token.startswith(("BKN", "OVC", "VV", "///CB", "///TCU")):
            heights.append(UNKNOWN)
        elif match := VIS.fullmatch(token):
            if prevailing_only and (visibilities or match[2] not in (None, "NDV")):
                continue
            value = int(match[1])
            visibilities.append(10000 if value == 9999 else value)
        elif token in ("////", "////NDV"):
            if not prevailing_only or not visibilities:
                visibilities.append(UNKNOWN)
        elif PHENOMENON.fullmatch(token):
            significant_weather = True
    ceiling = min(heights) if heights else (NO_CEILING if sky_tokens else KEEP)
    visibility = min(visibilities, default=KEEP)
    # Only the actual CAVOK code can suppress visibility. A weather-only TAF change
    # may invalidate an inherited CAVOK even when it supplies neither height nor visibility.
    if "CAVOK" in sky_tokens and (len(sky_tokens) > 1 or significant_weather or visibility < 10000):
        sky_tokens = [token for token in sky_tokens if token != "CAVOK"]
    sky = " ".join(sky_tokens) if ceiling == NO_CEILING else None
    if significant_weather and not sky:
        sky = ""
    return Weather(ceiling, visibility, sky)


COLORS = ("Punainen", "Oranssi", "Keltainen", "Vihreä")


def category(w: Weather):
    if 0 <= w.ceiling <= 100 or 0 <= w.visibility <= 549:
        return 0
    if not w.known:
        return None
    if w.ceiling <= 200 or w.visibility <= 1049:
        return 1
    if w.ceiling <= 300:
        return 2
    return 3 if w.ceiling >= 400 and w.visibility >= 1050 else None


def utc(value: str) -> datetime:
    if not value:
        raise SourceError("AWC:n sanomasta puuttuu aikaleima")
    return datetime.fromisoformat(value.replace("Z", "+00:00")).astimezone(UTC)


@dataclass(frozen=True)
class Observation:
    at: datetime
    weather: Weather
    raw: str

    @property
    def revision(self):
        return self.at, " COR " in self.raw

    @property
    def prevailing_visibility(self):
        body = self.raw.upper().rstrip("=").split()
        return decode_weather(body, prevailing_only=True).visibility


@dataclass(frozen=True)
class Change:
    kind: str
    start: datetime
    end: datetime
    weather: Weather
    wind_group: str | None = None


@dataclass(frozen=True)
class Forecast:
    issued: datetime
    start: datetime
    end: datetime
    raw: str
    base: Weather
    changes: tuple[Change, ...]
    problem: str = ""
    base_wind: str | None = None

    @property
    def effective(self):
        return max(self.issued, self.start)

    @property
    def revision(self):
        words = self.raw.rstrip("=").split()
        return self.issued, ("CNL" in words or "NIL" in words), "COR" in words, "AMD" in words

    def weather_at(self, when: datetime) -> Weather:
        """Apply the dashboard's planning rules separately to ceiling and visibility."""
        prevailing = self.base
        for g in self.changes:
            if when < g.start:
                continue
            if g.kind == "FM":
                prevailing = MISSING.changed(g.weather)
            elif g.kind == "BECMG":
                target = prevailing.changed(g.weather)
                prevailing = prevailing.worse(target) if when < g.end else target
        assessed = prevailing
        for g in self.changes:
            if g.kind in ("TEMPO", "PROB40", "PROB40 TEMPO") and g.start <= when < g.end:
                assessed = assessed.worse(prevailing.changed(g.weather))
        return assessed

    def wind_options_at(self, when):
        prevailing = self.base_wind
        changing = []
        for g in self.changes:
            if when < g.start:
                continue
            if g.kind == "FM":
                prevailing, changing = g.wind_group, []
            elif g.kind == "BECMG" and g.wind_group is not None:
                if when < g.end:
                    changing.append((g.kind, g.wind_group))
                else:
                    prevailing, changing = g.wind_group, []
        temporary = [
            (g.kind, g.wind_group) for g in self.changes
            if g.kind in ("TEMPO", "PROB40", "PROB40 TEMPO") and g.start <= when < g.end and g.wind_group
        ]
        alternatives = tuple(dict.fromkeys(option for option in changing + temporary if option[1] != prevailing))
        if prevailing is None and not alternatives:
            return ()
        return (("Vallitseva", prevailing), *alternatives)


def group_time(token: str, start: datetime, end: datetime) -> datetime:
    """Resolve DDHH[MM] inside one TAF, including DD24 and month/year rollover."""
    day, hour = int(token[:2]), int(token[2:4])
    minute = int(token[4:] or "00")
    if hour > 24 or minute > 59 or (hour == 24 and minute):
        raise ValueError("virheellinen kellonaika " + token)
    candidate = start.replace(hour=0, minute=0, second=0, microsecond=0) - DAY
    while candidate.date() <= end.date():
        value = candidate + timedelta(hours=hour, minutes=minute)
        if candidate.day == day and start <= value <= end:
            return value
        candidate += DAY
    raise ValueError("muutosryhmän aika ennustejakson ulkopuolella " + token)


CHANGE = re.compile(r"\b(PROB\d{2}(?:\s+TEMPO)?|TEMPO|BECMG|FM\d+)\b")
PERIOD = re.compile(r"\b(\d{4})/(\d{4})\b")


def parse_taf(raw: str, issued: datetime, start: datetime, end: datetime) -> Forecast:
    text = " ".join(raw.upper().replace("=", " ").split()).split(" RMK ")[0]
    try:
        if {"CNL", "NIL"} & set(text.split()):
            raise ValueError("TAF peruttu tai NIL")
        header = PERIOD.search(text)
        if not header:
            raise ValueError("TAF-jakson aikaryhmä puuttuu")
        parts = CHANGE.split(text[header.end() :])
        base = MISSING.changed(decode_weather(parts[0].split(), prevailing_only=True))
        changes = []
        for i in range(1, len(parts), 2):
            kind, body = parts[i], parts[i + 1].split()
            if kind in ("PROB30", "PROB30 TEMPO"):
                continue
            if kind.startswith("PROB") and kind not in ("PROB40", "PROB40 TEMPO"):
                raise ValueError("tuntematon todennäköisyysryhmä " + kind)
            if re.fullmatch(r"FM\d{6}", kind):
                begin, finish = group_time(kind[2:], start, end), end
                kind = "FM"
            else:
                window = PERIOD.fullmatch(body[0]) if body else None
                if not window or kind.startswith("FM"):
                    raise ValueError("virheellinen muutosryhmä " + kind)
                begin, finish = (group_time(t, start, end) for t in window.groups())
                body = body[1:]
                if begin >= finish:
                    raise ValueError("muutosryhmän loppu ennen alkua")
            changes.append(Change(
                kind, begin, finish, decode_weather(body, prevailing_only=True), surface_wind_group(" ".join(body))
            ))
        return Forecast(issued, start, end, raw, base, tuple(changes), base_wind=surface_wind_group(parts[0]))
    except ValueError as exc:
        return Forecast(issued, start, end, raw, MISSING, (), str(exc))


@dataclass(frozen=True)
class Segment:
    start: datetime
    end: datetime
    weather: Weather
    forecast: Forecast | None


def forecast_at(records, when):
    # A replacement, cancellation or shortened forecast must not revive its predecessor.
    latest = max((r for r in records if r.effective <= when), key=lambda r: r.revision, default=None)
    return latest if latest and when < latest.end else None


def forecast_intervals(records, start, end, extra=()):
    borders = {start, end}
    borders.update(t for t in extra if start < t < end)
    for r in records:
        for t in (r.effective, r.end):
            if start < t < end:
                borders.add(t)
        if r.end <= start or r.effective >= end:
            continue
        for g in r.changes:
            borders.update(t for t in (g.start, g.end) if start < t < end)
    cuts = sorted(borders)
    for left, right in zip(cuts, cuts[1:]):
        yield left, right, forecast_at(records, left)


def timeline(records: list[Forecast], start: datetime, end: datetime):
    segments = []
    for left, right, active in forecast_intervals(records, start, end):
        weather = active.weather_at(left) if active and not active.problem else MISSING
        if (
            segments
            and segments[-1].forecast == active
            and segments[-1].weather == weather
            and segments[-1].weather.sky == weather.sky
        ):
            segments[-1] = Segment(segments[-1].start, right, weather, active)
        else:
            segments.append(Segment(left, right, weather, active))
    return segments


def ceiling_text(value):
    if value < 0:
        return "?"
    if value == 0:
        return "alle 100 ft"
    return "Ei BKN/OVC/VV" if value == NO_CEILING else f"{value:,} ft".replace(",", " ")


def vis_text(value):
    if value < 0:
        return "?"
    if value == 0:
        return "< 50 m"
    return "≥ 10 km" if value >= 10000 else f"{value:,} m".replace(",", " ")


def station_code(c, html=False):
    if c not in FOCUS:
        return c
    if html:
        return f"<strong>{c}</strong>"
    return f"\033[1m{c}\033[0m" if sys.stdout.isatty() else f"**{c}**"


def save_text(path, content, *, public=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = None
    try:
        with NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as out:
            tmp = Path(out.name)
            out.write(content)
        if public:
            tmp.chmod(0o644)
        tmp.replace(path)
    finally:
        if tmp is not None:
            tmp.unlink(missing_ok=True)


def weather_rows(product, codes, hours):
    q = urlencode(
        {
            "requestType": "retrieve",
            "dataSource": product,
            "format": "xml",
            "stationString": ",".join(codes),
            "hoursBeforeNow": hours,
        }
    )
    data = fetch(AWC + "/api/data/dataserver?" + q)
    if not data:
        return []
    root = ET.fromstring(data)
    node = root.find("data")
    if node is None or root.find(".//error") is not None:
        raise SourceError(f"AWC ei palauttanut {product}-aineistoa")
    rows = list(node)
    if len(rows) != int(node.get("num_results", len(rows))):
        raise SourceError("AWC:n vastaus on vajaa")
    if len(rows) >= 400:
        if len(codes) == 1:
            raise SourceError("AWC:n tulosraja ylittyi")
        mid = len(codes) // 2
        return weather_rows(product, codes[:mid], hours) + weather_rows(product, codes[mid:], hours)
    return rows


def utc_now():
    return datetime.now(UTC)


def next_fetch(when):
    """The first :21 or :51 strictly after this instant, including across midnight."""
    first = when.astimezone(UTC).replace(minute=21, second=0, microsecond=0)
    if when < first:
        return first
    second = first + HALF_HOUR
    return second if when < second else first + HOUR


def expected_observation(when):
    return next_fetch(when) - HALF_HOUR - timedelta(minutes=1)


def wait_until(when):
    delay = (when - utc_now()).total_seconds()
    if delay > 0:
        time.sleep(delay)


def get_observations(now, codes=None):
    observations = {}
    for r in weather_rows("metars", list(AIRPORTS) if codes is None else codes, 4):
        c, raw = r.findtext("station_id", ""), r.findtext("raw_text", "")
        if c not in AIRPORTS:
            continue
        at = utc(r.findtext("observation_time"))
        previous = observations.get(c)
        if at > now or (previous and (at, " COR " in raw) <= previous.revision):
            continue
        observations[c] = read_observation(at, raw)
    return observations


def read_observation(at, raw):
    body = re.split(r"\b(?:NOSIG|BECMG|TEMPO|PROB\d\d|RMK)\b", raw.upper(), maxsplit=1)[0]
    return Observation(at, MISSING.changed(decode_weather(body.rstrip("=").split())), raw)


def cycle_observations(start, retry_late):
    """Backfill missing stations after a scheduled fetch, keeping their latest actual observation."""
    target = expected_observation(start)
    attempts = [start]
    if retry_late:
        attempts.extend(target + timedelta(minutes=m) for m in (3, 5))
    pending = list(AIRPORTS)
    latest = {}
    error = None
    for i, at in enumerate(attempts):
        if i:
            pending = [code for code in pending if code not in latest or latest[code].at < target]
            if not pending:
                break
            if at <= utc_now():
                continue
            wait_until(at)
        try:
            rows = get_observations(utc_now() if i else start, pending)
        except (SourceError, OSError, ValueError, ET.ParseError) as exc:
            error = exc
            continue
        for code, obs in rows.items():
            if code not in latest or obs.revision > latest[code].revision:
                latest[code] = obs
    if error and not latest:
        raise error
    return latest


def get_forecasts(now):
    forecasts = defaultdict(dict)
    for r in weather_rows("tafs", list(AIRPORTS), 32):
        c, raw = r.findtext("station_id", ""), r.findtext("raw_text", "")
        if c not in AIRPORTS:
            continue
        issued = utc(r.findtext("issue_time"))
        if issued <= now:
            start = utc(r.findtext("valid_time_from")) if r.findtext("valid_time_from") else issued
            end = utc(r.findtext("valid_time_to")) if r.findtext("valid_time_to") else start
            forecasts[c][(issued, start, end, raw)] = parse_taf(raw, issued, start, end)
    return {
        c: sorted(records.values(), key=lambda f: f.revision, reverse=True)
        for c, records in forecasts.items()
    }


class Tables(HTMLParser):
    """Read table cells and their surrounding aerodrome headings from AIS HTML."""

    def __init__(self):
        super().__init__()
        self.rows, self.cells, self.parts, self.heading = [], [], None, None
        self.section = ""
        self.sections = set()

    def handle_starttag(self, tag, attrs):
        if tag in ("h1", "h2", "h3"):
            self.heading = []
        elif tag == "tr":
            self.cells = []
        elif tag in ("td", "th"):
            self.parts = []

    def handle_data(self, data):
        if self.parts is not None:
            self.parts.append(data)
        if self.heading is not None:
            self.heading.append(data)

    def handle_endtag(self, tag):
        if tag in ("h1", "h2", "h3") and self.heading is not None:
            self.section = " ".join(" ".join(self.heading).split())
            self.sections.add(self.section)
            self.heading = None
        elif tag in ("td", "th") and self.parts is not None:
            self.cells.append(" ".join(" ".join(self.parts).split()))
            self.parts = None
        elif tag == "tr" and self.cells:
            self.rows.append((self.section, self.cells))
            self.cells = []


@dataclass(frozen=True)
class AirportInfo:
    bearings: dict[str, float]
    ils: frozenset[str]
    hours: str
    url: str


def aip_airport(code, issue):
    name = AIRPORTS[code].upper()
    url = AIP + quote(issue + f"/eAIP/EF-AD 2 {code} - {name} 1-en-GB.html", safe="/")
    page = Tables()
    page.feed(fetch(url).decode("utf-8-sig"))
    courses, equipment, charts, hours = {}, set(), set(), ""
    for _, cells in page.rows:
        first = cells[0]
        if (
            len(cells) >= 5
            and re.fullmatch(r"\d{2}[LRC]?", first)
            and re.fullmatch(r"\d{1,3}\.\d+", cells[1])
            and re.match(r"\d+\s*[x×]\s*\d+", cells[2], re.I)
        ):
            courses[first] = float(cells[1])
        if len(cells) >= 3 and cells[:2] == ["7", "ATS"]:
            hours = cells[2]
        if m := re.match(r"ILS(?:/DME)?\s+RWY\s+(\d{2}[LCR]?)\b", first):
            equipment.add(m[1])
        if len(cells) == 2 and (m := re.match(r"ILS\b.*?\bRWY\s+(\d{2}[LCR]?)\b", first)):
            charts.add(m[1])
    if not courses or equipment != charts or not equipment <= courses.keys():
        raise SourceError(f"{code}: AIP:n kiitotie- tai ILS-tieto jäi epäselväksi")
    return AirportInfo(courses, frozenset(equipment), hours, url)


def editions(now, cache):
    # Check the effective date again at UTC midnight. A 24 h window may straddle AIRAC.
    if cache.get("day") != now.date():
        index = fetch(AIP).decode("utf-8-sig")
        links = re.findall(r'href=["\']([^"\']*?(\d{4})_(\d{2})_(\d{2}))[/\\]index\.html', index, re.I)
        entries = sorted({(date(int(y), int(m), int(d)), path.replace("\\", "/")) for path, y, m, d in links})
        if not any(d <= now.date() for d, _ in entries):
            raise SourceError("Voimassa olevaa AIP-julkaisua ei löytynyt")
        cache.update(day=now.date(), entries=entries)
    entries = cache["entries"]
    first = max(item for item in entries if item[0] <= now.date())
    issues = [first] + [e for e in entries if now.date() < e[0] <= (now + OPS_LOOKAHEAD).date()]
    result, warnings = [], []
    for day, path in issues:
        info = cache.setdefault(path, {})
        missing = [c for c in AIRPORTS if c not in info]
        if missing:
            with ThreadPoolExecutor(max_workers=4) as pool:
                tasks = {c: pool.submit(aip_airport, c, path) for c in missing}
                for c, task in tasks.items():
                    try:
                        info[c] = task.result()
                    except (SourceError, ValueError) as err:
                        warnings.append(str(err))
        result.append((datetime.combine(day, datetime.min.time(), UTC), info))
    return result, warnings


MONTHS = "JAN FEB MAR APR MAY JUN JUL AUG SEP OCT NOV DEC".split()
WEEK = "MON TUE WED THU FRI SAT SUN".split()
MON = "(?:" + "|".join(MONTHS) + ")"
WD = "(?:" + "|".join(WEEK) + ")"
STAMP = r"\d{2}[A-Z]{3}(?:\d{4}|\d{2})\s+\d{4}"


def ais_time(token):
    m = re.fullmatch(r"(\d{2})([A-Z]{3})(\d{2}|\d{4})\s+(\d{2})(\d{2})", token.strip())
    if not m:
        raise ValueError("AIS-aikaleima tuntematon")
    year = int(m[3])
    return datetime(
        year if year > 99 else 2000 + year,
        MONTHS.index(m[2]) + 1,
        int(m[1]),
        int(m[4]),
        int(m[5]),
        tzinfo=UTC,
    )


@dataclass(frozen=True)
class Notice:
    ref: str
    text: str
    start: datetime
    end: datetime
    times: str


@dataclass
class Bulletin:
    issued: datetime
    end: datetime
    notices: dict[str, list[Notice]]
    errors: set[str]
    supplements: dict[str, list[Rule]] | None = None


def bulletin_data(now, public_copy=None):
    source = fetch(PIB).decode("windows-1252", errors="replace")
    bulletin = parse_bulletin(source, now)
    if public_copy is not None:
        save_text(public_copy, source, public=True)
    return bulletin


def parse_bulletin(source, now, *, allow_stale=False):
    page = Tables()
    page.feed(source)
    flattened = " ".join(re.sub(r"<[^>]*>", " ", source).replace("&nbsp;", " ").upper().split())
    valid = re.search(r"VALIDITY\s*\(UTC\)\s*:\s*(" + STAMP + r")\s*-\s*(" + STAMP + ")", flattened)
    if not valid or "XEFIN_IFR_LONG" not in flattened or "SERVICE TYPE: FULL" not in flattened:
        raise SourceError("PIB:n voimassaoloa ei voitu tarkistaa")
    if "END OF PIB" not in flattened:
        raise SourceError("PIB:n loppumerkintä puuttuu")
    published, expires = map(ais_time, valid.groups())
    if not (published <= now < expires) or (not allow_stale and now >= published + MAX_PIB_AGE):
        raise SourceError("Fintrafficin PIB:n julkaisuaika tai voimassaolo ei kelpaa")
    present = {s[:4] for s in page.sections if re.match(r"^EF[A-Z]{2}\s+-", s)}
    if not present.intersection(AIRPORTS):
        raise SourceError("PIB:n kenttäosioita ei tunnistettu")
    problems = set(AIRPORTS) - present
    notes = {c: [] for c in AIRPORTS}
    for section, cells in page.rows:
        code = section[:4]
        if code not in AIRPORTS or not re.match(r"^EF[A-Z]{2}\s+-", section):
            continue
        text = cells[-1].upper()
        if text.startswith("SNOWTAM"):
            continue
        match = re.search(
            r"\bFROM:\s*(" + STAMP + r")\s+TO:\s*(PERM|" + STAMP + r")"
            r"(?:\s+EST)?\s*\(([A-Z]\d+/\d+)\)(?:\s*SCHEDULE:\s*(.*))?",
            text,
        )
        if not match:
            if re.search(r"\b(?:TWR|ATS|AFIS|AD CLSD|ILS|LOC|GP|RNP|GNSS|RWY|AERODROME CLOSED)\b", text) and not text.startswith(
                "NO INFO"
            ):
                problems.add(code)
            continue
        try:
            begin = ais_time(match[1])
            end = datetime.max.replace(tzinfo=UTC) if match[2] == "PERM" else ais_time(match[2])
            if end <= begin:
                raise ValueError("NOTAMin aikaväli on virheellinen")
        except ValueError:
            problems.add(code)
            continue
        if begin < now + DAY and end > now:
            notes[code].append(Notice(match[3], text[: match.start()].strip(), begin, end, match[4] or ""))
    return Bulletin(published, min(expires, now + DAY), notes, problems)


def midnight(day):
    return datetime.combine(day, datetime.min.time(), UTC)


SELECTOR = re.compile(
    rf"(?<![A-Z0-9])({MON}\s+\d{{1,2}}(?:\s*-\s*(?:{MON}\s+)?\d{{1,2}})?"
    rf"|{WD}(?:\s*-\s*{WD})?|DAILY|DLY)\b"
)
PAIR = re.compile(r"(\d{4})\s*-\s*(\d{4})")


def minutes(text):
    h, m = int(text[:2]), int(text[2:])
    if m > 59 or h > 24 or (h == 24 and m):
        raise ValueError("Virheellinen kellonaika")
    return h * 60 + m


def matches_day(selector, day):
    if selector in ("DAILY", "DLY"):
        return True
    if selector[:3] in WEEK:
        a, b = WEEK.index(selector[:3]), WEEK.index(selector[-3:])
        return (day.weekday() - a) % 7 <= (b - a) % 7
    m = re.fullmatch(rf"({MON})\s+(\d+)(?:\s*-\s*(?:({MON})\s+)?(\d+))?", selector)
    a = (MONTHS.index(m[1]) + 1, int(m[2]))
    b = (MONTHS.index(m[3] or m[1]) + 1, int(m[4] or m[2]))
    x = day.month, day.day
    return a <= x <= b if a <= b else x >= a or x <= b


def schedule_for(text, day):
    """Return specificity and UTC intervals, or None when no rule covers this date."""
    text = " ".join(text.upper().replace("–", "-").split()).strip(" .,:")
    markers = list(SELECTOR.finditer(text))
    if markers and text[: markers[0].start()].strip(" ,:"):
        raise ValueError("tuntematon aikatauluehto")
    clauses = [
        (m[0], text[m.end() : markers[i + 1].start() if i + 1 < len(markers) else None])
        for i, m in enumerate(markers)
    ] or [("DAILY", text)]
    matching = []
    for selector, body in clauses:
        if not matches_day(selector, day):
            continue
        priority = 2 if selector[:3] in MONTHS else int(selector[:3] in WEEK)
        body = body.strip(" .,:")
        intervals = []
        if body == "H24":
            intervals.append((midnight(day), midnight(day) + DAY))
        elif body not in ("CLSD", "CLOSED", "NIL"):
            pairs = PAIR.findall(body)
            if not pairs or PAIR.sub("", body).strip(" ,."):
                raise ValueError("julkaistua aikataulua ei voitu tulkita")
            for a, b in pairs:
                left, right = minutes(a), minutes(b)
                if left == right:
                    raise ValueError("alku- ja loppuaika ovat samat")
                if right < left:
                    right += 1440
                intervals.append(
                    (midnight(day) + timedelta(minutes=left), midnight(day) + timedelta(minutes=right))
                )
        matching.append((priority, intervals))
    if not matching:
        return None
    rank = max(k for k, _ in matching)
    return rank, [w for k, items in matching if k == rank for w in items]


@dataclass(frozen=True)
class Rule:
    kind: str
    start: datetime
    end: datetime
    windows: tuple
    priority: int
    ref: str
    targets: tuple = ()


def supplement_data(now):
    page = Tables()
    page.feed(fetch(SUP).decode("latin-1"))
    if not any(row[:2] == ["NR/Year", "Subject"] for _, row in page.rows):
        raise SourceError("AIP SUP -luetteloa ei tunnistettu")
    result = defaultdict(list)
    for _, row in page.rows:
        if len(row) != 3 or not re.fullmatch(r"\d+/\d{4}", row[0]):
            continue
        ref, subject, validity = row
        codes = set(re.findall(r"\bEF[A-Z]{2}\b", subject)) & AIRPORTS.keys()
        if not codes:
            continue
        if ref == "109/2026" and "EFPO" in codes:
            result["EFPO"].append(
                Rule(
                    "runway",
                    utc("2026-08-02T17:00:00Z"),
                    utc("2027-06-10T03:00:00Z"),
                    (),
                    0,
                    "AIP SUP 109/2026",
                    ("17", "35"),
                )
            )
            continue
        # A new supplement can change usability. Its index gives dates but often
        # leaves hours, exceptions and runway ends to the PDF.
        if not re.search(
            r"\b(?:ILS|RNP|LOC|RWY|RUNWAY|CLOSED|CLOSURE|MANOEUVRING AREA|OPERATING HOURS|OPERATIONAL HOURS)\b",
            subject,
        ):
            continue
        dates = [
            midnight(date(int(y), MONTHS.index(m) + 1, int(d)))
            for d, m, y in re.findall(rf"\b(\d{{1,2}})\s+({MON})\s+(\d{{4}})\b", validity)
        ]
        begin = dates[0] if dates else now
        end = dates[-1] + DAY if len(dates) > 1 else now + OPS_LOOKAHEAD
        if begin >= now + OPS_LOOKAHEAD or end <= now:
            continue
        kinds = []
        if re.search(r"\b(?:ILS|LOC)\b", subject):
            kinds.append("aid")
        if re.search(r"\bRNP\b", subject):
            kinds.append("rnp")
        for code in codes:
            for kind in kinds or ["runway_check", "unknown"]:
                result[code].append(Rule(kind, begin, end, (), 9, "AIP SUP " + ref))
    return result


ILS_SUBJECT = r"(?:ILS|LOC|GP|G/S|GS|GLIDE ?(?:PATH|SLOPE)|LOCALI[ZS]ER)"
RNP_SUBJECT = r"(?:RNP|RNAV\s*\(\s*GNSS\s*\))"
OUTAGE = r"(?:U/S|UNSERVICEABLE|INOP(?:ERATIVE)?|NOT (?:AVBL|AVAILABLE|USABLE|AUTHORI[ZS]ED)|UNAVAILABLE|SUSPENDED|WITHDRAWN|CLSD|CLOSED|OUT OF (?:SERVICE|USE))"
RUNWAY_LIST = r"\d{2}[LRC]?(?:\s*(?:/|,|\bAND\b)\s*\d{2}[LRC]?)*"
IMPORTANT_NOTICE = re.compile(
    r"\b(?:ILS|LOC|GP|RNP|RNAV|GNSS|GPS|DME|VOR|NDB|RWY|RUNWAY|TWY|LIGHTS?|LGT|ALS|"
    r"PAPI|RVR|RFFS|RESCUE|FUEL|OBST|CRANES?|TWR|AFIS|AERODROME|AD CLSD)\b"
)


def procedure_rules(n, day_list):
    """Only a simple, explicit outage can take a particular procedure out of service."""
    restrictions = []
    for kind, subject in (("aid", ILS_SUBJECT), ("rnp", RNP_SUBJECT)):
        if not re.search(r"\b" + subject + r"\b", n.text):
            continue
        if not re.search(OUTAGE + r"|\b(?:ON TEST|DEGRADED|LIMITED|DOWNGRADED|UNRELIABLE)\b", n.text):
            continue
        # Scope the outage to its own statement, never to another runway in the notice.
        for clause in re.split(r"[.;\n]+", n.text):
            if not re.search(r"\b" + subject + r"\b", clause):
                continue
            groups = re.findall(r"\bRWY\s*(" + RUNWAY_LIST + r")\b", clause)
            targets = tuple(re.findall(r"\d{2}[LRC]?", " ".join(groups)))
            runway = r"(?:\s+RWY\s*" + RUNWAY_LIST + r")?"
            device = (r"\s*(?:RWY\s*" + RUNWAY_LIST + r"\s+)?" + subject
                      + r"(?:/DME)?(?:\s+(?:APCH|APPROACH|PROC|PROCEDURE))?" + runway + r"\s+(?:IS\s+)?")
            if re.fullmatch(device + r"(?:AVBL|AVAILABLE|OPERATIONAL|IN SERVICE)\s*", clause):
                continue
            declared = re.fullmatch(device + OUTAGE + runway
                                    + r"(?:\s+DUE TO (?:MAINT(?:ENANCE)?|TECHNICAL FAULT))?\s*", clause)
            # Exceptions or restrictions qualified elsewhere in the message require review.
            if re.search(r"\b(?:EXC|EXCEPT|PPR|O/R|EXCLUDING|DURING|ONLY|CAT)\b", n.text):
                declared = False
            restrictions.append((kind, kind + "_out" if declared else kind, targets))
    rules = []
    if not restrictions:
        return []
    for day in day_list:
        try:
            match = schedule_for(n.times or "H24", day)
            if not match:
                continue
            intervals = match[1]
            timed = True
        except ValueError:
            intervals = [(midnight(day), midnight(day) + DAY)]
            timed = False
        for left, right in intervals:
            begin, end = max(n.start, left), min(n.end, right)
            if begin < end:
                rules.extend(Rule(status if timed else check, begin, end, (), 0, n.ref, targets)
                             for check, status, targets in restrictions)
    return rules


def note_rules(code, notes, now):
    rules = []
    days = [(now - DAY).date(), now.date(), (now + DAY).date()]
    for n in notes:
        t = n.text
        rules.extend(procedure_rules(n, days))
        head = re.search(
            r"\b(?:TWR(?:/APP)?|APP/TWR|AFIS|ATS|AD)\s+(?:OPR HR|OPERATING HOURS|HR OF SER)\b", t
        )
        closure = re.search(
            r"\b(AD|AERODROME|AIRPORT|TWR(?:/APP)?|APP/TWR|AFIS|ATS)\s+(?:IS\s+)?(?:CLSD|CLOSED|NOT AVBL)\b", t
        )
        rwy = re.search(
            r"\bRWY\s*(" + RUNWAY_LIST + r")\s+(?:(?:IS|ARE)\s+)?(?:CLSD|CLOSED|NOT AVBL)\b", t
        )
        if not (head or closure or rwy):
            # Unrecognised operating-hours notices are never interpreted as an all-clear.
            if re.search(r"\b(?:TWR|ATS|AD)\b.{0,30}\b(?:HOURS|OPR HR|CLSD|CLOSED)\b", t):
                rules.append(Rule("unknown", n.start, n.end, (), 9, n.ref))
            continue
        targets = ()
        kind = "hours" if head else "closed"
        if not head and closure and closure[1] in {"AD", "AERODROME", "AIRPORT"}:
            kind = "ad_closed"
        if kind != "ad_closed" and rwy:
            kind = "runway"
            targets = tuple(re.findall(r"\d{2}[LRC]?", rwy[1]))
        if head and n.times:
            rules.append(Rule("unknown", n.start, n.end, (), 9, n.ref))
            continue
        body = t[head.end() :] if head else (n.times or "H24")
        conditional = bool(re.search(r"\b(?:EXC|EXCEPT|PPR|PN|PRIOR NOTICE|O/R)\b", t))
        for day in days:
            try:
                match = schedule_for(body, day)
            except ValueError:
                match = (9, [])
                uncertain = True
                malformed = True
            else:
                uncertain = conditional
                malformed = False
            if match is None:
                continue
            priority, periods = match
            day_start, day_end = midnight(day), midnight(day) + DAY
            if kind == "hours":
                a, b = max(day_start, n.start), min(day_end, n.end)
                clipped = tuple(
                    (max(x, n.start), min(y, n.end)) for x, y in periods if max(x, n.start) < min(y, n.end)
                )
                if a < b:
                    rules.append(Rule("unknown" if uncertain else kind, a, b, clipped, priority, n.ref))
                for x, y in clipped:
                    if y > day_end:
                        rules.append(
                            Rule(
                                "extra" if not uncertain else "unknown",
                                max(x, day_end),
                                y,
                                (),
                                priority,
                                n.ref,
                            )
                        )
            else:
                intervals = [(day_start, day_end)] if malformed else periods
                for x, y in intervals:
                    a, b = max(x, n.start), min(y, n.end)
                    if a < b:
                        result_kind = (
                            {"closed": "unknown", "ad_closed": "runway_check", "runway": "runway_check"}.get(kind, kind)
                            if uncertain
                            else kind
                        )
                        rules.append(Rule(result_kind, a, b, (), priority, n.ref, targets))
    return rules


def airport_state(info, rules, when, reliable):
    if not reliable:
        return "Tarkista"
    active = [r for r in rules if r.start <= when < r.end]
    if any(r.kind in {"closed", "ad_closed"} for r in active):
        return "Kiinni"
    if any(r.kind == "unknown" for r in active):
        return "Tarkista"
    runways = set(info.bearings) if info else set()
    closed = {end for r in active if r.kind == "runway" for end in (r.targets or runways)}
    unclear = {end for r in active if r.kind == "runway_check" for end in (r.targets or runways)}
    if runways and runways <= closed:
        return "Kiinni"
    if runways and runways <= closed | unclear:
        return "Tarkista"
    if not runways and any(r.kind in {"runway", "runway_check"} for r in active):
        return "Tarkista"
    hrs = [r for r in active if r.kind in ("hours", "extra")]
    if hrs:
        priority = max(r.priority for r in hrs)
        statuses = {
            r.kind == "extra" or any(a <= when < b for a, b in r.windows)
            for r in hrs
            if r.priority == priority
        }
        return ("Auki" if True in statuses else "Kiinni") if len(statuses) == 1 else "Tarkista"
    return "Auki" if info and re.fullmatch(r"(?:TWR:\s*)?H24", info.hours or "") else "Tarkista"


@dataclass(frozen=True)
class Period:
    start: datetime
    end: datetime
    value: object


def append_period(periods, begin, end, value):
    if periods and periods[-1].end == begin and periods[-1].value == value:
        periods[-1] = Period(periods[-1].start, end, value)
    else:
        periods.append(Period(begin, end, value))


def info_at(issues, code, when):
    return next((data.get(code) for stamp, data in reversed(issues) if stamp <= when), None)


def taf_wind_periods(code, forecasts, issues, start, end):
    periods = []
    for left, right, active in forecast_intervals(forecasts, start, end, (stamp for stamp, _ in issues)):
        options = active.wind_options_at(left) if active and not active.problem else ()
        info = info_at(issues, code, left)
        bearings = info.bearings if options and info else {}
        append_period(periods, left, right, (options, bearings))
    return periods


def hours_for(code, issues, bulletin, now):
    reliable = bulletin is not None and code not in bulletin.errors
    notices = bulletin.notices.get(code, []) if bulletin else []
    rules = note_rules(code, notices, now)
    if bulletin and bulletin.supplements is not None:
        rules.extend(bulletin.supplements.get(code, []))
    elif code == "EFPO":
        rules.append(
            Rule(
                "runway_check",
                utc("2026-08-02T17:00:00Z"),
                utc("2027-06-10T03:00:00Z"),
                (),
                0,
                "AIP SUP 109/2026 · tarkista",
                ("17", "35"),
            )
        )
    end = now + DAY
    cuts = {now, end}
    if bulletin and now < bulletin.end < end:
        cuts.add(bulletin.end)
    cuts.update(t for t, _ in issues if now < t < end)
    for r in rules:
        cuts.update(t for t in (r.start, r.end) if now < t < end)
        for a, b in r.windows:
            cuts.update(t for t in (a, b) if now < t < end)
    cuts = sorted(cuts)
    periods = []
    for a, b in zip(cuts, cuts[1:]):
        covered = reliable and a < bulletin.end
        append_period(periods, a, b, airport_state(info_at(issues, code, a), rules, a, covered))
    return periods, rules


# A surface wind is a whole token. WS020/31040KT describes wind shear aloft.
WIND = re.compile(r"(?<!\S)(\d{3}|VRB|///)(P?\d{2,3}|//)(?:G(P?\d{2,3}|//))?(KT|MPS|KMH)(?=\s|=|$)")


def surface_wind_group(text):
    match = WIND.search(text)
    return match[0] if match else None


@dataclass(frozen=True)
class Wind:
    direction: int | None
    speed: float
    text: str
    gust: float | None = None

    @property
    def effective_speed(self):
        if self.gust is None:
            return self.speed
        return self.speed + max(0.0, self.gust - self.speed) / 2

    @property
    def label(self):
        if self.gust is None:
            return self.text
        kt = f"{self.effective_speed:.1f}".removesuffix(".0").replace(".", ",")
        return f"{self.text} · laskentatuuli {kt} kt"

    def component(self, heading):
        if self.effective_speed == 0:
            return 0.0
        if self.direction is None:
            return None
        return self.effective_speed * math.cos(math.radians(self.direction - heading))


def parse_wind(raw):
    body = re.split(r"\b(?:TEMPO|BECMG|NOSIG|PROB\d{2}|FM\d{6}|RMK)\b", raw.upper(), maxsplit=1)[0]
    m = WIND.search(body)
    if not m or m[1] == "///" or not m[2].isdigit() or (m[3] and not m[3].isdigit()):
        return None
    direction = None if m[1] == "VRB" else int(m[1])
    to_knots = {"KT": 1, "MPS": 1.94384449, "KMH": 1 / 1.852}[m[4]]
    speed = int(m[2]) * to_knots
    gust = int(m[3]) * to_knots if m[3] is not None else None
    if (direction == 0 and (speed or gust)) or (direction is not None and direction > 360):
        return None
    sector = re.search(r"\b\d{3}V\d{3}\b", body[m.end() :])
    return Wind(direction, speed, m[0] + (" " + sector[0] if sector else ""), gust)


def limit_status(w, limits, *, observation_confirmed=True):
    if limits is None:
        return "–"
    if 0 <= w.ceiling < limits[0] or 0 <= w.visibility < limits[1]:
        return "EI"
    return "OK" if w.known and observation_confirmed else "?"


def component_text(value):
    if value is None:
        return "?"
    if abs(value) < 1e-7:
        return "0 kt"
    amount = str(int(abs(value) + 0.5)) if abs(value) >= 0.5 else "<1"
    return ("MT " if value < 0 else "VT ") + amount + " kt"


def procedure_status(weather_status, closed, uncertain, outage=False):
    if weather_status == "–":
        return weather_status
    if closed:
        return "Suljettu"
    if outage:
        return "Ei käytössä"
    return "Tarkista" if uncertain else weather_status


def approaches(code, info, rules, now, w, wind, *, weather_only=False, observation_confirmed=True):
    rows = []
    weather_only = weather_only or info is None
    # The user's runway-specific RNP limits remain usable without AIP geometry.
    # No true bearing or ILS installation is inferred from a runway designator.
    bearings = info.bearings if info else dict.fromkeys(RNP[code])
    blocks = defaultdict(set)
    for rule in rules:
        if rule.kind in {"ad_closed", "runway", "runway_check", "aid", "rnp", "aid_out", "rnp_out"} and rule.start <= now < rule.end:
            kind = rule.kind
            if not rule.targets:
                # With several procedures an unnamed outage cannot identify the affected runway.
                if kind == "aid_out" and (info is None or len(info.ils) != 1):
                    kind = "aid"
                elif kind == "rnp_out" and len(RNP[code]) != 1:
                    kind = "rnp"
            blocks[kind].update(rule.targets or bearings)
    for end, bearing in bearings.items():
        closed = end in blocks["ad_closed"] or end in blocks["runway"]
        unclear = end in blocks["runway_check"]
        installed = end in info.ils if info else None
        ils_limit = ILS_LIMIT if installed else None
        limits = RNP[code].get(end)
        ils_weather = limit_status(w, ils_limit, observation_confirmed=observation_confirmed)
        rnp_weather = limit_status(w, limits, observation_confirmed=observation_confirmed)
        rows.append(
            {
                "rwy": end,
                "course": bearing,
                "component": wind.component(bearing) if wind and bearing is not None else None,
                "installed": installed,
                "ils": procedure_status(ils_weather, closed, unclear or end in blocks["aid"], end in blocks["aid_out"]),
                "ils_weather": ils_weather,
                "limits": limits,
                "rnp": procedure_status(rnp_weather, closed, unclear or end in blocks["rnp"], end in blocks["rnp_out"]),
                "rnp_weather": rnp_weather,
                "closed": closed,
                "uncertain": unclear,
                "ils_check": end in blocks["aid"],
                "rnp_check": end in blocks["rnp"],
            }
        )
    open_rows = [r for r in rows if not r["closed"] and not r["uncertain"]]
    if weather_only and not open_rows:
        open_rows = [r for r in rows if not r["closed"]]
    wind_label = "Tuuli puuttuu"
    favored = []
    if not info:
        wind_label = "AIP-suunnat vahvistamatta"
    elif wind and wind.effective_speed and wind.direction is not None and open_rows:
        best = max(open_rows, key=lambda r: r["component"])
        if best["component"] > 1e-7:
            # Treat truly parallel ends as a tie at the precision of METAR winds.
            favored = [
                r
                for r in open_rows
                if abs(r["component"] - best["component"]) < 1e-7
                or (r["rwy"][:2] == best["rwy"][:2] and abs(r["course"] - best["course"]) < 0.2)
            ]
        wind_label = "/".join(r["rwy"] for r in favored) or "Ei vastatuulisuuntaa"
    elif not open_rows:
        wind_label = "Tarkista suunnat" if any(r["uncertain"] for r in rows) else "Ei avointa suuntaa"
    elif wind:
        wind_label = "Tyyni" if not wind.effective_speed else "Vaihteleva"
    aids = [r for r in rows if r["installed"]]
    available = [r for r in aids if not (r["closed"] or r["uncertain"] or r["ils_check"] or r["ils"] == "Ei käytössä")]
    if weather_only and not available:
        available = [r for r in aids if not r["closed"] and not r["ils_check"] and r["ils"] != "Ei käytössä"]
    if available:
        preferred = max(available, key=lambda r: r["component"] if r["component"] is not None else -10000)
        ils_status = preferred["ils_weather"] if weather_only else preferred["ils"]
        ils_rwy = (
            "/".join(r["rwy"] for r in available)
            if len(available) <= 2
            else preferred["rwy"] + " +" + str(len(available) - 1)
        )
    else:
        statuses = {r["ils"] for r in aids}
        ils_status = ("Ei ILS:ää" if not aids else "Tarkista" if "Tarkista" in statuses
                      else "Ei käytössä" if "Ei käytössä" in statuses else "Suljettu")
        ils_rwy = "/".join(r["rwy"] for r in aids)
    if info is None:
        ils_status = limit_status(w, ILS_LIMIT, observation_confirmed=observation_confirmed)
        if blocks["ad_closed"]:
            ils_status = "Suljettu"
        elif blocks["aid_out"] or blocks["aid"] or blocks["runway"] or blocks["runway_check"]:
            ils_status = "Tarkista"
    tails = defaultdict(list)
    for r in aids:
        if r["component"] is not None and r["component"] < -1e-7:
            tails[component_text(r["component"])].append(r["rwy"])
    tail = " · ".join("/".join(ends) + " " + v for v, ends in tails.items())
    if aids and (wind is None or wind.direction is None and wind.effective_speed):
        tail = "ILS-myötätuuli ?"
    applicable = favored or open_rows
    rnp_key = "rnp_assessed"
    for r in rows:
        r[rnp_key] = r["rnp_weather"] if weather_only and not r["rnp_check"] and r["rnp"] == "Tarkista" else r["rnp"]
    statuses = {r[rnp_key] for r in applicable}
    rnp = next(iter(statuses)) if len(statuses) == 1 else "RWY-kohtainen" if statuses else "–"
    if not applicable:
        rnp_ends = [r for r in rows if r["limits"]]
        if rnp_ends:
            rnp = "Suljettu" if all(r["closed"] for r in rnp_ends) else "Tarkista"
    rnp_rwy = "/".join(r["rwy"] for r in favored)
    if not favored and len(statuses) == 1 and applicable:
        rnp_rwy = "/".join(r["rwy"] for r in applicable) if weather_only else "kaikki suunnat"
    if len(statuses) > 1 and (favored or weather_only):
        rnp_rwy = " · ".join(r["rwy"] + " " + r[rnp_key] for r in applicable)
    checks = [
        label + " " + "/".join(sorted(blocks[kind]))
        for kind, label in (("runway_check", "RWY"), ("aid", "ILS RWY"), ("rnp", "RNP RWY"))
        if blocks[kind]
    ]
    return dict(
        rows=rows,
        fav=[r["rwy"] for r in favored],
        wind=wind,
        ils=ils_status,
        ils_rwy=ils_rwy,
        tail=tail,
        rnp=rnp,
        rnp_rwy=rnp_rwy,
        wind_label=wind_label,
        weather_only=weather_only,
        checks=checks,
        closed_runways="/".join(r["rwy"] for r in rows if r["closed"]),
    )


@dataclass(frozen=True)
class ColorStep:
    at: datetime
    color: int | None


@dataclass(frozen=True)
class Assessment:
    first_hour: Weather
    color: int | None
    taf_complete: bool
    trend: tuple[ColorStep, ...]
    comparison_taf: Forecast | None
    alerts: tuple[str, ...]
    headline: Weather
    forecast_limits: tuple
    reevaluate_at: datetime


def forecast_alerts(obs, forecast):
    if obs is None or forecast is None or forecast.problem:
        return ()
    predicted = forecast.weather_at(obs.at)
    alerts = []
    for label, measured, expected, threshold, display in (
        ("Pilvikatto / VV", obs.weather.ceiling, predicted.ceiling, 500, ceiling_text),
        ("Vallitseva näkyvyys", obs.prevailing_visibility, predicted.visibility, 1500, vis_text),
    ):
        if 0 <= measured <= threshold and measured < expected:
            comparison = "CAVOK" if predicted.cavok else display(expected)
            alerts.append(f"{label} · METAR {display(measured)} · TAF {comparison}")
    return tuple(alerts)


def assess_weather(now, obs, forecasts, segments):
    observation = obs.weather if obs else MISSING
    # Include a new forecast condition starting exactly at +1 h. An expiry
    # exactly at the endpoint still covers the full preceding hour.
    window = [
        s
        for s in segments
        if s.start < now + HOUR or (s.start == now + HOUR and s.forecast and not s.forecast.problem)
    ]
    near = [s.weather for s in window]
    worst = observation
    for weather in near:
        worst = worst.worse(weather)
    # Show each known minimum even when an observation/forecast element is missing.
    # Keep the stricter coverage test above for scoring and the ATS-open shortlist.
    available = [observation, *near]
    clouds = [w for w in available if w.ceiling >= 0]
    lowest = min(clouds, key=lambda w: (w.ceiling == NO_CEILING, w.ceiling), default=MISSING)
    visibility = min((w.visibility for w in available if w.visibility >= 0), default=UNKNOWN)
    sky = lowest.sky
    if sky == "CAVOK" and (visibility < 10000 or any(w.sky != "CAVOK" for w in clouds)):
        sky = next((w.sky for w in clouds if w.sky and w.sky != "CAVOK"), None)
    headline = Weather(lowest.ceiling, visibility, sky)
    limits = []
    for key, label in (("ceiling", "Pilvikatto"), ("visibility", "Näkyvyys")):
        value = getattr(headline, key)
        if value < 0 or value == getattr(observation, key):
            continue
        start = next((s.start for s in window if s.forecast and not s.forecast.problem
                      and getattr(s.weather, key) == value), None)
        if start is not None:
            limits.append((label, start))
    # Red can already be certain when the other source or element is missing.
    red = any(category(w) == 0 for w in (observation, *near))
    color = 0 if red else category(worst)
    steps = []
    for s in segments:
        if s.start > now + TREND_WINDOW:
            break
        level = category(s.weather)
        if s.start == now + TREND_WINDOW and level is None:
            break
        if not steps or level != steps[-1].color:
            steps.append(ColorStep(s.start, level))
    reference = forecast_at(forecasts, obs.at) if obs else None
    boundaries = [t for s in segments for t in (s.start, s.start - HOUR) if t > now]
    return Assessment(
        worst,
        color,
        bool(near) and all(w.known for w in near),
        tuple(steps),
        reference,
        forecast_alerts(obs, reference),
        headline,
        tuple(limits),
        min(boundaries, default=now + DAY),
    )


@dataclass
class Field:
    code: str
    metar: Observation | None
    fresh: bool
    wx: Weather
    forecasts: list[Forecast]
    segments: list[Segment]
    hours: list[Period]
    rules: list[Rule]
    info: AirportInfo | None
    approach: dict
    assessment: Assessment
    wind_periods: list[Period] = field(default_factory=list)


def airport_priority(code):
    return FIELD_PRIORITY.get(code, len(FIELD_PRIORITY))


def field_order(f):
    color = f.assessment.color
    return (
        -(color if color is not None else -1),
        airport_priority(f.code),
        f.hours[0].value != "Auki",
        -ceiling_score(f.assessment.first_hour.ceiling),
        -f.assessment.first_hour.visibility,
    )


def best_codes(values):
    scored = {
        c: (category(w), ceiling_score(w.ceiling), w.visibility)
        for c, w in values.items()
        if w.known and category(w) is not None
    }
    if not scored:
        return (), None
    score = max(scored.values())
    tied = (c for c in AIRPORTS if scored.get(c) == score)
    return tuple(sorted(tied, key=airport_priority)), score[0]


def weather_leads(fields, now, open_only):
    cuts = {now, now + DAY}
    for f in fields.values():
        cuts.update(s.start for s in f.segments)
        if open_only:
            cuts.update(s.start for s in f.hours)
    times = sorted(cuts)
    periods = []
    for begin, end in zip(times, times[1:]):
        values = {}
        for c, f in fields.items():
            if open_only and next(s.value for s in f.hours if s.start <= begin < s.end) != "Auki":
                continue
            values[c] = next(s.weather for s in f.segments if s.start <= begin < s.end)
        leaders, color = best_codes(values)
        append_period(periods, begin, end, (leaders, color))
    return periods


def build_report(now, observations, forecasts, issues, bulletin, *, check_runways=False,
                 confirmed_metars=None, confirmed_tafs=None):
    fields = {}
    for c in AIRPORTS:
        obs = observations.get(c)
        fresh = obs is not None and timedelta(0) <= now - obs.at <= MAX_METAR_AGE
        if confirmed_metars is not None:
            fresh = fresh and c in confirmed_metars
        w = obs.weather if fresh else MISSING
        wind = parse_wind(obs.raw) if fresh else None
        hrs, rules = hours_for(c, issues, bulletin, now)
        info = info_at(issues, c, now)
        records = forecasts.get(c, [])
        fc = records
        if confirmed_tafs is not None:
            # Keep supersession boundaries: an unverified replacement must block an older TAF.
            confirmed = confirmed_tafs.get(c, ())
            fc = [f if f in confirmed else replace(f, problem="TAF vahvistamatta") for f in records]
        segments = timeline(fc, now, now + DAY)
        assessment = assess_weather(now, obs if fresh else None, fc, segments)
        approach = approaches(c, info, rules, now, assessment.headline, wind,
                              weather_only=check_runways or hrs[0].value == "Tarkista", observation_confirmed=w.known)
        wind_periods = taf_wind_periods(c, fc, issues, now, now + DAY)
        fields[c] = Field(c, obs, fresh, w, records, segments, hrs, rules, info, approach, assessment, wind_periods)
    return fields, weather_leads(fields, now, True), weather_leads(fields, now, False)


try:
    LOCAL = ZoneInfo("Europe/Helsinki")
    ZONE_NAME = "Suomen aikaa"
except ZoneInfoNotFoundError:
    LOCAL, ZONE_NAME = UTC, "UTC"


def time_tag(t, mode="clock"):
    formats = {"clock": "%H.%M", "short": "%d.%m. %H.%M", "date": "%d.%m.", "full": "%d.%m.%Y %H.%M"}
    return f'<time datetime="{t.isoformat()}" data-fmt="{mode}">{t.astimezone(LOCAL).strftime(formats[mode])}</time>'


def range_tag(a, b):
    return time_tag(a, "short") + "–" + time_tag(b, "short")


def codes_html(codes):
    return " / ".join(station_code(c, True) for c in codes)


RULE_LABELS = (
    "≤ 100 ft tai ≤ 549 m",
    "200 ft tai 550–1 049 m",
    "300 ft ja ≥ 1 050 m",
    "≥ 400 ft ja ≥ 1 050 m",
)
CLASS_NAMES = (*COLORS, "Tieto puuttuu")


def css_color(value):
    return 4 if value is None else value


def short_height(n):
    return ceiling_text(n) if n >= 0 else "— ft"


def short_vis(n):
    if n == 0:
        return "<50 m"
    if 0 < n < 10000 and n % 1000 == 0:
        return f"{n // 1000} km"
    return vis_text(n) if n >= 0 else "— m"


def weather_text(w):
    if w.cavok:
        return "CAVOK"
    sky = w.sky if w.ceiling == NO_CEILING and w.sky != "CAVOK" else None
    return f"{sky or short_height(w.ceiling)} / {short_vis(w.visibility)}"


def text_status(status):
    k = {"OK": "ok", "EI": "no", "Estynyt": "no", "Suljettu": "no", "Ei käytössä": "no"}.get(status, "maybe")
    label = "Säätieto puuttuu" if status == "?" else status
    return f'<b class="result {k}">{escape(label)}</b>'


def alert_html(f):
    a = f.assessment
    if not a.alerts:
        return ""
    reasons = "".join(f"<li>{escape(reason)}</li>" for reason in a.alerts)
    return (
        '<details class="wx-alert"><summary aria-label="Vallitseva sää alle ennusteen">'
        '<b aria-hidden="true">!</b> Alle TAFin</summary><div class="alert-body">'
        "<strong>Vallitseva sää alle ennusteen</strong><ul>" + reasons + "</ul>"
        "<p>METAR "
        + time_tag(f.metar.at, "short")
        + " · TAF annettu "
        + time_tag(a.comparison_taf.issued, "short")
        + "</p></div></details>"
    )


def trend_html(steps, now):
    """Return a time-scaled card gradient and its exact, keyboard-readable change times."""
    has_change = any(
        p.color is not None and q.color is not None and p.color != q.color for p, q in zip(steps, steps[1:])
    )
    stops, marks = [], []
    for i, step in enumerate(steps):
        tone = f"var(--tone-{css_color(step.color)})"
        if i == 0:
            stops.append(tone + " 0%")
            continue
        previous = steps[i - 1]
        position = 100 * (step.at - now) / TREND_WINDOW
        before = min(3, 100 * (step.at - previous.at) / TREND_WINDOW / 3)
        edge = steps[i + 1].at if i + 1 < len(steps) else now + TREND_WINDOW
        after = min(3, 100 * (edge - step.at) / TREND_WINDOW / 3)
        if step.color is None or previous.color is None:
            before = after = 0  # A data gap has a hard boundary, not a weather transition.
        stops.extend(
            (
                f"var(--tone-{css_color(previous.color)}) {position - before:.3f}%",
                f"{tone} {position + after:.3f}%",
            )
        )
        if step.color is None:
            meaning, symbol = "TAF-tieto päättyy", "gap"
        elif previous.color is None:
            meaning, symbol = "TAF-tieto alkaa", "resume"
        elif step.color < previous.color:
            meaning, symbol = "Sää heikkenee", "down"
        else:
            meaning, symbol = "Sää paranee", "up"
        accessible = meaning + (", " + COLORS[step.color].lower() if step.color is not None else "")
        marks.append(
            f'<span class="change c{css_color(step.color)}" title="{meaning}">'
            f'<i class="marker {symbol}" role="img" aria-label="{accessible}"></i>'
            f"{time_tag(step.at)}</span>"
        )
    gradient = ""
    if has_change:
        stops.append(f"var(--tone-{css_color(steps[-1].color)}) 100%")
        gradient = ' style="--trend:linear-gradient(90deg,' + ",".join(stops) + ')"'
    row = '<div class="trend-row"><span>TAF 8 h</span>' + "".join(marks) + "</div>" if marks else ""
    return gradient, row


def taf_wind_html(periods):
    out = ['<details class="taf-wind"><summary>TAF-tuuli ja kiitotiekomponentit · 24 h</summary>']
    for p in periods:
        options, bearings = p.value
        out.append(f'<div class="wind-period"><b>{range_tag(p.start, p.end)}</b>')
        if not options:
            out.append("<p>TAF-tuuli puuttuu.</p>")
        for kind, token in options:
            wind = parse_wind(token) if token else None
            label = wind.label if wind else token or "tuulitieto puuttuu"
            out.append(f"<p>{escape(kind)} · {escape(label)}</p>")
            if not wind or (wind.direction is None and wind.effective_speed):
                detail = "Kiitotiekomponentti tuntematon."
            elif not bearings:
                detail = "Kiitoteiden tosisuunnat puuttuvat."
            else:
                detail = " · ".join(
                    f"RWY {rwy} {component_text(wind.component(course))}" for rwy, course in sorted(bearings.items())
                )
            out.append(f"<small>{escape(detail)}</small>")
        out.append("</div>")
    return "".join(out) + "</details>"


def airport_details(f, now, bulletin):
    c = f.code
    out = ['<div class="detail-body"><h3>Aukiolo seuraavat 24 h</h3><div class="hours-list">']
    for p in f.hours:
        out.append(f"<div>{range_tag(p.start, p.end)} <b>{p.value}</b></div>")
    out.append("</div>")
    refs = sorted({r.ref for r in f.rules if r.start < now + DAY and r.end > now})
    if f.info:
        hours = f.info.hours or "ATS-aukioloaikaa ei saatu AIP:stä"
        out.append(f'<p>AD 2.3 · {escape(hours)}. <a href="{escape(f.info.url)}">Kentän AIP</a></p>')
    if bulletin:
        out.append(
            '<p><a href="'
            + PIB
            + '">Fintraffic PIB</a> · '
            + time_tag(bulletin.issued, "short")
            + (f" · {escape(', '.join(refs))}" if refs else "")
            + "</p>"
        )
        notices = [n for n in bulletin.notices.get(c, ()) if n.start < now + DAY and n.end > now]
        if notices:
            out.append("<h3>Kentän NOTAMit · 24 h</h3>")
            for n in sorted(notices, key=lambda n: (not IMPORTANT_NOTICE.search(n.text), n.start, n.ref)):
                until = time_tag(n.end, "short") if n.end.year < 9999 else "PERM"
                out.append('<div class="notam-item"><b>' + escape(n.ref) + "</b> · "
                           + time_tag(n.start, "short") + "–" + until
                           + (" · D) " + escape(n.times) + " UTC" if n.times else "")
                           + "<p>" + escape(n.text) + "</p></div>")
    if c == "EFPO" and "AIP SUP 109/2026" in refs:
        out.append('<p><a href="' + PORI_SUP + '">Porin 17/35 suljettu · SUP 109/2026</a></p>')
    out.append(
        '<h3>Kiitotiesuunnat ja säärajat</h3><div class="table-wrap"><table><thead><tr>'
        "<th>RWY</th><th>Tosisuunta</th><th>Tuuli</th><th>ILS-sää</th><th>RNP-raja</th><th>RNP-sää</th></tr></thead><tbody>"
    )
    for row in f.approach["rows"]:
        lim = row["limits"]
        rnp = f"{lim[0]} ft / {lim[1]} m" if lim else "–"
        label = " (sulj.)" if row["closed"] else " (tarkista)" if row["uncertain"] else ""
        course = "–" if row["course"] is None else f"{row['course']:.2f}°"
        ils_cell, rnp_cell = row["ils"], row["rnp"]
        if f.approach["weather_only"] and not row["closed"]:
            if row["uncertain"] and not row["ils_check"] and ils_cell == "Tarkista":
                ils_cell = row["ils_weather"] + " · tarkista kiitotie"
            if row["uncertain"] and not row["rnp_check"] and rnp_cell == "Tarkista":
                rnp_cell = row["rnp_weather"] + " · tarkista kiitotie"
            if row["installed"] is None:
                ils_cell = "Laite vahvistamatta"
        out.append(
            f"<tr><td>{row['rwy']}{label}</td><td>{course}</td>"
            f"<td>{escape(component_text(row['component']))}</td><td>{escape(ils_cell)}</td>"
            f"<td>{rnp}</td><td>{escape(rnp_cell)}</td></tr>"
        )
    out.append("</tbody></table></div><h3>Kortin sääarvio</h3>")
    a = f.assessment
    if f.wx.known and a.taf_complete:
        out.append(
            f"<p>METARin ja seuraavan tunnin TAFin heikoimmat arvot · "
            f"{escape(weather_text(a.headline))}</p>"
        )
    else:
        out.append("<p>Tunnin vertailuun tarvitaan tuore METAR ja koko tunnin kattavat TAF-tiedot.</p>")
    out.append('<p>TAF seuraavat 8 h · pilvikatto / näkyvyys</p><div class="taf-list">')
    for s in f.segments:
        if s.start >= now + TREND_WINDOW:
            break
        value = weather_text(s.weather) if s.forecast and not s.forecast.problem else "TAF-tieto puuttuu"
        out.append(f"<div>{range_tag(s.start, min(s.end, now + TREND_WINDOW))} · {escape(value)}</div>")
    out.extend(("</div>", taf_wind_html(f.wind_periods), "<h3>METAR ja TAF</h3>"))
    if f.metar:
        out.append(
            "<p>METAR · " + time_tag(f.metar.at, "short") + (" · ei käytössä nykyarviossa" if not f.fresh else "") + "</p>"
            "<pre>" + escape(f.metar.raw) + "</pre>"
        )
    else:
        out.append("<p>METAR puuttuu.</p>")
    used = {s.forecast for s in f.segments if s.forecast}
    if a.comparison_taf:
        used.add(a.comparison_taf)
    if not used and f.forecasts:
        used.add(f.forecasts[0])
    for fc in sorted(used, key=lambda t: t.issued):
        if {"NIL", "CNL"} & set(fc.raw.rstrip("=").split()):
            validity = " · ennuste puuttuu tai on peruttu"
        else:
            validity = " · voimassa " + range_tag(fc.start, fc.end)
            if fc.problem:
                validity += " · " + escape(fc.problem)
        out.append(
            "<p>TAF annettu "
            + time_tag(fc.issued, "short")
            + validity
            + "</p><pre>"
            + escape(fc.raw)
            + "</pre>"
        )
    if not used:
        out.append("<p>TAF puuttuu.</p>")
    out.append("</div>")
    return "".join(out)


def next_hours(periods):
    state = periods[0].value
    if len(periods) == 1:
        return {"Auki": "Auki koko 24 h", "Kiinni": "Kiinni koko 24 h", "Tarkista": "Aukiolo vahvistamatta"}[
            state
        ]
    if state == "Auki":
        return "Auki " + time_tag(periods[0].end, "short") + " asti"
    nxt = next((p for p in periods if p.value == "Auki"), None)
    if nxt:
        return ("Aukeaa " if state == "Kiinni" else "Vahvistettu auki ") + time_tag(nxt.start, "short")
    return "Aukioloajat"


def card_html(f, now, bulletin):
    c, a = f.code, f.approach
    cls = css_color(f.assessment.color)
    gradient, trend = trend_html(f.assessment.trend, now)
    state = f.hours[0].value
    statecls = {"Auki": "open", "Kiinni": "closed", "Tarkista": "unsure"}[state]
    obs_wind = escape(a["wind"].label) if a["wind"] else "—"
    if not f.info:
        ils_note = "200 ft / 550 m · ILS-laite vahvistamatta"
    else:
        ils_note = "RWY " + a["ils_rwy"] if a["ils_rwy"] else ""
    rnp_note = a["rnp_rwy"]
    if rnp_note and (a["fav"] or a["weather_only"]):
        rnp_note = "RWY " + rnp_note
    suffix = "-sää" if a["weather_only"] else ""
    ats_note = ""
    if state == "Tarkista":
        ats_note = '<div class="ats-note">ATS-aukiolo vahvistamatta. Arvio perustuu säähän.</div>'
    if a["weather_only"] and a["closed_runways"]:
        ats_note += '<div class="mt">Julkaistu sulku · RWY ' + escape(a["closed_runways"]) + '</div>'
    if a["weather_only"] and a["checks"]:
        ats_note += '<div class="mt">Tarkista rajoitukset · ' + escape(", ".join(a["checks"])) + '</div>'
    notices = bulletin.notices.get(c, ()) if bulletin else ()
    restrictions = {r.ref for r in f.rules if r.kind not in {"hours", "extra"} and r.start <= now < r.end}
    for n in notices:
        if n.ref in restrictions:
            ats_note += '<div class="mt">NOTAM ' + escape(n.ref) + ' · ' + escape(n.text) + '</div>'
    other_count = sum(n.ref not in restrictions and IMPORTANT_NOTICE.search(n.text) is not None
                      and n.start < now + DAY and n.end > now
                      and not any(r.ref == n.ref and r.kind in {"hours", "extra"} for r in f.rules)
                      for n in notices)
    if other_count:
        ats_note += f'<div class="ats-note">NOTAM · {other_count} muuta tiedotetta 24 h · avaa tiedot</div>'
    tail = f'<div class="mt">{escape(a["tail"])}</div>' if a["tail"] else ""
    coverage = []
    if not f.fresh:
        if not f.metar:
            coverage.append("METAR puuttuu")
        elif now - f.metar.at > MAX_METAR_AGE:
            coverage.append("METAR vanhentunut")
        elif f.metar.at < expected_observation(now):
            coverage.append("Odotetaan uutta METARia")
        else:
            coverage.append("METAR vahvistamatta")
    else:
        if f.metar.at < expected_observation(now):
            coverage.append("Edellinen METAR")
        if not f.wx.known:
            coverage.append("METAR vajaa")
    if not f.assessment.taf_complete:
        coverage.append(
            "TAF +1 h vajaa"
            if any(s.forecast and not s.forecast.problem for s in f.segments if s.start < now + HOUR)
            else "TAF +1 h puuttuu"
        )
    note = '<div class="coverage">' + " · ".join(coverage) + "</div>" if coverage else ""
    first_hour_note = ""
    headline = f.assessment.headline
    by_time = defaultdict(list)
    for label, stamp in f.assessment.forecast_limits:
        by_time[stamp].append(label.lower())
    for stamp, labels in sorted(by_time.items()):
        timing = "nyt" if stamp == now else time_tag(stamp) + " alkaen"
        first_hour_note += '<div class="hour-limit">TAF · ' + " ja ".join(labels) + " · " + timing + "</div>"
    metar_time = ""
    if f.metar:
        minutes_old = int((now - f.metar.at).total_seconds() // 60)
        metar_time = (" " + time_tag(f.metar.at) +
                      f' · <span data-age-at="{f.metar.at.isoformat()}">{minutes_old} min sitten</span>')
    layers_class = " multi-sky" if headline.ceiling == NO_CEILING and " " in (headline.sky or "") else ""
    return (
        f'<article class="card c{cls}{layers_class}" data-airport="{c}" data-color="{cls}" aria-label="{c}, {CLASS_NAMES[cls]}"{gradient}>'
        f'<div class="card-head"><div><div class="card-id">{station_code(c, True)}</div>'
        f'<div class="airport-name">{escape(AIRPORTS[c])}</div></div><div class="service-stack">'
        f'<span class="service {statecls}"><i></i>ATS {state.lower()}</span>{alert_html(f)}</div></div>'
        f'<div class="weather"><small>METAR{metar_time}</small><small>Heikoin sää · nyt + 1 h</small>'
        f'<span>{escape(weather_text(headline))}</span></div>{first_hour_note}'
        f'<div class="runway"><span>Tuuli-RWY</span> <b>{escape(a["wind_label"])}</b> <small>{obs_wind}</small></div>'
        f'<div class="approaches"><div><span>ILS{suffix}</span> {text_status(a["ils"])} <small>{escape(ils_note)}</small></div>'
        f"<div><span>RNP{suffix}</span> {text_status(a['rnp'])} <small>{escape(rnp_note)}</small></div></div>{ats_note}{tail}{trend}{note}"
        '<details class="field-detail"><summary><span>'
        + next_hours(f.hours)
        + '</span><i class="chevron" aria-hidden="true"></i></summary>'
        + airport_details(f, now, bulletin)
        + "</details></article>"
    )


def timeline_html(periods, which):
    rail, options, chronology = [], [], []
    for i, p in enumerate(periods):
        names, col = p.value
        pct = 100 * (p.end - p.start) / DAY
        label = " / ".join(names) if names else "Tieto puuttuu"
        more = f"<small> +{len(names) - 1}</small>" if len(names) > 1 else ""
        shown = station_code(names[0], True) + more if names else "Ei tietoa"
        rail.append(
            f'<button class="band b{css_color(col)}" style="width:{pct:.8f}%" data-index="{i}" '
            f'aria-label="{escape(label)}" title="{escape(label)}"><span>{shown}</span></button>'
        )
        options.append(
            f'<option value="{i}">{p.start.astimezone(LOCAL):%d.%m. %H.%M} · {escape(label)}</option>'
        )
        chronology.append(
            f"<li>{range_tag(p.start, p.end)} <span>{codes_html(names) or 'Tieto puuttuu'}</span></li>"
        )
    ticks = [time_tag(periods[0].start + timedelta(hours=x), "clock") for x in (0, 6, 12, 18, 24)]
    firstnames = periods[0].value[0]
    scope = '<p class="track-scope">' + " · ".join(FOCUS) + ' · ATS-tilasta riippumatta</p>' if which == "main" else ""
    return (
        f'<div class="track-set" id="track-{which}"' + ("" if which == "open" else " hidden") + ">"
        + scope
        + '<div class="plot"><div class="axis"><div class="rail">'
        + "".join(rail)
        + '</div><div class="ticks">'
        + "".join(ticks)
        + "</div></div></div>"
        '<div class="track-bottom"><div class="selected"><div class="steps"><button class="prev" aria-label="Edellinen jakso">‹</button>'
        '<button class="next" aria-label="Seuraava jakso">›</button></div><span class="chosen-time">'
        + range_tag(periods[0].start, periods[0].end)
        + '</span><span class="chosen-codes">'
        + (codes_html(firstnames) or "Tieto puuttuu")
        + "</span></div>"
        '<details class="chronology"><summary>Kaikki jaksot</summary><ol>'
        + "".join(chronology)
        + "</ol></details>"
        '<label class="sr-only">Valitse ennustejakso<select class="choose-segment">'
        + "".join(options)
        + "</select></label>"
        "</div></div>"
    )


STYLE = """
:root{color-scheme:light;--ink:#172b30;--muted:#465b60;--edge:#cdd8d8;--paper:#f4f6f3;--night:#143439}
*{box-sizing:border-box}body{margin:0;background:var(--paper);color:var(--ink);font:15px/1.35 "Inter","Segoe UI",Arial,sans-serif}
main{width:min(1500px,100%);margin:auto;padding:16px clamp(12px,3vw,42px) 25px}h1,h2,h3,p{margin:0}
header,.headrow,.card-head,.section-head,.track-bottom,.selected,.switch,.filters{display:flex;align-items:center}
header,.headrow,.card-head,.section-head,.track-bottom{justify-content:space-between;gap:12px}
header{margin-bottom:13px}h1{font-size:clamp(26px,3.3vw,43px);line-height:1.04;letter-spacing:-.055em;font-weight:680}
.updated{margin-top:5px;font-size:.81rem;color:var(--muted)}button,select{font:inherit}button,summary{cursor:pointer}
button:focus-visible,summary:focus-visible,a:focus-visible,select:focus-visible{outline:3px solid #1974a3;outline-offset:3px}
.switch{border:1px solid #c2cfce;border-radius:6px;padding:2px;gap:2px;flex-shrink:0}
.switch button{border:0;border-radius:4px;padding:4px 9px;background:transparent;color:inherit;font-size:.77rem;white-space:nowrap}
.switch [aria-pressed=true]{background:white;box-shadow:0 1px 3px #1533382a;font-weight:700}
.hero{background:var(--night);color:#f2f7f2;border-radius:13px;padding:14px 20px 11px}.hero h2{font-size:clamp(19px,2.1vw,28px);font-weight:620;letter-spacing:-.035em}
.hero .switch{border-color:#5a7376;background:#1a3e43}.hero .switch [aria-pressed=true]{background:#e6eeea;color:var(--ink)}
.rail{display:flex;margin-top:12px;isolation:isolate;border-radius:5px;overflow:hidden;height:37px;background:#627476}
.band{container-type:inline-size;border:0;padding:0;min-width:0;overflow:hidden;color:#162d2b;font:500 .84rem Consolas,monospace;white-space:nowrap;box-shadow:inset -1px 0 #465f57}
.band:last-child{border:0}.band:hover,.band.active{box-shadow:inset 0 -4px 0 #213d3c}.band:focus-visible{outline-offset:-3px}
@container(max-width:37px){.band span{display:none}}@container(max-width:62px){.band small{display:none}}
.band small{font-size:.77rem}.steps{display:flex;gap:3px}.steps button{color:inherit;background:transparent;border:1px solid #6f8b8b;border-radius:4px;padding:0 6px;font-size:1rem;line-height:1.1}.steps button:disabled{opacity:.35}
.b0{background:#ff9698}.b1{background:#ffbf7c}.b2{background:#f8e179}.b3{background:#99dfaf}
.b4{background:repeating-linear-gradient(130deg,#8ea0a0 0 3px,#becbca 3px 7px)}
.ticks{display:flex;justify-content:space-between;margin-top:3px;color:#c1d2d1;font:11px Consolas,monospace}
.track-bottom{padding-top:7px;align-items:start}.selected{gap:10px;flex-wrap:wrap}.chosen-time{color:#d7e4e0;font-size:.78rem}
.chosen-codes{font-family:Consolas,monospace}.chronology{font-size:.77rem;flex-shrink:0}.chronology summary{color:#e4ede8}
.chronology ol{margin:9px 0;padding-left:17px}.chronology li{padding:3px 0}.chronology li span{margin-left:8px}
.section-head{margin:14px 0 8px;align-items:end}.section-head h2{font-size:21px;letter-spacing:-.03em}.best-line{font-size:.83rem;color:var(--muted);margin-top:2px}.best-line .leaders{color:var(--ink)}
.filters{flex-wrap:wrap;gap:5px}.filter{color:#274342;border:1px solid #c5d3d2;background:white;border-radius:5px;padding:3px 7px;font-size:.74rem;white-space:nowrap}
.filter[aria-pressed=true]{outline:2px solid #24494e;outline-offset:0}.dot{display:inline-block;width:8px;height:8px;border-radius:50%;background:var(--accent);margin-right:4px}
:root{--tone-3:#ccebd2;--tone-2:#fbefb5;--tone-1:#ffdab8;--tone-0:#f9c9c8;--tone-4:#e6e9e9}
.c3{--bg:var(--tone-3);--accent:#30754e;--stroke:#a8cdb3}.c2{--bg:var(--tone-2);--accent:#836800;--stroke:#d9c982}
.c1{--bg:var(--tone-1);--accent:#ad591c;--stroke:#e5b184}.c0{--bg:var(--tone-0);--accent:#9a343e;--stroke:#dfaaaa}
.c4{--bg:var(--tone-4);--accent:#66777a;--stroke:#bcc7c8}
.board{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:8px;align-items:stretch}
.card{min-width:0;position:relative;background:var(--bg);border:1px solid var(--stroke);border-left:4px solid var(--accent);border-radius:8px;padding:8px 11px 5px}
.card-id{font:400 1.48rem/1.05 "IBM Plex Mono",Consolas,monospace;letter-spacing:-.052em}.card-id strong,.chosen-codes strong,.band strong{font-weight:800}
.airport-name{font-size:.78rem;line-height:1.25;color:#314747}
.card[style]{background:linear-gradient(90deg,var(--bg) 0%,transparent 15%),linear-gradient(180deg,var(--bg) 0%,transparent 58%),var(--trend)}
.card-head{align-items:flex-start}.service-stack{display:grid;justify-items:end;gap:3px;flex-shrink:0}.wx-alert{position:relative;font-size:.73rem}
.wx-alert summary{display:flex;align-items:center;gap:4px;list-style:none;color:#872a21;font-weight:700;line-height:1.2}
.wx-alert summary b{display:grid;place-items:center;width:15px;height:15px;color:white;background:#9c3126;border-radius:50%;font:800 .69rem/1 Arial,sans-serif}
.wx-alert[open]{z-index:9}.alert-body{position:absolute;z-index:2;right:0;top:calc(100% + 4px);width:min(270px,75vw);padding:10px 12px;border:1px solid #cfa19a;background:#fffaf6;border-radius:7px;box-shadow:0 4px 14px #253c3829}
.alert-body ul{margin:5px 0;padding-left:14px}.alert-body p{font-size:.69rem;color:var(--muted)}
.weather small,.trend-row>span:first-child{font:600 .64rem/1.1 "Segoe UI",Arial,sans-serif;letter-spacing:.03em;color:#3d5354}
.trend-row{display:flex;align-items:center;flex-wrap:wrap;gap:3px 6px;margin:2px 0 4px;font-size:.72rem;font-variant-numeric:tabular-nums}
.change{display:inline-flex;align-items:center;gap:3px;font-weight:600}.marker{display:inline-block;width:0;height:0;border-left:4px solid transparent;border-right:4px solid transparent}
.marker.down{border-top:7px solid var(--accent)}.marker.up{border-bottom:7px solid var(--accent)}.marker.gap,.marker.resume{width:7px;height:7px;border:1px solid var(--accent)}.marker.gap{background:repeating-linear-gradient(130deg,#879796 0 1px,white 1px 3px)}.marker.resume{background:var(--accent)}
.coverage,.ats-note,.taf-list,.hour-limit{font-size:.75rem}.coverage,.ats-note,.hour-limit{margin:1px 0 3px;color:#354b4a}.hour-limit{font-weight:600}.taf-list div{padding:3px 0;border-bottom:1px solid #e4eaea}
.card-key{font-size:.77rem;line-height:1.3;color:var(--muted);margin:0 0 7px}
@media(max-width:600px){.alert-body{position:static;width:auto;margin-top:3px}.card:has(.wx-alert[open]){grid-column:span 2}.service-stack:has(.wx-alert[open]){flex-shrink:1}.card-head:has(.wx-alert[open]){gap:4px}}
.service{font-size:.68rem;white-space:nowrap;font-weight:600;border:1px solid #58716f44;background:#ffffff75;border-radius:7px;padding:1px 5px;color:#344a49}
.service i{display:inline-block;width:6px;height:6px;margin-right:4px;border-radius:50%;background:#697c79}
.service.open i{background:#24724f}.service.closed i{background:#99343d}.service.unsure i{background:#927125}
.weather{container-type:inline-size;font-size:1.03rem;font-weight:650;font-variant-numeric:tabular-nums;margin:5px 0 2px}.weather b{font-weight:400;color:#73837e}
.weather>small{display:block;margin-bottom:2px}
.weather>span{display:block;white-space:nowrap;overflow-x:auto;font-size:clamp(.84rem,9cqi,1.03rem)}
.card.multi-sky{grid-column:span 2}
.multi-sky .weather>span{font-size:clamp(.84rem,4.4cqi,1.03rem)}
.runway,.approaches,.mt{font-size:.79rem;line-height:1.36}.runway small,.approaches small{font-size:.73rem;color:#3c5050}.runway small{margin-left:3px}
.approaches{display:flex;gap:3px 13px;flex-wrap:wrap;margin-top:2px}.approaches span,.runway span{color:#3a5250}
.result{font-size:.77rem}.result.ok{color:#145338}.result.no{color:#892a35}.result.maybe{color:#4b5051}.mt{font-size:.72rem;font-weight:650;color:#843c28}
.field-detail{position:relative;margin-top:5px;border-top:1px solid #344d452c;padding:4px 0 0}.field-detail>summary{list-style:none;display:flex;justify-content:space-between;align-items:center;gap:4px;font-size:.73rem;color:#334d49}
summary::-webkit-details-marker{display:none}.field-detail[open]{z-index:5}
.chevron{display:inline-block;width:6px;height:6px;margin:0 3px 3px;border:solid currentColor;border-width:0 1.5px 1.5px 0;transform:rotate(45deg)}.field-detail[open] .chevron{transform:rotate(225deg);margin:3px 3px 0}
.card{display:flex;flex-direction:column}.field-detail{margin-top:auto}.approaches,.mt{margin-bottom:3px}
.plot{overflow-x:auto;scrollbar-width:thin;scrollbar-color:#819994 var(--night)}
.detail-body{position:relative;max-height:70vh;overflow:auto;background:white;border:1px solid #b6c8c8;border-radius:8px;padding:14px;margin:6px 0}
.card:has(.field-detail[open]){grid-column:span 2}.detail-body h3{font-size:.92rem;margin:10px 0 5px}.detail-body h3:first-child{margin-top:0}
.detail-body p,.detail-body pre,.hours-list{font-size:.77rem}.detail-body p{margin:5px 0}.notam-item{font-size:.77rem;border-bottom:1px solid #d5dedb;padding:4px 0}.notam-item p{overflow-wrap:anywhere}.hours-list div{display:flex;gap:5px;justify-content:space-between;padding:3px 0;border-bottom:1px solid #ecefee}
.taf-wind{margin:10px 0;font-size:.79rem}.taf-wind summary{color:#205760;font-weight:650}.wind-period{padding:7px 0;border-bottom:1px solid #e4eaea}.wind-period p{margin:4px 0 1px}.wind-period small{display:block;color:#344d45}.track-scope{font-size:.77rem;margin:6px 0;color:#d9e8e4}
.table-wrap{overflow:auto}table{border-collapse:collapse;white-space:nowrap;width:100%;font-size:.73rem;text-align:left}th,td{padding:3px 5px;border-bottom:1px solid #e4eaea}
pre{white-space:pre-wrap;overflow-wrap:anywhere;padding:7px;background:#edf2f2;border-radius:5px;margin:3px 0}
.foot{margin-top:13px;padding-top:8px;border-top:1px solid var(--edge);font-size:.76rem;color:var(--muted)}
.foot p{margin:4px 0}.foot summary,a{color:#205760}.foot a{white-space:nowrap}.notice{font-size:.82rem;padding:7px 10px;background:#fff0c8;border-radius:5px;margin-bottom:8px}
.sr-only{position:absolute;width:1px;height:1px;overflow:hidden;clip-path:inset(50%)}[hidden]{display:none!important}
@media(min-width:1450px){.board{gap:10px}.card{padding:11px 14px 7px}.weather{margin:7px 0 3px}}
@media(max-width:1000px){.board{grid-template-columns:repeat(3,minmax(0,1fr))}}
@media(max-width:760px){.board{grid-template-columns:repeat(2,minmax(0,1fr))}.section-head{align-items:start;flex-wrap:wrap}.hero{padding:12px}.hero .headrow{flex-wrap:wrap}}
@media(max-width:480px){main{padding:12px 8px}header{gap:4px}.board{gap:6px}.card{padding:7px 6px 4px;border-left-width:3px}.card-id{font-size:1.21rem}.card-head{gap:2px}.service{font-size:.6rem}.airport-name{font-size:.7rem}.airport-name span{display:block}.runway,.approaches{font-size:.74rem}.approaches{gap:1px 7px}.chronology[open]{max-width:100%;width:100%}.track-bottom:has(.chronology[open]){flex-wrap:wrap}.band{font-size:.67rem}.selected{gap:2px 6px}.chronology li span{display:block;margin-left:0}}
@media(max-width:600px){.axis{min-width:880px}.plot{margin-top:5px;padding-bottom:3px}.rail{margin-top:3px}}
@media(min-width:1001px) and (max-height:820px){main{padding-top:8px}header{margin-bottom:8px}h1{font-size:30px}.hero{padding:8px 14px}.hero h2{font-size:21px}.rail{margin-top:7px;height:28px}.section-head{margin:8px 0 5px}.card{padding:6px 9px 5px}.card-id{font-size:1.32rem}.weather{margin:3px 0 1px}.field-detail{padding-top:3px}.foot{margin-top:6px}.board{gap:6px}}
@media screen and (min-width:1200px) and (max-height:925px){.board{grid-template-columns:repeat(6,minmax(0,1fr))}}
.live-strip{display:flex;align-items:center;gap:.45rem .85rem;flex-wrap:wrap;font-size:.83rem;color:#425568;line-height:1.55;margin:.4rem 0 1rem}.live-strip a{color:inherit}.live-strip [role=status]{font-weight:650;margin-right:.65rem}
.live-strip .refresh-weather{display:inline-flex;align-items:center;min-height:44px;padding:0 .9rem;border-radius:6px;background:var(--night);color:white;text-decoration:none;font-weight:650}
.refresh-weather:hover{background:#245056}.live-strip[aria-busy=true] .refresh-weather{opacity:.75}.live-strip .refresh-weather[hidden]{display:none}
.live-strip[data-state=warning] [role=status]{color:#88420f}#live-messages{flex-basis:100%}#live-messages summary{cursor:pointer;color:#205760}
#live-raw{max-height:45vh;overflow:auto;padding-right:.4rem}#live-raw p{margin:.5rem 0 0}#live-raw pre{font-size:.77rem}
body:is(.wx-unavailable,.wx-expired) :is(.hero,.board,.section-head,.card-key,.foot){display:none}
@media print{.live-strip .refresh-weather{display:none}}
@media print{.filters,.switch,.chevron{display:none}.axis{min-width:0}.board{grid-template-columns:repeat(3,1fr)}.card,.hero,.band{print-color-adjust:exact;break-inside:avoid}main{padding:0}}
"""

SCRIPT = """
const all = (q, root=document) => [...root.querySelectorAll(q)];
const byId = id => document.getElementById(id);
let zone = "Europe/Helsinki";
function dates() {
  const fmt = new Intl.DateTimeFormat("fi-FI",{timeZone:zone,day:"2-digit",month:"2-digit",year:"numeric",hour:"2-digit",minute:"2-digit",hourCycle:"h23"});
  const clock = (at,kind) => {
    const p = Object.fromEntries(fmt.formatToParts(new Date(at)).map(x=>[x.type,x.value]));
    const day = p.day+"."+p.month+".", hour=p.hour+"."+p.minute;
    return kind==="clock" ? hour : kind==="date" ? day : day+(kind==="full" ? p.year : "")+" "+hour;
  };
  all("time[data-fmt]").forEach(t=>{t.textContent=clock(t.dateTime,t.dataset.fmt)});
  all(".zone-text").forEach(s=>s.textContent=zone==="UTC" ? "UTC" : "Suomen aikaa");
  all(".track-set").forEach(track=>{
    const lis=all(".chronology li",track);
    all(".choose-segment option",track).forEach((o,i)=>o.textContent=lis[i].textContent);
    all(".band",track).forEach((b,i)=>{b.title=lis[i].textContent;b.setAttribute("aria-label",b.title)});
  });
}
function bindDashboard() {
  all("[data-zone]").forEach(b=>b.onclick=()=>{
    zone=b.dataset.zone;all("[data-zone]").forEach(x=>x.setAttribute("aria-pressed",x===b));dates();
  });
  all(".track-set").forEach(track=>{
    const bands=all(".band",track), list=all(".chronology li",track), pick=track.querySelector("select");
    const prev=track.querySelector(".prev"), next=track.querySelector(".next");
    function choose(i) {
      bands.forEach((b,j)=>{b.classList.toggle("active",i===j);b.setAttribute("aria-pressed",i===j)});
      const times=all("time",list[i]);
      const when=track.querySelector(".chosen-time");
      when.replaceChildren(times[0].cloneNode(true),"–",times[1].cloneNode(true));
      track.querySelector(".chosen-codes").replaceChildren(...[...list[i].lastElementChild.childNodes].map(n=>n.cloneNode(true)));
      pick.value=i;
      prev.disabled=i===0;next.disabled=i===bands.length-1;
      const plot=track.querySelector(".plot"), band=bands[i];
      if(plot.offsetWidth && plot.scrollWidth>plot.clientWidth) {
        plot.scrollLeft+=band.getBoundingClientRect().left-plot.getBoundingClientRect().left-(plot.clientWidth-band.offsetWidth)/2;
      }
    }
    bands.forEach((b,i)=>b.onclick=()=>choose(i));
    prev.onclick=()=>choose(Number(pick.value)-1); next.onclick=()=>choose(Number(pick.value)+1);
    pick.onchange=()=>choose(Number(pick.value));choose(0);
  });
  all("[data-track]").forEach(b=>b.onclick=()=>{
    all("[data-track]").forEach(x=>x.setAttribute("aria-pressed",x===b));
    all(".track-set").forEach(t=>t.hidden=t.id!=="track-"+b.dataset.track);
  });
  all("[data-filter]").forEach(b=>b.onclick=()=>{
    all("[data-filter]").forEach(x=>x.setAttribute("aria-pressed",x===b));
    all(".card").forEach(c=>c.hidden=b.dataset.filter!=="all" && c.dataset.color!==b.dataset.filter);
  });
  all(".field-detail").forEach(d=>d.addEventListener("toggle",()=>{
    if(d.open) all(".field-detail[open]").forEach(other=>{if(other!==d) other.open=false;});
  }));
  dates();
}
bindDashboard();
function expectedCycle(ms) {
  return Math.floor((ms-21*60000)/(30*60000))*(30*60000) + 20*60000;
}
function checkAge() {
  all("[data-age-at]").forEach(span=>{
    const minutes=Math.floor((Date.now()-Date.parse(span.dataset.ageAt))/60000);
    span.textContent=minutes+" min sitten";
  });
  const reportTime=document.querySelector("header time").dateTime;
  const old=Date.now()-Date.parse(reportTime)>90*60*1000;
  const expired=!!byId("live-controls") && Date.parse(reportTime)<expectedCycle(Date.now());
  document.body.classList.toggle("wx-expired",expired);
  const note=byId("snapshot-note");
  if(expired) note.textContent="Edellinen sääarvio on aiemmalta havaintokierrokselta. Odotetaan suoran säähaun tulosta.";
  note.hidden=document.body.classList.contains("wx-unavailable") || (!old && !expired);
  byId("current-title").textContent=old ? "Kentät päivityshetkellä" : "Kentät nyt";
}
checkAge(); setInterval(checkAge,60000);
"""


PUBLICATION_SCRIPT = """
const displayed = Date.parse(document.querySelector("header time").dateTime);
let checking = false;
async function checkPublication() {
  if (checking || document.hidden || !["http:", "https:"].includes(location.protocol)) return;
  checking = true;
  try {
    const minute = String(Math.floor(Date.now() / 60000));
    const marker = new URL("paivitys.txt", location.href);
    marker.searchParams.set("t", minute);
    const response = await fetch(marker, {cache: "no-store"});
    if (!response.ok || !(Date.parse((await response.text()).trim()) > displayed)) return;
    if (byId("live-controls")?.getAttribute("aria-busy") === "true") return;
    const page = new URL(location.href);
    if (page.searchParams.get("paivitys") === minute) return;
    page.searchParams.set("paivitys", minute);
    location.replace(page.href);
  } catch {
    // Keep the open report when the connection is unavailable.
  } finally {
    checking = false;
  }
}
checkPublication();
setInterval(checkPublication, 60000);
document.addEventListener("visibilitychange", checkPublication);
"""


def html_report(
    now, fields, open_track, all_track, bulletin, warnings, refresh=None, *,
    hosted=False, next_run=None, live_seed=None, live_view=False,
):
    values = {c: f.assessment.first_hour for c, f in fields.items() if f.hours[0].value == "Auki"}
    winners, _ = best_codes(values)
    observed_vis = {c: fields[c].wx.visibility for c in values}
    most_vis = max(observed_vis.values(), default=-1)
    vis_winners = sorted(
        (c for c, visibility in observed_vis.items() if visibility == most_vis and most_vis >= 0),
        key=airport_priority,
    )
    count_by_color = [sum(css_color(f.assessment.color) == k for f in fields.values()) for k in range(5)]
    main_track = weather_leads({c: fields[c] for c in FOCUS if c in fields}, now, open_only=False)

    parts = [
        '<!doctype html><html lang="fi"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">',
        ('<link rel="apple-touch-icon" sizes="180x180" href="./meteomaatti-180.png">'
         '<link rel="icon" type="image/png" sizes="192x192" href="./meteomaatti-192.png">'
         '<link rel="manifest" href="./meteomaatti.webmanifest">'
         '<meta name="apple-mobile-web-app-title" content="Meteomaatti">'
         '<meta name="theme-color" content="#143439">') if hosted else "",
        f'<meta http-equiv="refresh" content="{refresh * 60}">'
        if refresh and refresh != 30 and not hosted
        else "",
        "<title>Suomen lentosää 3 · 12 kenttää</title><style>",
        STYLE,
        "</style></head><body><main>",
        '<header><div><h1>Suomen lentosää</h1><p class="updated">12 kenttää · '
        + ("Sääarvio laskettu " if live_view else "Julkaistu " if live_seed else "Päivitetty "),
        time_tag(now, "full"),
        f' <span class="zone-text">{ZONE_NAME}</span></p></div>'
        '<div class="switch" aria-label="Aikavyöhyke"><button data-zone="Europe/Helsinki" aria-pressed="true">Suomi</button>'
        '<button data-zone="UTC" aria-pressed="false">UTC</button></div></header>',
    ]
    if live_seed or live_view:
        stamp = live_seed["published"] if live_seed else now.isoformat()
        ats_label = "ATS-tietojen julkaisu"
        if live_seed and live_seed.get("workflowUrl"):
            ats_label = (
                f'<a href="{escape(live_seed["workflowUrl"])}" target="_blank" rel="noopener" '
                'title="Avaa työnkulku ja valitse Run workflow julkaistaksesi uuden raportin">'
                'ATS-julkaisu GitHubissa</a>'
            )
        parts.append(
            '<div class="live-strip" id="live-controls">'
            '<a class="refresh-weather" id="refresh-weather" href="?paivita=1" hidden>Päivitä sää ja ATS</a>'
            '<div><span id="live-status" role="status" aria-atomic="true">Näytössä GitHubissa julkaistu sääarvio.</span> '
            + ats_label + ' <time id="ops-stamp" data-fmt="short" datetime="' + stamp + '">'
            + utc(stamp).astimezone(LOCAL).strftime("%d.%m. %H.%M") + '</time> · '
            '<span id="pib-time">PIB · ' + (time_tag(bulletin.issued, "short") if bulletin else "puuttuu") + '</span> · '
            '<a href="https://www.ilmailusaa.fi/weather-flightpath.html?location">Ilmatieteen laitos</a> · '
            '<a href="https://api.met.no/weatherapi/tafmetar/1.0/documentation">MET Norway</a> '
            '(<a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a>). '
            '</div><span id="pib-fetch-status"></span><details id="live-messages" hidden><summary>Viimeisimmät sanomat kentittäin</summary>'
            '<div id="live-raw"></div></details></div>'
        )
    stale_help = "Tarkista julkaisun päivitysaika." if hosted or live_view else "Hae uudet säät ajamalla lentosaa.py."
    parts.append(
        f'<p hidden class="notice" id="snapshot-note">Tämä tilannekuva on yli 90 minuuttia vanha. {stale_help}</p>'
    )
    parts += [f'<p class="notice">{escape(w)}</p>' for w in warnings]
    parts += [
        '<section class="hero"><div class="headrow"><h2>Paras ennustettu kenttä · TAF 24 h</h2>'
        '<div class="switch" aria-label="Aikajanan kentät"><button data-track="open" aria-pressed="true" aria-controls="track-open">ATS auki</button>'
        '<button data-track="all" aria-pressed="false" aria-controls="track-all">Kaikki kentät</button>'
        '<button data-track="main" aria-pressed="false" aria-controls="track-main">Pääkentät</button></div></div>',
        timeline_html(open_track, "open"),
        timeline_html(all_track, "all"),
        timeline_html(main_track, "main"),
        "</section>",
        '<section><div class="section-head"><div><h2 id="current-title">Kentät nyt</h2><p class="best-line">Paras avoin kenttä · METAR + TAF 1 h · <span class="leaders">',
        codes_html(winners) or "ei vahvistettua kenttää",
        '</span></p></div><div class="filters" aria-label="Väriluokka">',
        f'<button class="filter" data-filter="all" aria-pressed="true">Kaikki {len(fields)}</button>',
    ]
    for k in (3, 2, 1, 0, 4):
        if k == 4 and not count_by_color[k]:
            continue
        parts.append(
            f'<button class="filter c{k}" data-filter="{k}" aria-pressed="false" title="{escape(RULE_LABELS[k]) if k < 4 else "Vajaa tieto"}">'
            f'<i class="dot"></i>{CLASS_NAMES[k]} {count_by_color[k]}</button>'
        )
    parts += [
        '</div></div><p class="card-key">Vasen reuna näyttää METARin ja tunnin TAFin heikoimman luokan. Liukuväri kuvaa 8 h ennustetta. ▼ Sää heikkenee · ▲ Sää paranee.</p><div class="board">',
        *[card_html(f, now, bulletin) for f in sorted(fields.values(), key=field_order)],
        "</div></section>",
    ]
    parts += ['<footer class="foot">']
    if vis_winners:
        parts.append(
            "<p>Paras METAR-näkyvyys avoimilla kentillä · "
            + ("CAVOK" if all(fields[c].wx.cavok for c in vis_winners) else escape(short_vis(most_vis)))
            + " · "
            + codes_html(vis_winners)
            + "</p>"
        )
    parts += [
        "<p>Kortin Tuuli-RWY on METAR-tuulesta laskettu arvio. VT = vastatuuli, MT = myötätuuli. OK kertoo omien säärajojesi täyttymisestä.</p>",
        "<details><summary>Rajojen, palveluaikojen ja lähteiden tiedot</summary>",
        "<p>Luokan määrää huonompi säätekijä. Punainen ≤ 100 ft tai ≤ 549 m. Oranssi ≤ 200 ft tai ≤ 1 049 m, kun punainen raja ei täyty. "
        "Keltainen 300 ft ja näkyvyys ≥ 1 050 m. Vihreä ≥ 400 ft ja ≥ 1 050 m.</p>",
        "<p>Kortin pääluku näyttää erikseen alimman tiedossa olevan pilvikaton ja lyhimmän näkyvyyden. Kortin vasen reuna, suodatus ja parhaiden avointen kenttien vertailu käyttävät tuoretta METARia ja TAFin heikoimpia arvoja nykyhetkestä tunnin päähän. "
        "Puutteellinen tunti näkyy harmaana, paitsi jos punainen raja on jo todettu. Liukuväri näyttää TAFin peräkkäiset luokat todellisten muutosaikojen kohdalla. "
        "Viivoitettu neliö merkitsee ennustetiedon loppua ja täytetty neliö sen alkua. Kortin TAF-merkintä kertoo, milloin määräävä ennustearvo alkaa. Nyt voimassa oleva arvo merkitään sanalla ”nyt”.</p>",
        "<p>Huutomerkki vertaa tuoretta METARia havaintohetkellä voimassa olleeseen, siihen mennessä annettuun TAFiin. Havaittua pilvikattoa tai pystynäkyvyyttä (≤ 500 ft) "
        "verrataan ennustettuun pilvikattoon ja vallitsevaa näkyvyyttä (≤ 1 500 m) ennustettuun näkyvyyteen. Yksikin ennusteen alittava tekijä riittää. "
        "Suuntakohtainen näkyvyys ja kiitotienäkyvyys (RVR) käsitellään erillään huutomerkin vertailusta.</p>",
        "<p>ILS- ja RNP-rivit käyttävät samoja saatavilla olevia heikoimpia sääarvoja kuin kortin pääluku. Pilvikatto ja näkyvyys voivat perustua eri sanomiin ja ajankohtiin. ILS-säärajat ovat 200 ft ja 550 m. ILS-suunnat haetaan AIP:stä. Kun laitetieto puuttuu, kortti kertoo yleisten ILS-säärajojen täyttymisen ja merkitsee laitteen vahvistamattomaksi. RNP tarkistetaan tuulen suosiman suunnan omilla korkeuden ja näkyvyyden rajoillasi. "
        "Jokaisen suunnan arvot löytyvät kenttäkortin aukioloriviltä. METARista huomioidaan sekä vallitseva että suunnittainen näkyvyys. "
        "Lentotoiminnassa käytettävät menetelmäminimit, RVR ja käytössä oleva kiitotie tarkistetaan IAC:sta, NOTAMeista sekä ATIS/ATC:ltä.</p>",
        "<p>Laskentatuuli on perustuuli + puolet sen ylittävästä puuskasta. Sääntö koskee METARia ja TAFia. "
        "Vasta- ja myötätuulikomponentit lasketaan AIP:n kiitotien tosisuunnan mukaan. Kentän TAF-tuulijaksoissa näkyvät myös BECMG-siirtymän ja tilapäisten ryhmien tuulivaihtoehdot. "
        "Rinnakkaiset suunnat voivat jakaa tuulivalinnan. "
        "Vaihtelevalla tuulella ja tyynellä RNP esitetään kiitotiekohtaisesti. MT esitetään kaikille myötätuulisille ILS-suunnille.</p>",
        "<p>Aukiolo kuvaa ATS-palvelua ja tunnistettuja sulkemisia. Kortin aukioloriviltä näet kaikki vahvistetut jaksot ja lähdeviitteet. "
        "Epäselvä tai vanhentunut aukiolotieto merkitään tarkistettavaksi. Terminaalin, PPR:n ja muiden palvelujen ehdot ovat kentän AIP:ssä.</p>",
        "<p>Julkaistu tilannekuva käyttää enintään 90 minuutin ikäistä METARia. Suoran haun jälkeen nykyarvio edellyttää lähteestä vahvistettua, viimeisimmän odotetun kierroksen (:20 tai :50) tai sitä uudempaa havaintoa. Aikajana käyttää kenttien voimassa olevia TAF-jaksoja, myös lyhyitä ennusteita. "
        "BECMG-ryhmässä huononnus alkaa jakson alussa ja parannus jakson lopussa, erikseen kummallekin säätekijälle. TEMPO, PROB40 ja PROB40 TEMPO vaikuttavat vain huonontavilta osiltaan koko ryhmän ajan. PROB30 ja PROB30 TEMPO ohitetaan. "
        "Järjestyksen ratkaisevat sääluokka, pilvikatto ja näkyvyys. Tasatilanteessa kaikki jaetut ykköset näytetään. "
        "Päättynyttä ennustetta ei jatketa. Viivoitus tarkoittaa, ettei kyseiselle välille ole vertailukelpoista kenttää.</p>",
        "<p>Pilvikatto on alin BKN-, OVC- tai VV-arvo. Vertailuarvo on 5 000 ft, jos vain FEW/SCT, CAVOK, NSC tai NCD on ilmoitettu. "
        "Sanomassa ilmoitettu CAVOK sisältää vähintään 10 km:n näkyvyyden ja näkyy yksin. Muut pilvitiedot ja näkyvyys näytetään erikseen.</p>",
        '<p><a href="'
        + AIP
        + '">Fintraffic eAIP</a> · <a href="'
        + PIB
        + '">Fintraffic PIB</a> · <a href="'
        + SUP
        + '">AIP SUP</a> · '
        '<a href="'
        + AWC
        + '/data/api/">NOAA Aviation Weather Center</a></p></details></footer></main>',
    ]
    if live_view:
        return "".join(parts) + "</body></html>"
    parts.extend(["<script>", SCRIPT])
    if hosted:
        parts.append(PUBLICATION_SCRIPT)
    if live_seed:
        payload = json_data(live_seed).replace("<", "\\u003c")
        parts.extend(['</script><script type="application/json" id="weather-base">', payload,
                      "</script><script>", LIVE_SCRIPT])
    elif refresh == 30 and not hosted:
        # A local file cannot read its sibling over HTTP. Reopen it just after the next
        # fetch and at most once per minute while waiting for the writer to finish.
        check_at = (next_run or next_fetch(now)) + timedelta(seconds=15)
        parts.append(
            f"setTimeout(() => location.reload(), Math.max(60000, {int(check_at.timestamp() * 1000)} - Date.now()));"
        )
    parts.append("</script></body></html>")
    return "".join(parts)


def weather_version(observations, forecasts):
    """Compare issued products independently of the check time or a moving forecast window."""
    latest = []
    for code in AIRPORTS:
        if obs := observations.get(code):
            latest.append(("M", code, obs.at, obs.raw))
        if records := forecasts.get(code):
            taf = max(records, key=lambda report: report.revision)
            latest.append(("T", code, taf.issued, taf.start, taf.end, taf.raw))
    return hashlib.sha256(json_data(latest).encode()).hexdigest()


def weather_seed(now, obs, forecasts, issues, bulletin, warnings, *, operations_until=None):
    rows = [["M", c, o.at.isoformat(), "", "", o.raw] for c, o in obs.items()]
    for code, records in forecasts.items():
        rows.extend(
            ["T", code, f.issued.isoformat(), f.start.isoformat(), f.end.isoformat(), f.raw] for f in records
        )
    workflow = re.fullmatch(
        r"([\w.-]+/[\w.-]+)/\.github/workflows/([^/@]+\.ya?ml)@.+",
        os.environ.get("GITHUB_WORKFLOW_REF", ""),
    )
    config = Path(__file__).with_name("pib-url.txt")
    relay = config.read_text(encoding="utf-8-sig").strip() if config.is_file() else ""
    if relay and not re.fullmatch(r"https://[A-Za-z0-9.-]+\.workers\.dev(?:/pib)?/?", relay):
        raise ValueError("pib-url.txt: odotetaan Workerin https://…workers.dev-osoitetta")
    return {
        "published": now.isoformat(),
        "operationsUntil": (operations_until or now + DAY).isoformat(),
        "pibUrl": urljoin(relay, "/pib") if relay else "",
        "workflowUrl": f"https://github.com/{workflow[1]}/actions/workflows/{quote(workflow[2])}" if workflow else None,
        "weatherVersion": weather_version(obs, forecasts),
        "airports": list(AIRPORTS),
        "rows": rows,
        "issues": [
            [stamp.isoformat(), {c: asdict(info) for c, info in airports.items()}]
            for stamp, airports in issues
        ],
        "bulletin": asdict(bulletin) if bulletin else None,
        "warnings": warnings,
    }


def json_data(value):
    def serialize(item):
        if isinstance(item, datetime):
            return item.isoformat()
        if isinstance(item, (set, frozenset)):
            return sorted(item)
        raise TypeError(type(item).__name__)

    return json.dumps(value, default=serialize, ensure_ascii=False, separators=(",", ":"))


def live_operations(seed, now, latest_pib=None, candidate_pib=None, *, report_choice=False):
    published = utc(seed["published"])
    data = seed["bulletin"]
    operations_until = utc(seed["operationsUntil"]) if seed.get("operationsUntil") else published + DAY
    if now < published:
        early = ([], None, ["ATS-julkaisun aikaleima on tulevaisuudessa. Tarkista laitteen kellonaika."])
        return (*early, False) if report_choice else early
    issues = [
        (
            utc(stamp),
            {
                c: AirportInfo(i["bearings"], frozenset(i["ils"]), i.get("hours") or "", i["url"])
                for c, i in airports.items()
            },
        )
        for stamp, airports in seed["issues"] if now < operations_until
    ]
    warnings = []
    supplements = None
    if data and data["supplements"] is not None:
        supplements = {
            c: [
                Rule(
                    r["kind"],
                    utc(r["start"]),
                    utc(r["end"]),
                    tuple((utc(a), utc(b)) for a, b in r["windows"]),
                    r["priority"],
                    r["ref"],
                    tuple(r["targets"]),
                )
                for r in rules
            ]
            for c, rules in data["supplements"].items()
        }
    bulletin = None
    if data:
        notes = {
            c: [Notice(n["ref"], n["text"], utc(n["start"]), utc(n["end"]), n["times"]) for n in items]
            for c, items in data["notices"].items()
        }
        # The older publications selected notices only for their own 24 h horizon.
        bulletin = Bulletin(utc(data["issued"]), min(utc(data["end"]), published + DAY),
                            notes, set(data["errors"]), supplements)
    accepted = False
    for candidate, source in ((False, latest_pib), (True, candidate_pib)):
        if not source:
            continue
        try:
            incoming = parse_bulletin(source, now, allow_stale=True)
            if bulletin is None or incoming.issued >= bulletin.issued:
                # The eAIP editions and supplements were checked for this horizon.
                incoming.end = min(incoming.end, operations_until)
                incoming.supplements = supplements
                bulletin = incoming
                accepted = candidate
        except (SourceError, ValueError):
            warnings.append("Uuden PIB:n sisältöä tai tuoreutta ei voitu vahvistaa.")
    if not bulletin:
        warnings.append("Fintrafficin PIB puuttuu. ATS- ja NOTAM-tiedot vahvistamatta.")
    elif not bulletin.issued <= now < bulletin.issued + MAX_PIB_AGE or now >= bulletin.end:
        bulletin.errors = set(AIRPORTS)
        age = int((now - bulletin.issued).total_seconds() // 60)
        reason = (f"PIB on {age} min vanha (raja 90 min)." if age >= 90 else
                  "Julkaistun ATS- ja AIP-aineiston tarkastelujakso ei kata nykyhetkeä.")
        warnings.append("ATS-aukioloa ei voitu vahvistaa. " + reason)
    elif bulletin.errors:
        warnings.append("PIB:n kenttäosio jäi epäselväksi: " + ", ".join(sorted(bulletin.errors)) + ".")
    return (issues, bulletin, warnings, accepted) if report_choice else (issues, bulletin, warnings)


def merged_weather(rows, now):
    observations, forecasts = {}, defaultdict(dict)
    for row in rows:
        try:
            kind, code, stamp, begin, finish, raw = row
            if code not in AIRPORTS or not isinstance(raw, str) or not raw:
                continue
            at = utc(stamp)
            if at > now:
                continue
            if kind == "M":
                if code not in observations or (at, " COR " in raw) >= observations[code].revision:
                    observations[code] = read_observation(at, raw)
            elif kind == "T":
                # Keep the issue even if cancelled or expired: an earlier forecast must not revive.
                start = utc(begin) if begin else at
                end = utc(finish) if finish else start
                fc = parse_taf(raw, at, start, end)
                forecasts[code][(fc.revision, start)] = fc
        except (ValueError, TypeError, SourceError):
            continue
    return observations, {
        c: sorted(records.values(), key=lambda f: f.revision, reverse=True)
        for c, records in forecasts.items()
    }


def browser_report(seed, readings, when, received=None, latest_pib=None, candidate_pib=None):
    now = utc(when).replace(microsecond=0)
    obs, forecasts = merged_weather([*seed["rows"], *readings], now)
    checked_obs, checked_fc = (obs, forecasts) if received is None else merged_weather(received, now)
    target = expected_observation(now)
    confirmed_metars = {
        c for c, report in checked_obs.items()
        if report.at >= target and report.revision == obs[c].revision and "NIL" not in report.raw.split()
    }
    confirmed_tafs = {c: set(reports) for c, reports in checked_fc.items()}
    issues, bulletin, notices, accepted = live_operations(seed, now, latest_pib, candidate_pib, report_choice=True)
    fields, open_track, all_track = build_report(
        now, obs, forecasts, issues, bulletin, check_runways=bulletin is None,
        confirmed_metars=confirmed_metars, confirmed_tafs=confirmed_tafs,
    )
    notices += [
        ("GitHub-julkaisussa: " + w if w.startswith(("METAR-", "TAF-")) else w) for w in seed["warnings"]
        if not ((latest_pib or candidate_pib) and bulletin and not bulletin.errors
                and w.startswith(("Aukioloa ei voitu", "PIB:n kenttä")))
    ]
    page = html_report(now, fields, open_track, all_track, bulletin, notices, live_view=True)
    gaps = {}
    for code, f in fields.items():
        if f.assessment.taf_complete:
            continue
        current = max((t for t in f.forecasts if t.effective <= now), key=lambda t: t.revision, default=None)
        reason = "TAF +1 h vahvistamatta"
        if current and current in confirmed_tafs.get(code, ()):
            words = current.raw.rstrip("=").split()
            if "NIL" in words:
                reason = "TAF NIL"
            elif "CNL" in words:
                reason = "TAF peruttu"
            elif current.end <= now:
                reason = "TAF päättynyt"
        gaps[code] = reason
    return json_data({
        "page": page, "target": target, "pibIssued": bulletin.issued if bulletin else None,
        "pibAccepted": accepted,
        "nextBoundary": min(
            [f.assessment.reevaluate_at for f in fields.values()]
            + [p.end for f in fields.values() for p in f.hours if p.end > now]
            + [t for f in fields.values() for r in f.rules for t in (r.start, r.end) if t > now]
            + ([bulletin.issued + MAX_PIB_AGE] if bulletin and bulletin.issued + MAX_PIB_AGE > now else [])
        ),
        "waiting": [c for c in AIRPORTS if c not in confirmed_metars],
        "tafGaps": gaps,
        "weatherVersion": weather_version(obs, forecasts),
    })


# Version the two same-origin assets together so an old open tab can never mix evaluators.
PYODIDE_URL = "https://cdn.jsdelivr.net/pyodide/v314.0.8/full/"

LIVE_WORKER = """
import {loadPyodide} from "__RUNTIME__pyodide.mjs";
const ready = (async () => {
  const [py, response] = await Promise.all([
    loadPyodide({indexURL: "__RUNTIME__"}),
    fetch(new URL("__MODULE__", self.location.href))
  ]);
  if (!response.ok) throw new Error("Sääarvion laskentaa ei saatu ladattua.");
  py.FS.writeFile("/home/pyodide/lentosaa.py", await response.text());
  py.runPython("import json, lentosaa");
  return py;
})();
ready.catch(() => {}); // The next evaluation reports a startup error to the page.
self.onmessage = async ({data}) => {
  try {
    const py = await ready;
    py.globals.set("payload", data);
    const result = py.runPython("lentosaa.browser_report(*json.loads(payload))");
    self.postMessage({result: JSON.parse(result)});
  } catch (error) {
    self.postMessage({error: String(error)});
  }
};
"""


def save_home_screen_assets(directory, page_name):
    icons = []
    for size in (180, 192, 512):
        name = f"meteomaatti-{size}.png"
        source = Path(__file__).with_name(name)
        destination = directory / name
        if source.resolve() != destination.resolve():
            shutil.copyfile(source, destination)
        if size != 180:
            icons.append({"src": "./" + name, "sizes": f"{size}x{size}", "type": "image/png",
                          "purpose": "any maskable"})
    start_url = "./" if page_name == "index.html" else "./" + quote(page_name)
    manifest = {
        "id": start_url, "name": "Meteomaatti – Suomen lentosää", "short_name": "Meteomaatti",
        "lang": "fi", "start_url": start_url, "scope": "./", "display": "standalone",
        "background_color": "#f4f6f3", "theme_color": "#143439", "icons": icons,
    }
    save_text(directory / "meteomaatti.webmanifest", json.dumps(manifest, ensure_ascii=False, indent=2), public=True)


def save_live_assets(directory, page_name="index.html"):
    source = Path(__file__).read_text(encoding="utf-8")
    version = hashlib.sha256(source.encode()).hexdigest()[:16]
    module = f"lentosaa-{version}.py"
    worker = f"saatyo-{version}.js"
    save_text(directory / module, source, public=True)
    save_text(
        directory / worker,
        LIVE_WORKER.replace("__RUNTIME__", PYODIDE_URL).replace("__MODULE__", module),
        public=True,
    )
    save_home_screen_assets(directory, page_name)
    return worker


LIVE_SCRIPT = r"""
(() => {
  const seed = JSON.parse(byId("weather-base").textContent);
  const api = "https://api.met.no/weatherapi/tafmetar/1.0/tafmetar.xml?icao=";
  const finland = "https://www.ilmailusaa.fi/backend.php?" +
    encodeURIComponent(JSON.stringify({mode:"metartaf", radius:"100", points:[{_area:"1"}]}));
  const groups = [seed.airports.slice(0, 6), seed.airports.slice(6)];
  const storageKey = "lentosaa-sanomat-v1";
  const controls = byId("live-controls");
  const refreshLink = byId("refresh-weather");
  const metCache = new Map();
  const relay = seed.pibUrl || "";
  let latestPib = "", checkedPib = 0, pibFetchFailed = false;
  let nextBoundary = Infinity;
  let manualOnOpen = new URLSearchParams(location.search).get("paivita") === "1";
  let shownVersion = seed.weatherVersion;
  let worker, workerFailed = false, busy = false, manualQueued = false, lastAttempt = 0, retry = true, timer, readings = [];
  try {
    latestPib = sessionStorage.getItem("meteomaatti-pib-v1") || "";
    const stored = JSON.parse(sessionStorage.getItem(storageKey));
    if (Array.isArray(stored)) readings = stored;
  } catch { /* Storage is optional. */ }

  function show(message, checkedAt, warning = false, cycle) {
    controls.dataset.state = warning ? "warning" : "normal";
    const status = byId("live-status");
    status.textContent = message;
    if (cycle) {
      const time = document.createElement("time");
      time.dateTime = cycle.target;
      time.dataset.fmt = "clock";
      status.prepend("METAR klo ", time, " tai uudempi " + cycle.metars + "/" + cycle.count + ". ");
    }
    if (checkedAt) {
      const time = document.createElement("time");
      time.dateTime = checkedAt;
      time.dataset.fmt = "clock";
      status.prepend("Haku klo ", time, " · ");
    }
    const stamp = byId("ops-stamp");
    stamp.dateTime = seed.published;
    dates();
  }

  function utcStamp(value) {
    if (!value) return "";
    const iso = /(?:Z|[+-]\d\d:\d\d)$/i.test(value) ? value : value + "Z";
    return Number.isFinite(Date.parse(iso)) ? new Date(iso).toISOString() : "";
  }

  async function request(url, cache, read) {
    const controller = new AbortController();
    const timeout = setTimeout(() => controller.abort(), 12000);
    try {
      const response = await fetch(url, {cache, signal:controller.signal});
      if (!response.ok) throw new Error("Säälähde " + response.status);
      return await read(response);
    } finally { clearTimeout(timeout); }
  }

  async function refreshPib(manual) {
    if (!manual && !pibFetchFailed && Date.now() - checkedPib < 5*60000) return null;
    checkedPib = Date.now();
    const local = new URL("pib.txt", location.href);
    const sources = relay ? [relay, local] : [local];
    for (const url of sources) {
      try {
        const body = await request(url, "no-store", async response => {
          if (url !== relay) return response.text();
          return new TextDecoder("windows-1252").decode(await response.arrayBuffer());
        });
        if (body.length > 4*1024*1024 || !body.includes("XEFIN_IFR_LONG") || !body.includes("END OF PIB")) continue;
        return {body, viaRelay: url === relay};
      } catch { /* Try the published bulletin when the relay is unreachable. */ }
    }
    return {body: "", viaRelay: false};
  }

  // Resolve the month using the coded observation/issue time, including UTC month boundaries.
  function codedTime(token, near) {
    const date = new Date(near);
    const day = Number(token.slice(0, 2)), hour = Number(token.slice(2, 4));
    const minute = Number(token.slice(4) || 0);
    if (hour > 24 || minute > 59 || (hour === 24 && token.length !== 4)) return NaN;
    const candidates = [-1, 0, 1].map(offset => {
      const base = Date.UTC(date.getUTCFullYear(), date.getUTCMonth()+offset, day);
      if (new Date(base).getUTCDate() !== day) return NaN;
      return base + (60*hour + minute)*60000;
    }).filter(Number.isFinite);
    candidates.sort((a, b) => Math.abs(a-near) - Math.abs(b-near));
    return candidates[0] ?? NaN;
  }

  async function fetchFinland() {
    const products = await request(finland, "no-store", response => response.json());
    const now = Date.now(), rows = [];
    for (const product of Object.values(products || {})) {
      if (typeof product?.p1 !== "string") continue;
      const raw = product.p1.trim().replace(/=+$/, "").replace(/\s+/g, " ");
      const header = /^(METAR|SPECI|TAF)\s+(?:(?:COR|AMD)\s+)*(EF[A-Z]{2})\s+(\d{6})Z\b/.exec(raw);
      if (!header || !seed.airports.includes(header[2])) continue;
      const stamp = codedTime(header[3], now);
      if (!Number.isFinite(stamp) || stamp > now || now-stamp > 48*3600000) continue;
      const at = new Date(stamp).toISOString();
      if (header[1] !== "TAF") {
        rows.push(["M", header[2], at, "", "", raw]);
        continue;
      }
      const period = /\b(\d{4})\/(\d{4})\b/.exec(raw);
      if (!period) {
        if (/\b(?:NIL|CNL)\b/.test(raw)) rows.push(["T", header[2], at, "", "", raw]);
        continue;
      }
      const begin = codedTime(period[1], stamp), end = codedTime(period[2], begin);
      if (Number.isFinite(begin) && end > begin && end-begin <= 48*3600000) {
        rows.push(["T", header[2], at, new Date(begin).toISOString(), new Date(end).toISOString(), raw]);
      }
    }
    if (!rows.length) throw new Error("Ilmatieteen laitoksen sanomat puuttuvat");
    return rows;
  }

  async function fetchGroup(codes) {
    const url = api + codes.join(",");
    const cached = metCache.get(url);
    if (cached && Date.now() < cached.expiry) return cached.rows;
    const {body, expiry} = await request(url, cached ? "no-cache" : "default", async response => ({
      body: await response.text(), expiry: Date.parse(response.headers.get("Expires"))
    }));
    const xml = new DOMParser().parseFromString(body, "application/xml");
    if (xml.documentElement.localName !== "aviationProducts") throw new Error("Puuttuva sääaineisto");
    const rows = [];
    const child = (node, tag) => node.getElementsByTagNameNS("*", tag)[0]?.textContent.trim() || "";
    for (const node of xml.documentElement.children) {
      const metar = node.localName === "meteorologicalAerodromeReport";
      if (!metar && node.localName !== "terminalAerodromeForecast") continue;
      const code = child(node, "icaoAirportIdentifier");
      if (!codes.includes(code)) continue;
      const at = utcStamp(child(node, "timePosition"));
      let raw = child(node, metar ? "metarText" : "tafText").replace(/=+$/, "").trim().replace(/\s+/g, " ");
      if (!at || !raw || !raw.split(" ").includes(code) || Date.parse(at) > Date.now()) continue;
      const type = child(node, metar ? "metarType" : "naisHeader").toUpperCase();
      const words = raw.split(" ");
      if (metar) {
        if (type.includes("AUTO") && !words.includes("AUTO")) raw = raw.replace(/(\d{6}Z)\b/, "$1 AUTO");
        if (type.includes("COR") && !words.includes("COR")) raw = "COR " + raw;
        if (!/^(?:METAR|SPECI)\b/.test(raw)) raw = (type.includes("SPECI") ? "SPECI " : "METAR ") + raw;
        rows.push(["M", code, at, "", "", raw]);
      } else {
        const amendment = /\bCC[A-Z]$/.test(type) ? "COR" : /\bAA[A-Z]$/.test(type) ? "AMD" : "";
        raw = raw.replace(/^TAF\s+/, "");
        raw = "TAF " + (amendment && !words.includes(amendment) ? amendment + " " : "") + raw;
        const begin = utcStamp(child(node, "beginPosition")), end = utcStamp(child(node, "endPosition"));
        if ((begin && end) || /\b(?:CNL|NIL)\b/.test(raw)) rows.push(["T", code, at, begin, end, raw]);
      }
    }
    if (!rows.length) throw new Error("MET Norwayn sanomat puuttuvat");
    metCache.set(url, {expiry: Number.isFinite(expiry) ? expiry : 0, rows});
    return rows;
  }

  function keepRecent(rows) {
    const obs = new Map(), forecasts = new Map();
    const now = Date.now();
    for (const r of rows) {
      if (!Array.isArray(r) || r.length !== 6 || !seed.airports.includes(r[1]) || typeof r[5] !== "string") continue;
      const at = Date.parse(r[2]);
      if (!Number.isFinite(at) || at > now || now-at > 48*3600000) continue;
      if (r[0] === "M") {
        const old = obs.get(r[1]);
        if (!old || at > Date.parse(old[2]) || (at === Date.parse(old[2]) && revision(r) >= revision(old))) obs.set(r[1], r);
      } else if (r[0] === "T") {
        forecasts.set(JSON.stringify([r[1], at, Date.parse(r[3]) || at, revision(r)]), r);
      }
    }
    return [...obs.values(), ...forecasts.values()];
  }

  function revision(row) {
    const raw = row[5];
    return (row[0] === "T" && /\b(?:NIL|CNL)\b/.test(raw) ? 4 : 0) +
      (/\bCOR\b/.test(raw) ? 2 : 0) + (row[0] === "T" && /\bAMD\b/.test(raw) ? 1 : 0);
  }

  // Keep the original messages accessible even when the weather evaluator cannot load.
  function renderMessages(rows) {
    const latest = new Map();
    for (const row of keepRecent(rows)) {
      const key = row[0] + row[1], old = latest.get(key);
      if (!old || Date.parse(row[2]) > Date.parse(old[2]) ||
          (Date.parse(row[2]) === Date.parse(old[2]) && revision(row) >= revision(old))) latest.set(key, row);
    }
    const body = byId("live-raw");
    body.replaceChildren();
    for (const code of seed.airports) {
      const label = document.createElement("p");
      label.textContent = code;
      const pre = document.createElement("pre");
      pre.textContent = ["M", "T"].map(kind => latest.get(kind+code)?.[5] ||
        (kind === "M" ? "METAR puuttuu" : "TAF puuttuu")).join("\n");
      body.append(label, pre);
    }
    byId("live-messages").hidden = false;
  }

  function startWorker() {
    if (worker) return;
    try {
      const instance = new Worker(new URL(seed.worker, location.href), {type: "module"});
      worker = instance;
      instance.onerror = () => {
        instance.terminate();
        if (worker === instance) { worker = undefined; workerFailed = true; }
      };
    } catch { workerFailed = true; }
  }

  function evaluate(rows, received, candidatePib = "") {
    return new Promise((resolve, reject) => {
      if (!worker || workerFailed) { reject(new Error("Laskentaa ei voitu ladata")); return; }
      const fail = () => {
        worker?.terminate(); worker = undefined; workerFailed = true; clearTimeout(limit);
        reject(new Error("Laskentaa ei voitu ladata"));
      };
      const limit = setTimeout(fail, 90000);
      worker.onerror = fail;
      worker.onmessage = ({data}) => {
        if (data.error) { fail(); return; }
        clearTimeout(limit); resolve(data.result);
      };
      worker.postMessage(JSON.stringify([seed, rows, new Date().toISOString(), received, latestPib, candidatePib]));
    });
  }

  function render(html) {
    const active = attr => document.querySelector("[" + attr + "][aria-pressed=true]")?.getAttribute(attr);
    const filter = active("data-filter"), track = active("data-track");
    const openField = document.querySelector(".field-detail[open]");
    const open = openField?.closest(".card")?.dataset.airport;
    const windOpen = openField?.querySelector(".taf-wind")?.open;
    const footerOpen = document.querySelector("footer details")?.open;
    const oldFocus = document.activeElement;
    const main = document.querySelector("main");
    const next = new DOMParser().parseFromString(html, "text/html").querySelector("main");
    next.querySelector("#live-controls").replaceWith(controls);
    main.replaceChildren(...next.childNodes);
    bindDashboard();
    document.querySelector('[data-zone="' + zone + '"]')?.click();
    document.querySelector('[data-filter="' + filter + '"]')?.click();
    document.querySelector('[data-track="' + track + '"]')?.click();
    const details = document.querySelector('[data-airport="' + open + '"] .field-detail');
    if (details) {
      details.open = true;
      if (windOpen) details.querySelector(".taf-wind").open = true;
    }
    if (footerOpen) document.querySelector("footer details").open = true;
    if (oldFocus === refreshLink) refreshLink.focus({preventScroll:true});
    for (const attr of ["data-zone", "data-filter", "data-track"]) {
      if (oldFocus?.hasAttribute(attr)) document.querySelector("[" + attr + "][aria-pressed=true]")?.focus({preventScroll:true});
    }
    checkAge();
  }

  function schedule() {
    clearTimeout(timer);
    const now = Date.now(), target = expectedCycle(now);
    const nextCycle = target + 31*60000;
    const retryDelay = now-target <= 10*60000 ? 2*60000 : 5*60000;
    if (document.hidden) {
      timer = setTimeout(update, Math.max(1000, nextCycle-now));
      return;
    }
    const delay = retry ? Math.min(nextCycle-now, retryDelay) : nextCycle-now;
    timer = setTimeout(update, Math.max(100, Math.min(delay, nextBoundary-now)));
  }

  async function update(manual = false) {
    if (busy) {
      if (manual) manualQueued = true;
      return;
    }
    if (document.hidden) { if (manual) manualOnOpen = true; schedule(); return; }
    manual = manual || manualOnOpen;
    manualOnOpen = false;
    busy = true;
    controls.setAttribute("aria-busy", "true");
    lastAttempt = Date.now();
    checkAge();
    workerFailed = false;
    startWorker();
    const previous = readings;
    const batches = [[], [], []]; // For equal revisions prefer the Finnish issuing service.
    let checkedAt, previewTimer, preview;
    try {
      show("Haetaan METAR ja TAF suoraan säälähteistä…");
      const opsRequest = refreshPib(manual);
      const requests = [...groups.map(codes => fetchGroup(codes)), fetchFinland()];
      const results = await Promise.allSettled(requests.map(async (promise, i) => {
        batches[i] = await promise;
        renderMessages([...seed.rows, ...previous, ...batches.flat()]);
        show("Sanomia saatu. Voit avata kenttäkohtaiset sanomat jo nyt.");
        if (!preview && (i === 2 || (batches[0].length && batches[1].length))) {
          // Show the first complete source while the other one is still responding.
          clearTimeout(previewTimer);
          previewTimer = setTimeout(() => {
            const received = keepRecent(batches.flat());
            const note = batches[2].length ? "Ilmatieteen laitoksen sanomat näytössä. Tarkistetaan vielä MET Norway."
              : "MET Norwayn sanomat näytössä. Tarkistetaan vielä Ilmatieteen laitos.";
            preview = evaluate(keepRecent([...previous, ...received]), received).then(result => {
              render(result.page);
              document.body.classList.remove("wx-unavailable");
              show(note);
            }).catch(() => {});
          }, 250);
        }
      }));
      clearTimeout(previewTimer);
      checkedAt = new Date().toISOString();
      const received = keepRecent(batches.flat());
      readings = keepRecent([...previous, ...received]);
      try { sessionStorage.setItem(storageKey, JSON.stringify(readings)); } catch {}
      renderMessages([...seed.rows, ...readings]);
      await preview;
      const incoming = await opsRequest;
      if (received.length) show("Sanomat haettu. Lasketaan kenttien sääarviot…");
      const result = await evaluate(readings, received, incoming?.body);
      if (incoming) {
        pibFetchFailed = !result.pibAccepted || (relay && !incoming.viaRelay);
        if (result.pibAccepted) {
          latestPib = incoming.body;
          try { sessionStorage.setItem("meteomaatti-pib-v1", latestPib); } catch {}
        }
        let source = "Uutta PIB:tä ei voitu vahvistaa. Näytetään viimeksi saatu tiedote.";
        if (!result.pibIssued) source = "PIB puuttuu. ATS- ja NOTAM-tiedot vahvistamatta.";
        else if (result.pibAccepted) {
          source = incoming.viaRelay ? "PIB haettu Fintrafficilta."
            : relay ? "Suora PIB-haku epäonnistui. Käytössä GitHub-julkaisun tiedote."
                    : "PIB GitHub-julkaisusta.";
        }
        byId("pib-fetch-status").textContent = source;
      }
      nextBoundary = Date.parse(result.nextBoundary) || Infinity;
      render(result.page);
      const pibTime = byId("pib-time");
      pibTime.textContent = "PIB · ";
      if (result.pibIssued) {
        const time = document.createElement("time");
        time.dateTime = result.pibIssued;
        time.dataset.fmt = "short";
        pibTime.append(time);
      } else pibTime.append("puuttuu");
      document.body.classList.remove("wx-unavailable");
      const count = seed.airports.length;
      const gaps = Object.entries(result.tafGaps);
      const metars = count-result.waiting.length, tafs = count-gaps.length;
      const failed = results.some(x => x.status === "rejected");
      const pibExpired = !result.pibIssued || Date.now()-Date.parse(result.pibIssued) >= 90*60000;
      retry = failed || pibFetchFailed || pibExpired || result.waiting.length > 0 ||
        gaps.some(([,reason]) => reason !== "TAF NIL" && reason !== "TAF peruttu");
      const status = [];
      if (received.length) {
        status.push("TAF kattaa seuraavan tunnin " + tafs + "/" + count + ".");
        if (!failed && !result.waiting.length && manual && shownVersion) {
          status.push(result.weatherVersion === shownVersion ? "Sanomat ennallaan." : "Uudet sanomat päivitetty.");
        }
        if (result.waiting.length) status.push("METAR vahvistamatta: " + result.waiting.join(", ") + ". Haku uusitaan automaattisesti.");
        for (const reason of new Set(Object.values(result.tafGaps))) {
          status.push(reason + ": " + gaps.filter(entry => entry[1] === reason).map(entry => entry[0]).join(", ") + ".");
        }
        if (results[2].status === "rejected") status.push("Ilmatieteen laitoksen haku epäonnistui.");
        if (results.slice(0, 2).some(x => x.status === "rejected")) status.push("MET Norwayn haku jäi vajaaksi.");
      } else {
        status.push("Suora säähaku epäonnistui. Ajantasaisia säätietoja ei voitu vahvistaa. Viimeksi saatavilla olleet sanomat voit avata alta.");
      }
      shownVersion = result.weatherVersion;
      show(status.join(" "), checkedAt, failed || metars < count || tafs < count,
           received.length ? {target:result.target, metars, count} : null);
    } catch {
      nextBoundary = Infinity;
      retry = true;
      renderMessages([...seed.rows, ...readings]);
      byId("live-messages").open = true;
      document.body.classList.add("wx-unavailable");
      checkAge();
      const message = batches.some(rows => rows.length) ?
        "Sanomat haettu. Kenttien sääarvioiden laskenta epäonnistui. Viimeisimmät saatavilla olevat sanomat näkyvät alla." :
        "Suora säähaku epäonnistui. Alla ovat viimeksi saatavilla olleet sanomat.";
      show(message, checkedAt || new Date().toISOString(), true);
    } finally {
      busy = false;
      controls.removeAttribute("aria-busy");
      if (manualQueued) {
        manualQueued = false;
        void update(true);
      } else schedule();
    }
  }

  function resume() {
    if (document.hidden) return;
    checkAge();
    const now = Date.now();
    if (now >= nextBoundary || now-lastAttempt >= 60000 || expectedCycle(lastAttempt) !== expectedCycle(now)) void update();
  }
  document.addEventListener("visibilitychange", resume);
  window.addEventListener("pageshow", resume);
  window.addEventListener("online", () => { if (!document.hidden) void update(); });
  refreshLink.addEventListener("click", event => {
    if (event.button !== 0 || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
    event.preventDefault();
    void update(true);
  });
  refreshLink.hidden = false;
  renderMessages([...seed.rows, ...readings]);
  update();
})();
"""


def print_report(now, fields, periods):
    print(f"\nSuomen lentosää · {now:%d.%m.%Y %H.%M} UTC")
    for f in sorted(fields.values(), key=field_order):
        color = CLASS_NAMES[css_color(f.assessment.color)]
        a = f.approach
        suffix = "-sää" if a["weather_only"] else ""
        ils_runways = a["ils_rwy"] if f.info else "· ILS-laite vahvistamatta"
        print(
            f"{station_code(f.code)} {color:<12} METAR {f.metar.at.strftime('%H.%M UTC') if f.metar else '—'}"
            f" · heikoin sää nyt + 1 h: {weather_text(f.assessment.headline)}"
            f" | ATS {f.hours[0].value} | RWY {a['wind_label']} | ILS{suffix} {a['ils']} {ils_runways}"
            f" {a['tail']} | RNP{suffix} {a['rnp']} {a['rnp_rwy']}"
        )
        if a["weather_only"] and a["checks"]:
            print("  Tarkista rajoitukset · " + ", ".join(a["checks"]))
        if a["weather_only"] and a["closed_runways"]:
            print("  Julkaistu sulku · RWY " + a["closed_runways"])
        for reason in f.assessment.alerts:
            print("  ! Alle TAFin · " + reason)
        for step in f.assessment.trend[1:]:
            print(f"  TAF 8 h · {step.at:%d.%m. %H.%M} UTC · {CLASS_NAMES[css_color(step.color)]}")
    print("\nParas ennustettu sää · ATS auki · UTC")
    for p in periods:
        print(
            f"{p.start:%d.%m. %H.%M}–{p.end:%d.%m. %H.%M}  "
            + (" / ".join(station_code(c) for c in p.value[0]) or "Tieto puuttuu")
        )


def main():
    parser = argparse.ArgumentParser(
        description="12 Suomen lentokentän sää, tuuli-RWY, ILS, RNP ja ATS-ajat."
    )
    parser.add_argument(
        "--seuraa",
        type=int,
        nargs="?",
        const=30,
        metavar="MIN",
        help="hae heti ja sitten kello xx.21 ja xx.51 (muu MIN asettaa oman päivitysvälin)",
    )
    parser.add_argument(
        "--verkkoon", action="store_true", help="tuota verkkosivu ja paivitys.txt julkaistavaksi"
    )
    parser.add_argument("--tulos", type=Path, default=Path("lentosaa.html"), help="HTML-raportin tiedosto")
    args = parser.parse_args()
    if args.seuraa is not None and args.seuraa < 1:
        parser.error("--seuraa tarvitsee positiivisen minuuttimäärän")
    if args.tulos.suffix.lower() not in (".html", ".htm"):
        parser.error("raportin tiedostopäätteen pitää olla .html tai .htm")
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="replace")
    cache = {}
    try:
        while True:
            started = utc_now()
            try:
                with ThreadPoolExecutor(max_workers=5) as pool:
                    obs_job = pool.submit(cycle_observations, started, args.verkkoon or args.seuraa == 30)
                    taf_job = pool.submit(get_forecasts, started)
                    aip = pool.submit(editions, started, cache)
                    notices = pool.submit(bulletin_data, started, args.tulos.with_name("pib.txt") if args.verkkoon else None)
                    sup_job = pool.submit(supplement_data, started)
                    try:
                        issues, warnings = aip.result()
                    except (SourceError, OSError, ValueError) as err:
                        issues, warnings = [], ["AIP-tietoa ei voitu vahvistaa. " + str(err)]
                    weather = []
                    for label, job in (("METAR", obs_job), ("TAF", taf_job)):
                        try:
                            weather.append(job.result())
                        except (SourceError, OSError, ValueError, ET.ParseError) as err:
                            warnings.append(f"{label}-aineiston haku epäonnistui. {err}")
                            weather.append({})
                    obs, fc = weather
                    try:
                        pib = notices.result()
                        if pib.errors:
                            warnings.append(
                                "PIB:n kenttätiedot tarkistettava: " + ", ".join(sorted(pib.errors))
                            )
                    except (SourceError, OSError, ValueError) as err:
                        pib = None
                        warnings.append("Aukioloa ei voitu vahvistaa. " + str(err))
                    try:
                        supplements = sup_job.result()
                        if pib:
                            pib.supplements = supplements
                    except (SourceError, OSError, ValueError) as err:
                        warnings.append("AIP SUP -luettelo on tarkistettava. " + str(err))
                now = utc_now().replace(microsecond=0)
                fields, open_track, all_track = build_report(now, obs, fc, issues, pib)
                live_seed = None
                if args.verkkoon:
                    live_seed = weather_seed(now, obs, fc, issues, pib, warnings,
                                             operations_until=started + OPS_LOOKAHEAD)
                    live_seed["worker"] = save_live_assets(args.tulos.parent, args.tulos.name)
                save_text(
                    args.tulos,
                    html_report(
                        now,
                        fields,
                        open_track,
                        all_track,
                        pib,
                        warnings,
                        args.seuraa,
                        hosted=args.verkkoon,
                        next_run=next_fetch(started),
                        live_seed=live_seed,
                    ),
                    public=args.verkkoon,
                )
                if args.verkkoon:
                    save_text(args.tulos.with_name("paivitys.txt"), now.isoformat() + "\n", public=True)
                for w in warnings:
                    print(w, file=sys.stderr)
                print_report(now, fields, open_track)
                print(f"\nRaportti  {args.tulos.resolve()}", flush=True)
            except (SourceError, OSError, ValueError, ET.ParseError) as err:
                print(f"Päivitys epäonnistui: {err}", file=sys.stderr, flush=True)
                if args.seuraa is None:
                    return 1
            if args.seuraa is None:
                return 0
            if args.seuraa == 30:
                wait_until(next_fetch(started))
            else:
                time.sleep(args.seuraa * 60)
    except KeyboardInterrupt:
        return 0


if __name__ == "__main__":
    raise SystemExit(main())
