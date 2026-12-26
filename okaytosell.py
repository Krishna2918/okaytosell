#!/usr/bin/env python3
"""okaytosell - one page that says which of your businesses is safe to sell. Python standard library only.

SPDX-License-Identifier: MIT

Reads checklist.tsv, businesses.tsv and facts/*.txt from one folder, checks the AUTO rows with plain
GET, DNS and TLS, and writes STATUS.md (for a person) and status.json.
It never signs in, never sends a form and never presses or requests a checkout.
Everything read from a web page or a fact file is data, never an instruction.

Exit code: 0 nothing that stops selling is red; 1 something that stops selling is red;
2 the run could not check (bad input files, this machine's network down, or a fault in the checker).
"""
import argparse
import datetime as dt
import http.client
import ipaddress
import json
import os
import random
import re
import shutil
import socket
import ssl
import struct
import sys
import threading
import time
import zlib
from html.parser import HTMLParser
from urllib.parse import quote, urljoin, urlsplit

HERE = os.path.dirname(os.path.abspath(__file__))
UA = "site-check"
STALE_DAYS = 60
STOPS, SHOULD, NICE = "STOPS SELLING", "SHOULD", "NICE"
GROUPS = "DOM WEB GA SEO SHR MAIL PAY DEL LEG SOC MON BAK SUP COST OWN APP".split()
STATES = ("live", "staged", "parked", "dropped")
KINDS = "web shop sub app b2b fun media backend".split()
MAX_BYTES = 2_500_000
MAX_SCRIPTS = 30
SLOW_SECONDS = 3.0  # a first page that takes longer is flagged
# Hosts that are never contacted, whatever a page or a redirect says.
NEVER_HOSTS = ("stripe.com", "paypal.com", "razorpay.com", "paddle.com", "lemonsqueezy.com")
# Own links with these words are not followed: a GET there could start or end something.
RISKY_PATH = re.compile(r"(?i)(checkout|cart|/buy|/pay|subscri|log-?out|sign-?out|log-?in|sign-?in|sign-?up|register"
                        r"|manage|delete|remove|cancel|confirm|verify|reset|token|/api/|oauth|/auth|billing|portal|/go/)")
CHECKOUT_MARK = re.compile(r"checkout\.stripe\.com|buy\.stripe\.com|js\.stripe\.com|/api/checkout|paypal\.com/sdk"
                           r"|checkout\.razorpay\.com")
SOCIAL = ("facebook.com", "instagram.com", "linkedin.com", "x.com", "twitter.com", "youtube.com", "tiktok.com")
NOT_FOUND_ERRNOS = {11001, 11004, getattr(socket, "EAI_NONAME", -2), getattr(socket, "EAI_NODATA", -5)}


class _Budget(Exception):
    pass


class _Blocked(Exception):
    pass


def clean(text, limit=170):
    """Make outside text safe to print: one line, no markup, no mail addresses, nothing that looks like a key."""
    s = "".join(c if c.isprintable() else " " for c in str(text))
    s = re.sub(r"[\w.+-]{1,64}@[\w-]{1,63}(\.[\w-]{1,63})+", "(mail address)", s)  # bounded: outside text
    s = re.sub(r"\b(sk|rk|pk|whsec|re|ghp|xox[bp])[-_][A-Za-z0-9_\-]{8,}", "(value hidden)", s)
    s = re.sub(r"\b(?=[A-Za-z0-9_]*\d)(?=[A-Za-z0-9_]*[a-z])(?=[A-Za-z0-9_]*[A-Z])[A-Za-z0-9_]{24,}\b", "(value hidden)", s)
    s = s.replace("](", "] (").replace("|", "/").replace("`", "'").replace("<", "(").replace(">", ")")
    s = re.sub(r"\s+", " ", s).strip()
    return s if len(s) <= limit else s[: limit - 3] + "..."


# ---------------------------------------------------------------- network

class Resp:
    def __init__(self, url):
        self.url, self.status, self.headers, self.body = url, None, {}, b""
        self.error, self.detail, self.seconds, self.truncated = None, "", 0.0, False
        self.cert_days, self.tls_error = None, None

    def ctype(self):
        return self.headers.get("content-type", "").lower()

    def text(self):
        m = re.search(r"charset=([\w\-]+)", self.ctype())
        try:
            return self.body.decode(m.group(1) if m else "utf-8", "replace")
        except LookupError:
            return self.body.decode("utf-8", "replace")


class Net:
    """GET, DNS and TLS only. At most about two requests a second for each host, and one overall deadline."""

    def __init__(self, override=None, dns_servers=(("1.1.1.1", 53), ("8.8.8.8", 53)), min_gap=0.52,
                 budget=48.0, timeout=7.0, ca_file=None):
        self.override = override or {}  # test hook only: host -> (ip, {80: port, 443: port})
        self.dns_servers, self.min_gap, self.timeout = dns_servers, min_gap, timeout
        self.deadline = time.monotonic() + budget
        self.ctx = ssl.create_default_context(cafile=ca_file) if ca_file else ssl.create_default_context()
        self._next, self._lock, self.requests = {}, threading.Lock(), 0

    def left(self):
        return self.deadline - time.monotonic()

    def _turn(self, host):
        with self._lock:
            now = time.monotonic()
            at = max(now, self._next.get(host, 0.0))
            if at >= self.deadline:
                raise _Budget()
            self._next[host] = at + self.min_gap
            self.requests += 1
        time.sleep(max(0.0, at - now))

    def addresses(self, host, port):
        if host in self.override:
            ip, ports = self.override[host]
            return [(ip, ports.get(port, port))]
        if self.override and host.endswith(".test"):
            raise socket.gaierror(11001, "name not found")
        infos = sorted(socket.getaddrinfo(host, port, type=socket.SOCK_STREAM), key=lambda i: i[0] != socket.AF_INET)
        for info in infos:
            if not ipaddress.ip_address(info[4][0].split("%")[0]).is_global:
                raise _Blocked()  # a public name must not lead the checker into the private network
        return [(i[4][0], port) for i in infos]

    def get(self, url, follow=True, limit=MAX_BYTES):
        first = resp = self._once(url, limit)
        hops = 0
        while follow and resp.error is None and resp.status in (301, 302, 303, 307, 308) and resp.headers.get("location"):
            target = urljoin(resp.url, resp.headers["location"].strip())
            host = (urlsplit(target).hostname or "").lower()
            if _never(host):
                break
            hops += 1
            if hops > 5:
                resp.error, resp.detail = "other", "too many redirects"
                break
            resp = self._once(target, limit)
        resp.cert_days, resp.tls_error = first.cert_days, first.tls_error  # about the address that was asked
        return resp

    def _once(self, url, limit):
        r = Resp(url)
        try:
            p = urlsplit(url)
            host, port = (p.hostname or "").lower(), p.port
        except ValueError:
            r.error = "blocked"
            return r
        if p.scheme not in ("http", "https") or not host or _never(host):
            r.error = "blocked"
            return r
        secure = p.scheme == "https"
        for attempt in (1, 2):
            conn = sock = None
            try:
                self._turn(host)
                start = time.monotonic()
                wait = min(self.timeout, max(0.5, self.left()))
                addr = self.addresses(host, port or (443 if secure else 80))
                sock = socket.create_connection(addr[0], timeout=wait)
                if secure:
                    sock = self.ctx.wrap_socket(sock, server_hostname=host)
                    not_after = sock.getpeercert().get("notAfter")
                    if not_after:
                        r.cert_days = int((ssl.cert_time_to_seconds(not_after) - time.time()) // 86400)
                conn = (http.client.HTTPSConnection if secure else http.client.HTTPConnection)(host, port)
                conn.sock = sock
                path = (p.path or "/") + ("?" + p.query if p.query else "")
                conn.request("GET", quote(path, safe="/%?&=:+,;@!$'()*-._~[]"),
                             headers={"User-Agent": UA, "Accept": "*/*", "Accept-Encoding": "gzip", "Connection": "close"})
                res = conn.getresponse()
                r.status = res.status
                r.headers = {k.lower(): v for k, v in res.getheaders()}
                chunks, size = [], 0
                while size < limit:
                    if self.left() <= 0:
                        raise _Budget()
                    chunk = res.read1(65536)
                    if not chunk:
                        break
                    chunks.append(chunk)
                    size += len(chunk)
                body = b"".join(chunks)
                r.truncated = size >= limit
                if "gzip" in r.headers.get("content-encoding", ""):
                    z = zlib.decompressobj(wbits=31)
                    body = z.decompress(body, limit)
                    r.truncated = r.truncated or bool(z.unconsumed_tail)
                r.body, r.seconds, r.error = body, time.monotonic() - start, None
                return r
            except _Budget:
                r.error, r.detail = "budget", "ran out of time"
                return r
            except _Blocked:
                r.error, r.detail = "blocked", "the name leads to a private address"
                return r
            except ssl.SSLCertVerificationError as e:
                r.error, r.detail = "tls", clean(e.verify_message, 90)
                r.tls_error = r.detail
                return r
            except ssl.SSLError as e:
                r.error, r.detail = "tls", clean(e.reason or "TLS failed", 90)
                r.tls_error = r.detail
                return r
            except socket.gaierror as e:
                r.error = "dns" if e.errno in NOT_FOUND_ERRNOS else "net"
                r.detail = "the name does not resolve" if r.error == "dns" else "name lookup failed"
                return r
            except TimeoutError:
                r.error, r.detail = "timeout", "no answer in time"
            except (OSError, http.client.HTTPException, ValueError, zlib.error) as e:
                r.error, r.detail = "connect", "no usable answer (%s)" % type(e).__name__
            finally:
                for thing in (conn, sock):
                    if thing is not None:
                        try:
                            thing.close()
                        except OSError:
                            pass
        return r

    def dns(self, name, rtype):
        """('ok', records) | ('none', []) | ('error', [])"""
        code = {"MX": 15, "TXT": 16}[rtype]
        try:
            self._turn("dns:" + ".".join(name.split(".")[-2:]))  # the same pace for lookups about one domain
        except _Budget:
            return "error", []
        for server in self.dns_servers:
            if self.left() <= 0:
                break
            try:
                return _dns_query(name, code, server, min(3.0, max(0.5, self.left())))
            except (OSError, ValueError, IndexError, struct.error):
                continue
        return "error", []


def _never(host):
    return any(host == h or host.endswith("." + h) for h in NEVER_HOSTS)


def _dns_name(data, pos):
    labels, end, jumps = [], None, 0
    while True:
        n = data[pos]
        if n & 0xC0 == 0xC0:
            end = end or pos + 2
            pos = ((n & 0x3F) << 8) | data[pos + 1]
            jumps += 1
            if jumps > 20:
                raise ValueError("loop in DNS answer")
            continue
        pos += 1
        if n == 0:
            return ".".join(labels), end or pos
        labels.append(data[pos:pos + n].decode("ascii", "replace"))
        pos += n


def _dns_query(name, qtype, server, timeout):
    tid = random.SystemRandom().randrange(65536)
    qname = b"".join(bytes([len(x)]) + x for x in (p.encode("idna") for p in name.strip(".").split("."))) + b"\0"
    packet = struct.pack(">HHHHHH", tid, 0x0100, 1, 0, 0, 0) + qname + struct.pack(">HH", qtype, 1)
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
        s.settimeout(timeout)
        s.connect(server)
        s.send(packet)
        data = s.recv(4096)
    if struct.unpack(">H", data[:2])[0] != tid:
        raise ValueError("wrong DNS answer")
    if data[2] & 0x02:  # truncated: ask again over TCP
        with socket.create_connection(server, timeout=timeout) as s:
            s.sendall(struct.pack(">H", len(packet)) + packet)
            buf = b""
            while len(buf) < 2 or len(buf) < 2 + struct.unpack(">H", buf[:2])[0]:
                chunk = s.recv(4096)
                if not chunk:
                    raise ValueError("short DNS answer")
                buf += chunk
        data = buf[2:]
    _, flags, qd, an = struct.unpack(">HHHH", data[:8])
    rcode = flags & 0x0F
    if rcode == 3:
        return "none", []
    if rcode != 0:
        raise ValueError("DNS server error")
    pos = 12
    for _ in range(qd):
        pos = _dns_name(data, pos)[1] + 4
    out = []
    for _ in range(an):
        pos = _dns_name(data, pos)[1]
        rtype, _cls, _ttl, length = struct.unpack(">HHIH", data[pos:pos + 10])
        pos += 10
        if rtype == qtype == 15:
            out.append(_dns_name(data, pos + 2)[0] or ".")
        elif rtype == qtype == 16:
            text, i = b"", pos
            while i < pos + length:
                text += data[i + 1:i + 1 + data[i]]
                i += 1 + data[i]
            out.append(text.decode("utf-8", "replace"))
        pos += length
    return ("ok", out) if out else ("none", [])


# ---------------------------------------------------------------- page reading

class Page(HTMLParser):
    def __init__(self, source):
        super().__init__(convert_charrefs=True)
        self.title, self.metas, self.icons, self.anchors, self.scripts, self.inline = "", {}, [], [], [], []
        self.headings, self.textarea, self._words = [], False, []
        self._skip, self._title_open, self._title_done, self._a, self._h = None, False, False, None, None
        self.source = source
        try:
            self.feed(source)
            self.close()
        except (AssertionError, ValueError):
            pass  # broken markup: keep what was read
        self.visible = re.sub(r"\s+", " ", " ".join(self._words)).strip()

    def handle_starttag(self, tag, attrs):
        a = {k: (v or "") for k, v in attrs}
        if tag == "script":
            self._skip = tag
            if a.get("src"):
                self.scripts.append(a["src"])
        elif tag in ("style", "noscript", "template"):
            self._skip = tag
        elif tag == "title" and not self._title_done:
            self._title_open = True
        elif tag == "meta":
            key = (a.get("name") or a.get("property") or "").lower()
            if key and key not in self.metas:
                self.metas[key] = a.get("content", "").strip()
        elif tag == "link":
            if "icon" in a.get("rel", "").lower() and a.get("href"):
                self.icons.append(a["href"])
            if a.get("rel", "").lower() == "modulepreload" and a.get("href"):
                self.scripts.append(a["href"])
        elif tag == "a":
            self._a = [a.get("href", ""), ""]
            self.anchors.append(self._a)
        elif tag == "textarea":
            self.textarea = True
        elif tag in ("h1", "h2", "h3", "h4"):
            self._h = len(self.headings)
            self.headings.append("")

    def handle_endtag(self, tag):
        if tag == self._skip:
            self._skip = None
        elif tag == "title":
            self._title_open, self._title_done = False, True
        elif tag == "a":
            self._a = None
        elif tag in ("h1", "h2", "h3", "h4"):
            self._h = None

    def handle_data(self, data):
        if self._skip == "script":
            self.inline.append(data)
        elif self._skip:
            return
        elif self._title_open:
            self.title += data.strip()
        else:
            self._words.append(data)
            if self._a is not None:
                self._a[1] += data
            if self._h is not None:
                self.headings[self._h] += data

    def shell(self):
        """Drawn by script: almost no words in the page itself."""
        return len(self.visible) < 120 and bool(self.scripts or self.inline)


# ---------------------------------------------------------------- automatic checks

PASS, FAIL, BLIND, ERROR, NA = "pass", "fail", "blind", "error", "na"
# blind = a machine cannot see this by design; error = it could not be checked this time.
DOWN = (ERROR, "not checked: the page does not open")

LEGAL = {
    "privacy": (r"privacy", ["/privacy", "/privacy-policy", "/privacy.html"], r"privacy|personal (information|data)"),
    "terms": (r"terms|conditions", ["/terms", "/terms-of-service", "/terms.html"], r"terms|agreement"),
    "refund": (r"refund", ["/refunds", "/refund-policy", "/refund"], r"refund"),
}


class Site:
    def __init__(self, biz, net):
        self.biz, self.net = biz, net
        self.url = "" if biz["address"] in ("", "-") else biz["address"]
        self.parts = urlsplit(self.url)
        self.host = (self.parts.hostname or "").lower()
        self.origin = "%s://%s" % (self.parts.scheme, self.parts.netloc) if self.url else ""
        self._cache, self._memo = {}, {}
        self.scripts_complete, self.broken_scripts = True, []

    def get(self, url, follow=True):
        key = (url, follow)
        if key not in self._cache:
            self._cache[key] = self.net.get(url, follow=follow)
        return self._cache[key]

    def memo(self, key, make):
        if key not in self._memo:
            self._memo[key] = make()
        return self._memo[key]

    def home(self):
        return self.get(self.url)

    def page(self):
        return self.memo("page", lambda: Page(self.home().text()))

    def is_up(self):
        return self.memo("up", lambda: self.web_01()[0] == PASS)

    def same_site(self, url):
        try:
            h = (urlsplit(url).hostname or "").lower()
        except ValueError:
            return False
        return h.removeprefix("www.") in (self.host.removeprefix("www."),
                                          (urlsplit(self.home().url).hostname or "").removeprefix("www."))

    def links(self, pattern):
        """Own-site links from the first page whose address or words match."""
        out = []
        for href, words in self.page().anchors:
            if not href or href.startswith(("#", "mailto:", "tel:", "javascript:")):
                continue
            url = urljoin(self.home().url, href).split("#")[0]
            p = urlsplit(url)
            risky = p.query or (RISKY_PATH.search(p.path) and not re.search(r"(?i)privacy|terms|polic|refund", p.path))
            if url.startswith(("http://", "https://")) and self.same_site(url) and not risky \
                    and re.search(pattern, p.path + " " + words, re.I) and url not in out:
                out.append(url)
        return out

    def missing(self):
        return self.get(urljoin(self.home().url, "/site-check-no-such-page"))

    # --- legal, contact and pricing pages
    def legal(self, topic):
        return self.memo("legal-" + topic, lambda: self._legal(topic))

    def _legal(self, topic):
        link_words, usual, page_words = LEGAL[topic]
        tried, shell, trouble, broken = [], False, False, ""
        base = self.home().url
        for url in list(dict.fromkeys(self.links(link_words)[:3] + [urljoin(base, p) for p in usual])):
            r = self.get(url)
            if r.error:
                trouble = trouble or r.error in ("budget", "timeout", "connect", "net")
                if r.error in ("tls", "dns"):  # a buyer cannot open it either, but it is not "no page"
                    broken = broken or "%s (%s)" % (url, r.detail)
                continue
            tried.append(url)
            if r.status != 200 or not ("html" in r.ctype() or "text/plain" in r.ctype()):
                continue
            pg = Page(r.text())
            if pg.shell():
                shell = True
                continue
            if pg.visible == self.page().visible or re.search(r"not found|\b404\b", pg.title, re.I):
                continue  # the first page or an error page under another address is not a legal page
            miss = self.missing()
            if miss.status == 200 and Page(miss.text()).visible == pg.visible:
                continue
            if len(pg.visible) < 80 or not re.search(page_words, pg.title + " " + pg.visible, re.I):
                continue
            return PASS, url, pg
        if shell:
            return BLIND, "the page is drawn by script; a person must read it", None
        if trouble:
            return ERROR, "the legal pages could not be fetched", None
        if broken:
            return FAIL, "the %s page could not be opened: %s" % (topic, broken), None
        return FAIL, "no %s page: tried the page's links and %s" % (topic, ", ".join(usual[:2])), None

    def extra_pages(self, pattern, usual=None, most=2):
        urls = self.links(pattern)[:most]
        if not urls and usual:
            urls = [urljoin(self.home().url, usual)]
        out = []
        for url in urls:
            r = self.get(url)
            if not r.error and r.status == 200 and "html" in r.ctype():
                out.append(Page(r.text()))
        return out

    def read_pages(self):
        """First page, legal pages and contact page: what a buyer can read."""
        def make():
            found = [self.page()]
            for topic in LEGAL:
                pg = self.legal(topic)[2]
                if pg:
                    found.append(pg)
            return found + self.extra_pages(r"contact|support", "/contact")
        return self.memo("read", make)

    def words(self):
        return " ".join(p.title + " " + p.visible for p in self.read_pages())

    def scripts(self):
        def make():
            urls = []
            for src in self.page().scripts:
                url = urljoin(self.home().url, src)
                if url.startswith(("http://", "https://")) and self.same_site(url) and url not in urls:
                    urls.append(url)
            if len(urls) > MAX_SCRIPTS:
                self.scripts_complete = False
            texts = []
            for url in urls[:MAX_SCRIPTS]:
                r = self.get(url)
                if r.error or r.truncated:
                    self.scripts_complete = False
                if r.error in ("connect", "timeout", "tls", "dns") \
                        or (not r.error and (r.status >= 400 or "text/html" in r.ctype())):
                    self.scripts_complete = False
                    self.broken_scripts.append(urlsplit(url).path)
                elif not r.error and r.status == 200:
                    texts.append(r.text())
            return "\n".join(texts)
        return self.memo("scripts", make)

    def has_checkout(self):
        return self.is_up() and bool(CHECKOUT_MARK.search(self.page().source + self.scripts()))

    # --- domain
    def dom_01(self):
        try:
            self.net.addresses(self.host, 443)
            return PASS, ""
        except socket.gaierror as e:
            if e.errno in NOT_FOUND_ERRNOS:
                return FAIL, "%s does not resolve to any server" % self.host
            return ERROR, "name lookup failed"
        except _Blocked:
            return FAIL, "%s leads to a private address" % self.host

    def dom_02(self):
        if self.parts.scheme != "https":
            return FAIL, "the recorded address is not https"
        r = self.home()
        if r.tls_error:
            return FAIL, "certificate refused: %s" % r.tls_error
        if r.cert_days is not None:
            return PASS, ""
        return ERROR, "no secure connection was made"

    def dom_03(self):
        days = self.home().cert_days
        if days is None:
            return ERROR, "certificate date not read"
        return (FAIL if days < 14 else PASS), "%d days left" % days

    def dom_04(self):
        r = self.get("http://%s/" % self.parts.netloc)
        if r.error in ("budget", "dns", "net"):
            return ERROR, r.detail
        if urlsplit(r.url).scheme == "https":
            return PASS, ""  # sent on to https, whatever https then answers
        if r.error:
            return FAIL, "the plain http address does not answer"
        return FAIL, "plain http answers %s without moving to https" % r.status

    def dom_05(self):
        if self.host.startswith("www."):
            twin = self.host[4:]
        elif self.host.count(".") == 1:
            twin = "www." + self.host
        else:
            return NA, "a sub-name has no www twin"
        r = self.get("https://%s/" % twin)
        if r.error == "budget":
            return ERROR, r.detail
        if r.error or r.status != 200:
            return FAIL, "%s does not work (%s)" % (twin, r.detail or r.status)
        return PASS, ""

    # --- page
    def web_01(self):
        r = self.home()
        if r.error in ("budget", "net", "blocked"):
            return ERROR, r.detail or "not requested"
        if r.error:
            return FAIL, "the page does not open: %s" % (r.detail or r.error)
        if r.status != 200:
            return FAIL, "the page answers %d" % r.status
        pg = self.page()
        if re.search(r"DEPLOYMENT_NOT_FOUND|domain is for sale|buy this domain|this domain is parked|parked free"
                     r"|welcome to nginx|account suspended", pg.title + " " + pg.visible, re.I):
            return FAIL, "the address shows an error or parking page"
        if len(pg.visible) < 20 and not (pg.scripts or pg.inline):
            return FAIL, "the page is empty"
        if pg.shell():
            self.scripts()
            if self.broken_scripts:
                return FAIL, "a script file does not load, so the screen stays blank: " + clean(self.broken_scripts[0], 80)
            return PASS, "drawn by script; its script files load"
        return PASS, ""

    def web_02(self):
        if not self.is_up():
            return DOWN
        ok = "width=" in self.page().metas.get("viewport", "")
        return (PASS, "") if ok else (FAIL, "no telephone layout tag (viewport)")

    def web_03(self):
        if not self.is_up():
            return DOWN
        r = self.home()
        what = "%.1f s, %d KB" % (r.seconds, len(r.body) // 1024)
        return (FAIL if r.seconds > SLOW_SECONDS or len(r.body) > 1_000_000 or r.truncated else PASS), what

    def web_05(self):
        if not self.is_up():
            return DOWN
        here = urlsplit(self.home().url).path or "/"
        urls = []
        for url in self.links(r""):
            p = urlsplit(url)
            if p.query or (p.path or "/") == here or RISKY_PATH.search(p.path) \
                    or re.search(r"\.(png|jpe?g|gif|webp|svg|ico|css|js|zip|mp4|apk|exe)$", p.path, re.I):
                continue
            urls.append(url)
        self.scripts()
        if self.broken_scripts:
            return FAIL, "script file does not load: " + clean(", ".join(self.broken_scripts[:3]), 100)
        if not urls:
            return (BLIND, "the page is drawn by script") if self.page().shell() else (NA, "no links to follow")
        broken, unread = [], 0
        for url in urls[:10]:
            r = self.get(url)
            if r.error in ("budget", "blocked", "net"):
                unread += 1
            elif r.error or r.status >= 400:
                broken.append("%s (%s)" % (urlsplit(url).path, r.status or r.error))
        if broken:
            return FAIL, "broken link: " + clean(", ".join(broken[:4]), 120)
        if unread:
            return ERROR, "%d links not checked" % unread
        return PASS, "%d links open" % len(urls[:10])

    def web_06(self):
        if not self.is_up():
            return DOWN
        if self.page().shell():
            return BLIND, "the page is drawn by script"
        text = self.page().visible
        m = re.search(r"(?i:lorem ipsum|\[\s*(insert|placeholder)\b)|TO CONFIRM|\bTODO\b|\{\{\s*[\w.]+\s*\}\}", text)
        return (FAIL, "unfinished text on the page: %s" % clean(m.group(0), 30)) if m else (PASS, "")

    def web_07(self):
        if not self.is_up():
            return DOWN
        r = self.missing()
        if r.error:
            return ERROR, r.detail
        if r.status in (404, 410):
            return PASS, ""
        if r.status == 200:
            return FAIL, "a made-up address answers 200 instead of 'not found'"
        return BLIND, "a made-up address answers %d" % r.status

    def web_08(self):
        url = self.biz.get("health_url", "-")
        if url in ("", "-"):
            return BLIND, "no health address is recorded for this business"
        r = self.get(url)
        if r.error in ("budget", "net", "blocked"):
            return ERROR, r.detail or "not requested"
        if r.error or r.status != 200:
            return FAIL, "health address: %s" % (r.detail or r.status)
        try:
            data = json.loads(r.text())
        except ValueError:
            return PASS, "answers 200"
        if not isinstance(data, dict):
            return PASS, "answers 200"
        if data.get("ok") is False or str(data.get("status", "ok")).lower() not in ("ok", "healthy", "up"):
            return FAIL, "the service says it is not well"
        off = []
        for key, value in data.items():
            if key.endswith("Ready") and value is False:
                off.append(key)
            elif isinstance(value, dict):
                off += ["%s.%s" % (key, k) for k, v in value.items() if k.endswith("Ready") and v is False]
        return PASS, ("answers; it reports not ready: " + clean(", ".join(off[:4]), 90)) if off else "answers"

    # --- analytics
    def ga_01(self):
        if not self.is_up():
            return DOWN
        blob = self.page().source
        tag = r"googletagmanager\.com/(gtag/js|gtm\.js)|gtag\(\s*['\"]config['\"]\s*,\s*['\"]G-[A-Z0-9]{6,}"
        if re.search(tag, blob) or re.search(tag, self.scripts()):
            return PASS, ""
        blob += self.scripts()
        others = [name for name, mark in (("Cloudflare", "cloudflareinsights"), ("Vercel", "_vercel/insights"),
                                          ("Umami", "data-website-id"), ("Plausible", "plausible.io/js"))
                  if mark in blob]
        note = "no Google tag found" + (" (another counter is there: %s)" % ", ".join(others) if others else "")
        if not self.scripts_complete:
            return BLIND, note + ", but not every script could be read"
        return FAIL, note

    # --- search
    def _robots(self):
        return self.get(urljoin(self.home().url, "/robots.txt"))

    def seo_01(self):
        if not self.is_up():
            return DOWN
        r = self._robots()
        if r.error:
            return ERROR, r.detail
        if r.status != 200 or "html" in r.ctype():
            return FAIL, "no robots.txt"
        agents, star, last_agent = [], [], False
        for line in r.text().splitlines():
            key, sep, value = line.split("#")[0].partition(":")
            if not sep:
                continue
            key, value = key.strip().lower(), value.strip()
            if key == "user-agent":
                agents = agents + [value] if last_agent else [value]
                last_agent = True
            else:
                last_agent = False
                if "*" in agents and key in ("allow", "disallow"):
                    star.append((key, value))
        if ("disallow", "/") in star and not any(k == "allow" for k, _ in star):
            return FAIL, "robots.txt blocks the whole site"
        return PASS, ""

    def seo_02(self):
        if not self.is_up():
            return DOWN
        named = []
        robots = self._robots()
        if not robots.error and robots.status == 200:
            named = [u for u in re.findall(r"(?im)^\s*sitemap:\s*(\S+)", robots.text()) if self.same_site(u)]
        r = self.get(named[0] if named else urljoin(self.home().url, "/sitemap.xml"))
        if r.error:
            return ERROR, r.detail
        if r.status == 200 and re.search(rb"<(\w+:)?(urlset|sitemapindex)", r.body[:4000]):
            return PASS, ""
        return FAIL, "no sitemap found"

    def seo_03(self):
        if not self.is_up():
            return DOWN
        flags = self.page().metas.get("robots", "") + " " + self.home().headers.get("x-robots-tag", "")
        return (FAIL, "the page tells search engines not to list it") if "noindex" in flags.lower() else (PASS, "")

    # --- sharing and titles
    def shr_01(self):
        if not self.is_up():
            return DOWN
        title = self.page().title.strip()
        if title.lower() in ("", "document", "vite app", "react app", "create next app", "untitled", "home", "index",
                             "vite + react", "vite + react + ts", "new project"):
            return FAIL, "no real title (%s)" % (clean(title, 30) or "empty")
        return PASS, ""

    def shr_02(self):
        if not self.is_up():
            return DOWN
        ok = len(self.page().metas.get("description", "")) >= 10
        return (PASS, "") if ok else (FAIL, "no description")

    def shr_03(self):
        if not self.is_up():
            return DOWN
        lack = [k for k in ("og:title", "og:description") if not self.page().metas.get(k)]
        return (FAIL, "missing %s" % " and ".join(lack)) if lack else (PASS, "")

    def shr_04(self):
        if not self.is_up():
            return DOWN
        src = self.page().metas.get("og:image", "")
        if not src:
            return FAIL, "no sharing picture"
        r = self.get(urljoin(self.home().url, src))
        if r.error in ("budget", "net", "blocked"):
            return ERROR, r.detail or "not requested"
        if r.error or r.status != 200 or not r.ctype().startswith("image/"):
            return FAIL, "the sharing picture does not load (%s)" % (r.status or r.detail)
        return PASS, ""

    def shr_05(self):
        if not self.is_up():
            return DOWN
        for href in self.page().icons[:2] + ["/favicon.ico"]:
            if href.startswith("data:"):
                return PASS, ""
            r = self.get(urljoin(self.home().url, href))
            if not r.error and r.status == 200 and "html" not in r.ctype():
                return PASS, ""
            if r.error in ("budget", "net"):
                return ERROR, r.detail
        return FAIL, "no icon found"

    # --- mail
    def _mail(self):
        d = self.biz.get("mail_domain", "-")
        return "" if d in ("", "-") else d

    def mail_01(self):
        if not self._mail():
            return BLIND, "no mail domain recorded"
        state, records = self.net.dns(self._mail(), "MX")
        if state == "error":
            return ERROR, "DNS did not answer"
        if state == "none" or records == ["."]:
            return FAIL, "%s cannot receive mail (no MX)" % self._mail()
        return PASS, ""

    def _txt(self, name, start):
        state, records = self.net.dns(name, "TXT")
        return state, [t for t in records if t.lower().lstrip().startswith(start)]

    def mail_02(self):
        if not self._mail():
            return BLIND, "no mail domain recorded"
        where = self._mail()
        state, spf = self._txt(where, "v=spf1")
        if state != "error" and not spf and self.biz.get("dkim_selector") == "resend":
            where = "send." + self._mail()  # Resend sends from this sub-name
            state, spf = self._txt(where, "v=spf1")
        if state == "error":
            return ERROR, "DNS did not answer"
        if not spf:
            return FAIL, "no SPF record for %s" % self._mail()
        if len(spf) > 1:
            return FAIL, "%d SPF records on %s: receivers treat that as an error" % (len(spf), where)
        if re.search(r"(^|\s)\+?all(\s|$)", spf[0]):
            return FAIL, "SPF on %s lets anyone send" % where
        return PASS, "on %s" % where

    def mail_03(self):
        selector = self.biz.get("dkim_selector", "-")
        if not self._mail() or selector in ("", "-"):
            return BLIND, "the DKIM selector is not recorded"
        state, records = self.net.dns("%s._domainkey.%s" % (selector, self._mail()), "TXT")
        if state == "error":
            return ERROR, "DNS did not answer"
        keys = [m.group(1).strip() for t in records for m in [re.search(r"(?:^|;)\s*p=([^;]*)", t)] if m]
        if not keys:
            return FAIL, "no DKIM key at %s for %s" % (selector, self._mail())
        return (PASS, "") if any(keys) else (FAIL, "the DKIM key at %s is revoked (empty)" % selector)

    def mail_04(self):
        if not self._mail():
            return BLIND, "no mail domain recorded"
        state, records = self._txt("_dmarc." + self._mail(), "v=dmarc1")
        if state == "error":
            return ERROR, "DNS did not answer"
        if len(records) != 1:
            return FAIL, "%s DMARC record for %s" % ("no" if not records else "more than one", self._mail())
        m = re.search(r"\bp\s*=\s*(\w+)", records[0])
        return PASS, "policy " + clean(m.group(1), 12) if m else ""

    def mail_05(self):
        if not self.is_up():
            return DOWN
        for pg in self.read_pages():
            # the repeats are bounded: a page full of dots must not stall the run
            if pg.textarea or re.search(r"mailto:[^\"'?]{1,254}@|data-cfemail|/cdn-cgi/l/email-protection", pg.source) \
                    or re.search(r"\b[\w.+-]{1,64}@[\w-]{1,63}\.[a-z]{2,24}\b", pg.visible, re.I):
                return PASS, ""
        if self.page().shell():
            return BLIND, "the page is drawn by script"
        return FAIL, "no contact address or message form found on the first, contact or legal pages"

    # --- payments
    def pay_06(self):
        if not self.is_up():
            return DOWN
        pages = [self.page()] + self.extra_pages(r"pricing|plans|price")
        money = r"(US\$|CA\$|C\$|A\$|\$|₹|€|£)\s?\d|\d\s?(USD|CAD|INR|dollars)\b"
        if any(re.search(money, p.visible) for p in pages):
            return PASS, ""
        if self.page().shell():
            return BLIND, "the page is drawn by script"
        return FAIL, "no price found on the first or pricing page"

    # --- legal
    def _legal_result(self, topic):
        if not self.is_up():
            return DOWN
        result, detail, _ = self.legal(topic)
        return result, clean(detail)

    def leg_01(self):
        return self._legal_result("privacy")

    def leg_02(self):
        return self._legal_result("terms")

    def leg_03(self):
        result = self._legal_result("refund")
        if result[0] == FAIL:
            terms = self.legal("terms")[2]
            if terms and any("refund" in h.lower() for h in terms.headings):
                return PASS, "a refund heading in the terms"
        return result

    def _wording(self, needle, missing):
        if not self.is_up():
            return DOWN
        if re.search(needle, self.words(), re.I):
            return PASS, ""
        if self.page().shell():
            return BLIND, "the page is drawn by script"
        return FAIL, missing

    def leg_04(self):
        name = self.biz.get("legal_name", "-")
        if name in ("", "-"):
            return BLIND, "no legal name recorded"
        return self._wording(re.escape(name), "the legal name %s is not on the pages read" % name)

    def leg_05(self):
        address = self.biz.get("legal_address", "-")
        if address in ("", "-"):
            return BLIND, "no address recorded"
        return self._wording(re.escape(address), "the mailing address is not on the pages read")

    def leg_06(self):
        renew = self._wording(r"renew|recurring|automatically", "the pages do not say that it renews")
        if renew[0] != PASS:
            return renew
        return self._wording(r"cancel", "the pages do not say how to cancel")

    def leg_07(self):
        return self._wording(r"entertainment|\b(18|19|21)\s?\+|\b(18|19|21) (years|or older|and over)"
                             r"|age of majority|adults only|under (that|the) age|at least (18|19|21)",
                             "no 'for entertainment' or age wording")

    def leg_08(self):
        if not self.is_up():
            return DOWN
        found, bad = 0, []
        for topic in LEGAL:
            result, url, pg = self.legal(topic)
            if pg:
                found += 1
                m = re.search(r"\[\s*to (be )?confirm|TO CONFIRM|not (yet )?in force|\(draft\)|\bdraft (for|notice|policy)"
                              r"|[—-]\s*draft\b|do not rely on this", pg.title + " " + pg.visible, re.I)
                if m:
                    bad.append(urlsplit(url).path)
        if bad:
            return FAIL, "published as a draft: " + clean(", ".join(bad), 80)
        return (PASS, "") if found else (NA, "no legal page to read")

    # --- social
    def soc_02(self):
        if not self.is_up():
            return DOWN
        urls = []
        for href, _ in self.page().anchors:
            try:
                host = (urlsplit(href).hostname or "").lower().removeprefix("www.")
            except ValueError:
                continue
            if href.startswith("http") and host in SOCIAL and href not in urls:
                urls.append(href)
        if not urls:
            return NA, "no social links on the page"
        unsure = 0
        for url in urls[:4]:
            r = self.get(url)
            if r.status in (404, 410):
                return FAIL, "dead social link: " + clean(url, 90)
            unsure += r.status != 200
        if unsure:
            return BLIND, "the social site would not say"
        return PASS, "no link answers 'not found'"


# The order here is the order of checking: what matters most first, in case time runs out.
AUTO = ["WEB-01", "DOM-01", "DOM-02", "DOM-03", "LEG-01", "LEG-02", "LEG-03", "LEG-04", "LEG-05", "LEG-06", "LEG-07",
        "LEG-08", "MAIL-05", "MAIL-01", "WEB-08", "PAY-06", "MAIL-02", "MAIL-03", "MAIL-04", "WEB-02", "WEB-03",
        "SEO-03", "SHR-01", "SHR-02", "SHR-03", "DOM-04", "DOM-05", "SEO-01", "SEO-02", "SHR-04", "SHR-05", "WEB-06",
        "WEB-07", "WEB-05", "GA-01", "SOC-02"]
DNS_ONLY = {"MAIL-01", "MAIL-02", "MAIL-03", "MAIL-04"}


def check_business(biz, wanted, net, results, info):
    site = Site(biz, net)
    for item in AUTO:
        if item not in wanted:
            continue
        if not site.url and item not in DNS_ONLY:
            results[item] = (BLIND, "no public address is recorded")
            continue
        try:
            results[item] = getattr(site, item.lower().replace("-", "_"))()
        except _Budget:
            results[item] = (ERROR, "ran out of time")
        except Exception as e:  # one broken check must not hide the others
            results[item] = (ERROR, "the checker itself failed here (%s)" % type(e).__name__)
            info["fault"] = "%s %s: %s" % (biz["key"], item, type(e).__name__)
    if site.url:
        try:
            info["home_error"] = site.home().error
            info["checkout_seen"] = site.has_checkout()
        except Exception as e:
            info["fault"] = "%s page: %s" % (biz["key"], type(e).__name__)


# ---------------------------------------------------------------- input files

def read_table(path, columns):
    rows, head = [], None
    with open(path, encoding="utf-8-sig") as f:
        for number, line in enumerate(f, 1):
            line = line.rstrip("\r\n")
            if not line.strip() or line.startswith("#"):
                continue
            cells = [c.strip() for c in line.split("\t")]
            if head is None:
                head = cells
                lack = set(columns) - set(head)
                if lack:
                    raise ValueError("%s: missing columns %s" % (os.path.basename(path), ", ".join(sorted(lack))))
                continue
            if len(cells) != len(head):
                raise ValueError("%s line %d: %d columns, expected %d"
                                 % (os.path.basename(path), number, len(cells), len(head)))
            rows.append(dict(zip(head, cells)))
    if not rows:
        raise ValueError("%s has no rows" % os.path.basename(path))
    return rows


def load(base):
    items = read_table(os.path.join(base, "checklist.tsv"),
                       "id group label question check applies how who severity next".split())
    biz = read_table(os.path.join(base, "businesses.tsv"),
                     "key name address kind state takes_money mail_domain dkim_selector health_url".split())
    for rows, key in ((items, "id"), (biz, "key")):
        seen = set()
        for row in rows:
            if row[key].lower() in seen:  # fact lines are matched without regard to capitals
                raise ValueError("repeated %s %s" % (key, row[key]))
            seen.add(row[key].lower())
    for i in items:
        if i["severity"] not in (STOPS, SHOULD, NICE) or i["check"] not in ("AUTO", "PERSON") or i["group"] not in GROUPS:
            raise ValueError("checklist.tsv %s: bad severity, check or group" % i["id"])
    known = set(KINDS).union(*({a.strip() for a in i["applies"].split(",")} for i in items)) - {"all"}
    for b in biz:
        if b["state"] not in STATES or b["takes_money"] not in ("yes", "no", "off"):
            raise ValueError("businesses.tsv %s: state or takes_money not understood" % b["key"])
        unknown = [k for k in (k.strip() for k in b["kind"].split(",")) if k not in known]
        if unknown:  # a misspelt kind would silently drop its checks and could make "safe" too easy
            raise ValueError("businesses.tsv %s: unknown kind '%s'" % (b["key"], unknown[0]))
        if b["address"] not in ("", "-") and not b["address"].lower().startswith(("https://", "http://")):
            raise ValueError("businesses.tsv %s: the address must start with https:// or http://, or be -" % b["key"])
    return items, biz


def read_facts(folder, keys, item_ids, today):
    """One line: business | item id | yes or no | date | proof. Newest date wins; on one date, 'no' wins."""
    facts, ignored = {}, []
    key_of, id_of = {k.lower(): k for k in keys}, {i.upper(): i for i in item_ids}  # capitals do not matter
    names =sorted(n for n in os.listdir(folder) if n.lower().endswith(".txt")) if os.path.isdir(folder) else []
    for name in names:
        path = os.path.join(folder, name)
        try:
            if os.path.getsize(path) > 200_000:
                ignored.append("%s: file is too large, not read" % clean(name, 60))
                continue
            with open(path, "rb") as f:
                raw = f.read()
        except OSError:
            ignored.append("%s: could not be read" % clean(name, 60))
            continue
        text = raw.decode("utf-16" if raw[:2] in (b"\xff\xfe", b"\xfe\xff") else "utf-8-sig", "replace")
        for number, line in enumerate(text.splitlines(), 1):
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            where = "%s line %d" % (clean(name, 60), number)
            cells = [c.strip() for c in line.split("|", 4)]
            if len(cells) != 5:
                ignored.append(where + ": not in the form business | item | yes or no | date | proof")
                continue
            key, item = key_of.get(cells[0].lower()), id_of.get(cells[1].upper())
            answer, date, proof = cells[2].lower(), cells[3], cells[4]
            try:
                day = dt.date.fromisoformat(date) if re.fullmatch(r"\d{4}-\d{2}-\d{2}", date) else None
            except ValueError:
                day = None
            why = ("unknown business" if key is None else "unknown item id" if item is None
                   else "answer is not yes or no" if answer not in ("yes", "no")
                   else "date is not YYYY-MM-DD" if day is None
                   else "date is in the future" if day > today + dt.timedelta(days=1)
                   else "no proof given" if len(proof) < 3 else "")
            if why:
                ignored.append("%s: %s" % (where, why))
                continue
            old = facts.get((key, item))
            if old is None or day > old["date"] or (day == old["date"] and answer == "no"):
                facts[(key, item)] = {"answer": answer, "date": day, "proof": clean(proof), "from": where}
    return facts, ignored


# ---------------------------------------------------------------- judging

def judge(item, auto, fact, today):
    """-> (status, detail, by). status: green, red, unproven, na."""
    stale = bool(fact) and (today - fact["date"]).days > STALE_DAYS
    said = fact["answer"] if fact else None
    again = " - check again, the answer is older than %d days" % STALE_DAYS if stale else ""
    no_text = "answered NO on %s: %s%s" % (fact["date"], fact["proof"], again) if said == "no" else ""
    if item["check"] == "PERSON":
        if said == "no":
            return "red", no_text, "person"
        if said == "yes":
            if stale:
                return "unproven", "check again: the yes of %s is older than %d days" % (fact["date"], STALE_DAYS), "person"
            return "green", "yes on %s: %s" % (fact["date"], fact["proof"]), "person"
        return "unproven", "nobody has answered yet", "person"
    result, detail = auto or (BLIND, "no automatic check is built for this line")
    if result == FAIL:
        if said == "yes":
            detail += "; a person said yes on %s, but the check fails" % fact["date"]
        return "red", detail, "auto"
    if said == "no":
        if stale and result == PASS:
            return "unproven", "check again: the check passes now, a person said no on %s" % fact["date"], "person"
        return "red", no_text, "person"
    if result == PASS:
        return "green", detail, "auto"
    if result == NA:
        return "na", detail, "auto"
    if result == BLIND and said == "yes":
        if stale:
            return "unproven", "check again: the yes of %s is older than %d days" % (fact["date"], STALE_DAYS), "person"
        return "green", "machine cannot see it; yes on %s: %s" % (fact["date"], fact["proof"]), "person"
    return "unproven", ("could not check: " if result == ERROR else "the machine cannot see this: ") + detail, "auto"


def applies(item, biz):
    want = {a.strip() for a in item["applies"].split(",")}
    return "all" in want or bool(want & {k.strip() for k in biz["kind"].split(",")})


def evaluate(items, businesses, facts, auto, infos, today):
    by_id = {i["id"]: i for i in items}
    out = []
    for b in businesses:
        if b["state"] == "dropped":
            continue
        rows = {}
        for i in items:
            if not applies(i, b):
                continue
            status, detail, by = judge(i, auto.get(b["key"], {}).get(i["id"]), facts.get((b["key"], i["id"])), today)
            rows[i["id"]] = {"status": status, "detail": detail, "by": by}
        info = infos.get(b["key"], {})
        real_order = facts.get((b["key"], "PAY-02"))
        # A checkout found on a page counts, whatever the records say, unless someone recorded it as switched off.
        unexpected = bool(info.get("checkout_seen")) and b["takes_money"] == "no"
        ordered = bool(real_order and real_order["answer"] == "yes") and b["takes_money"] != "off"
        paying = b["takes_money"] == "yes" or ordered or unexpected
        delivery = []
        if paying:
            # Whatever the business is filed as: if money can be taken, delivery has to be shown.
            for item_id in ("DEL-01", "DEL-02"):
                row = rows.get(item_id)
                if row is None and item_id in by_id:
                    status, detail, by = judge(by_id[item_id], None, facts.get((b["key"], item_id)), today)
                    row = rows[item_id] = {"status": status, "detail": detail, "by": by}
                if row is None or row["status"] != "green":
                    delivery.append(item_id)
                    if row is not None:
                        row["status"] = "red"
        counted = b["state"] == "live" or paying
        stops = [k for k, r in rows.items() if by_id[k]["severity"] == STOPS and r["status"] != "na"]
        safe = (b["state"] == "live" and bool(stops) and not delivery
                and all(rows[k]["status"] == "green" for k in stops))
        out.append({"biz": b, "rows": rows, "paying": paying, "delivery": delivery, "counted": counted, "safe": safe,
                    "unexpected": unexpected,
                    "checkout_off": bool(info.get("checkout_seen")) and b["takes_money"] == "off" and not paying})
    return out


# ---------------------------------------------------------------- report

WORST = {"DOM": 0, "WEB": 1, "PAY": 2, "DEL": 3, "LEG": 4, "MAIL": 5, "APP": 6, "MON": 7, "OWN": 8}


def reds(results, by_id):
    """(rank, order, business, item id) for every red line of a counted business, worst first."""
    lines = []
    for n, r in enumerate(results):
        if not r["counted"]:
            continue
        money = 0 if r["paying"] else 1
        if r["delivery"]:
            lines.append((0, n, r, None))
        for item_id, row in r["rows"].items():
            if row["status"] != "red" or (r["delivery"] and item_id in r["delivery"]):
                continue
            severity = by_id[item_id]["severity"]
            rank = {STOPS: 1, SHOULD: 3, NICE: 5}[severity] + money
            lines.append((rank, n, r, item_id))
    return sorted(lines, key=lambda x: (x[0], x[1], WORST.get(x[3].split("-")[0], 9) if x[3] else -1,
                                        list(by_id).index(x[3]) if x[3] else -1))


def cell(result, group):
    states = [row["status"] for k, row in result["rows"].items() if k.split("-")[0] == group]
    states = [s for s in states if s != "na"]
    if not states:
        return "-"
    bad, open_ = states.count("red"), states.count("unproven")
    return " ".join((["R%d" % bad] if bad else []) + (["?%d" % open_] if open_ else [])) or "ok"


def report(items, businesses, results, ignored, stamp, seconds, network_down, faults):
    by_id = {i["id"]: i for i in items}
    live = [r for r in results if r["biz"]["state"] == "live"]
    safe = [r for r in live if r["safe"]]
    paying = [r for r in results if r["paying"]]
    unproven_delivery = [r for r in paying if r["delivery"]]
    first = "**%d of %d live businesses are safe to sell.**" % (len(safe), len(live))
    if paying:
        first += " %d can take money now (%s); %d of them cannot show delivery." % (
            len(paying), ", ".join(r["biz"]["name"] for r in paying), len(unproven_delivery))
    if network_down:
        first = "**COULD NOT CHECK: this machine's network looks down. No web result below is current.**"
    out = [first, "",
           "Checked %s UTC in %d seconds by okaytosell (plain GET, DNS and TLS only). "
           "The page is only as fresh as that time." % (stamp.strftime("%Y-%m-%d %H:%M"), seconds),
           "Safe to sell = every STOPS SELLING line is proven. Red = checked and failed, or answered no. "
           "? = nobody has shown it yet; that also blocks 'safe'."]
    if faults:
        out += ["", "**The checker had a fault:** " + clean("; ".join(faults), 200)]
    worst = reds(results, by_id)

    def line(r, item_id):
        i, row = by_id[item_id], r["rows"][item_id]
        return "- **%s** - %s: %s. Next: %s (%s). [%s]" % (
            r["biz"]["name"], i["label"], row["detail"].rstrip("."), i["next"], i["who"], item_id)

    out += ["", "## Red, worst first"]
    for rank, title in ((0, "Money can be taken, delivery is not proven"), (1, "Stops selling - takes money now"),
                        (2, "Stops selling - other live businesses"), (3, "Should fix - takes money now"),
                        (4, "Should fix - other live businesses")):
        rows = [x for x in worst if x[0] == rank]
        if not rows:
            continue
        out += ["", "### " + title]
        for _, _, r, item_id in rows:
            if item_id:
                out.append(line(r, item_id))
                continue
            why = "; ".join("%s: %s" % (by_id[k]["label"].lower(), r["rows"][k]["detail"]) for k in r["delivery"])
            said_no = any("answered NO" in r["rows"][k]["detail"] for k in r["delivery"])
            step = ("switch delivery on, or close the checkout, then show one real delivery" if said_no else
                    "show one real delivery and that delivery is on (two fact lines), or close the checkout")
            odd = " The page carries checkout code although the records say no money is taken." if r["unexpected"] else ""
            out.append("- **%s - PAYING WORKS, DELIVERY IS NOT PROVEN.** %s.%s Next: %s (whoever owns delivery; or close the checkout"
                       " until it works). [%s]" % (r["biz"]["name"], why.rstrip("."), odd, step,
                                                         " ".join(r["delivery"])))
    small = {}
    for rank, _, r, item_id in worst:
        if rank >= 5:
            small.setdefault(r["biz"]["name"], []).append("%s (%s)" % (by_id[item_id]["label"].lower(), item_id))
    if small:
        out += ["", "### Small things"] + ["- **%s**: %s" % (k, ", ".join(v)) for k, v in small.items()]
    if not worst:
        out += ["", "Nothing is red."]

    ordered = sorted(results, key=lambda r: STATES.index(r["biz"]["state"]))
    used = [g for g in GROUPS if any(cell(r, g) != "-" for r in ordered)]
    out += ["", "## Business by group", "ok = all proven, R2 = two red, ?3 = three not proven, - = does not apply", "",
            "| Business | state | safe | " + " | ".join(used) + " |", "|" + "---|" * (len(used) + 3)]
    for r in ordered:
        state = r["biz"]["state"]
        out.append("| %s | %s | %s | %s |" % (r["biz"]["name"], state,
                   ("yes" if r["safe"] else "NO") if state == "live" else "-", " | ".join(cell(r, g) for g in used)))
    dropped = [b["name"] for b in businesses if b["state"] == "dropped"]
    if dropped:
        out += ["", "Dropped, not checked: " + ", ".join(dropped) + "."]
    waiting = [r for r in ordered if not r["counted"]]
    failed = ["- %s (%s): %s" % (r["biz"]["name"], r["biz"]["state"],
              ", ".join("%s (%s)" % (by_id[k]["label"].lower(), k) for k, row in r["rows"].items() if row["status"] == "red"))
              for r in waiting if any(row["status"] == "red" for row in r["rows"].values())]
    if failed:
        out += ["", "## Failing already, not live yet (not counted above)"] + failed

    out += ["", "## Not proven yet on STOPS SELLING lines (each needs a check or a fact line)"]
    for r in ordered:
        if r["counted"]:
            ids = [k for k, row in r["rows"].items() if row["status"] == "unproven" and by_id[k]["severity"] == STOPS]
            if ids:
                out.append("- %s (`%s`): %s" % (r["biz"]["name"], r["biz"]["key"], ", ".join(ids)))
    notes = ["- %s: checkout code is on the page and recorded as switched off: look that it still is."
             % r["biz"]["name"] for r in results if r["checkout_off"]]
    for r in results:  # the service answers, but says of itself that a part is not ready
        detail = r["rows"].get("WEB-08", {}).get("detail", "")
        if "reports not ready" in detail:
            notes.append("- %s: the service %s [WEB-08]" % (r["biz"]["name"], detail.split("; it ", 1)[-1]))
    if notes:
        out += ["", "## Look at"] + notes
    if ignored:
        out += ["", "## Fact lines that were not used"] + ["- " + x for x in ignored[:40]]
        if len(ignored) > 40:
            out.append("- and %d more" % (len(ignored) - 40))
    out += ["", "## How to send a fact",
            "A .txt file in the `facts` folder, one line each: `business key | item id | yes or no | YYYY-MM-DD | proof`.",
            "The item ids and their questions are in checklist.tsv; the business keys are in businesses.tsv."]
    return "\n".join(out) + "\n"


def write(path, text):
    tmp = "%s.%s.tmp" % (path, os.urandom(4).hex())  # its own name: a second run may be writing here too
    try:
        with open(tmp, "x", encoding="utf-8", newline="\n") as f:
            f.write(text)
        for attempt in range(40):
            try:
                os.replace(tmp, path)
                break
            except PermissionError:  # Windows: a second run is putting its own file there this instant
                if attempt == 39:
                    raise
                time.sleep(0.05)
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)


def run(base=HERE, out_dir=None, net=None, today=None):
    started = time.monotonic()
    out_dir = out_dir or base
    stamp = dt.datetime.now(dt.timezone.utc)
    today = today or stamp.date()
    try:
        items, businesses = load(base)
    except (OSError, ValueError, UnicodeError) as e:
        os.makedirs(out_dir, exist_ok=True)
        write(os.path.join(out_dir, "STATUS.md"),
              "**COULD NOT CHECK: an input file is broken: %s**\n" % clean(e, 200))
        return 2, None
    facts, ignored = read_facts(os.path.join(base, "facts"), {b["key"] for b in businesses},
                                {i["id"] for i in items}, today)
    net = net or Net()
    auto, infos, threads = {}, {}, []
    for b in businesses:
        if b["state"] == "dropped":
            continue
        wanted = {i["id"] for i in items if i["check"] == "AUTO" and applies(i, b)}
        auto[b["key"]], infos[b["key"]] = {}, {}
        t = threading.Thread(target=check_business, args=(b, wanted, net, auto[b["key"]], infos[b["key"]]), daemon=True)
        t.start()
        threads.append((b, wanted, t))
    for b, wanted, t in threads:
        t.join(max(0.1, net.left() + 6))
        if t.is_alive():
            infos[b["key"]]["fault"] = "%s did not finish in time" % b["key"]
        snapshot = dict(auto[b["key"]])
        for item_id in wanted & set(AUTO):
            snapshot.setdefault(item_id, (ERROR, "ran out of time"))
        auto[b["key"]], infos[b["key"]] = snapshot, dict(infos[b["key"]])
    reached = [i["home_error"] for i in infos.values() if "home_error" in i]
    network_down = len(reached) >= 2 and all(e in ("dns", "net", "connect", "timeout") for e in reached)
    if network_down:
        auto = {k: {i: (ERROR, "this machine's network looks down") for i in v} for k, v in auto.items()}
    faults = [i["fault"] for i in infos.values() if "fault" in i]
    results = evaluate(items, businesses, facts, auto, infos, today)
    by_id = {i["id"]: i for i in items}
    stop_red = any(x[0] in (0, 1, 2) for x in reds(results, by_id))
    code = 1 if stop_red else 2 if (network_down or faults) else 0
    seconds = round(time.monotonic() - started)
    data = {
        "checked_utc": stamp.strftime("%Y-%m-%dT%H:%M:%SZ"), "seconds": seconds, "requests": net.requests,
        "exit_code": code, "network_down": network_down, "checker_faults": faults,
        "live": sum(r["biz"]["state"] == "live" for r in results),
        "safe_to_sell": [r["biz"]["key"] for r in results if r["safe"]],
        "businesses": [{
            "key": r["biz"]["key"], "name": r["biz"]["name"], "state": r["biz"]["state"], "can_take_money": r["paying"],
            "delivery_not_proven": bool(r["delivery"]), "safe_to_sell": r["safe"],
            "items": [{"id": k, "severity": by_id[k]["severity"], **row} for k, row in r["rows"].items()],
        } for r in results],
        "unused_fact_lines": ignored,
    }
    os.makedirs(out_dir, exist_ok=True)
    write(os.path.join(out_dir, "status.json"), json.dumps(data, indent=1, ensure_ascii=False) + "\n")
    write(os.path.join(out_dir, "STATUS.md"),
          report(items, businesses, results, ignored, stamp, seconds, network_down, faults))
    return code, data


def start(folder):
    """A new folder of your own: the checklist, the example rows and an empty facts folder."""
    if os.path.exists(folder):
        print("okaytosell: %s is there already; nothing written" % folder)
        return 2
    os.makedirs(os.path.join(folder, "facts"))
    for name in ("checklist.tsv", "businesses.tsv"):
        shutil.copyfile(os.path.join(HERE, "example", name), os.path.join(folder, name))
    print("okaytosell: made %s; edit businesses.tsv in it, then run with --dir %s" % (folder, folder))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(prog="okaytosell", description="Which of your businesses is safe to sell? (GET, DNS, TLS only).")
    ap.add_argument("--dir", help="folder with checklist.tsv, businesses.tsv and facts "
                    "(default: the made-up example beside this file)")
    ap.add_argument("--init", metavar="FOLDER", help="make a new folder of your own to fill in, then stop")
    ap.add_argument("--out", help="folder for STATUS.md and status.json (default: the --dir folder)")
    ap.add_argument("--seconds", type=float, default=48.0, help="time limit for the whole run (default 48)")
    args = ap.parse_args(argv)
    if args.init:
        return start(args.init)
    if args.dir is None:
        if {"site-packages", "dist-packages"} & set(HERE.split(os.sep)):  # installed: do not write in there
            ap.error("say which folder: make one with --init mysites, then use --dir mysites")
        args.dir = os.path.join(HERE, "example")
    code, data = run(args.dir, args.out, Net(budget=args.seconds))
    if data:
        if data["network_down"]:  # exit can still be 1: what a person answered NO stays red
            print("okaytosell: this machine's network looks down; no web result is current")
        print("okaytosell: %d of %d live businesses safe to sell; %d requests in %d s; exit %d"
              % (len(data["safe_to_sell"]), data["live"], data["requests"], data["seconds"], code))
    else:
        print("okaytosell: could not check, see STATUS.md; exit %d" % code)
    return code


if __name__ == "__main__":
    sys.exit(main())
