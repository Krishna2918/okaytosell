"""Tests for okaytosell.py with a made-up web server, DNS server and certificates on 127.0.0.1.

Run:  python -B tests/test_okaytosell.py        (needs the 'cryptography' package, for test certificates only)
Nothing here leaves the machine.
"""
import contextlib
import datetime as dt
import io
import ipaddress
import json
import os
import re
import shutil
import socket
import ssl
import struct
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.x509.oid import ExtendedKeyUsageOID, NameOID

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
import okaytosell as tool  # noqa: E402

EXAMPLE = os.path.join(ROOT, "example")

TODAY = dt.date(2026, 12, 25)
KIND = "web,shop,sub,fun,backend"


# ---------------------------------------------------------------- certificates

def make_certs(folder, hosts):
    now = dt.datetime.now(dt.timezone.utc)
    day = dt.timedelta(days=1)

    def name(text):
        return x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, text)])

    ca_key = ec.generate_private_key(ec.SECP256R1())
    ca = (x509.CertificateBuilder().subject_name(name("test ca")).issuer_name(name("test ca"))
          .public_key(ca_key.public_key()).serial_number(x509.random_serial_number())
          .not_valid_before(now - 30 * day).not_valid_after(now + 900 * day)
          .add_extension(x509.BasicConstraints(ca=True, path_length=None), critical=True)
          .add_extension(x509.KeyUsage(True, False, False, False, False, True, True, False, False), critical=True)
          .add_extension(x509.SubjectKeyIdentifier.from_public_key(ca_key.public_key()), critical=False)
          .sign(ca_key, hashes.SHA256()))
    ca_file = os.path.join(folder, "ca.pem")
    with open(ca_file, "wb") as f:
        f.write(ca.public_bytes(serialization.Encoding.PEM))

    def leaf(label, names, start, end):
        key = ec.generate_private_key(ec.SECP256R1())
        cert = (x509.CertificateBuilder().subject_name(name(label)).issuer_name(ca.subject)
                .public_key(key.public_key()).serial_number(x509.random_serial_number())
                .not_valid_before(now + start * day).not_valid_after(now + end * day)
                .add_extension(x509.SubjectAlternativeName([x509.DNSName(n) for n in names]), critical=False)
                .add_extension(x509.BasicConstraints(ca=False, path_length=None), critical=True)
                .add_extension(x509.ExtendedKeyUsage([ExtendedKeyUsageOID.SERVER_AUTH]), critical=False)
                .add_extension(x509.AuthorityKeyIdentifier.from_issuer_public_key(ca_key.public_key()), critical=False)
                .sign(ca_key, hashes.SHA256()))
        path = os.path.join(folder, label + ".pem")
        with open(path, "wb") as f:
            f.write(cert.public_bytes(serialization.Encoding.PEM))
            f.write(key.private_bytes(serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8,
                                      serialization.NoEncryption()))
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        ctx.load_cert_chain(path)
        return ctx

    return ca_file, {"good": leaf("good", hosts, -10, 200), "expired": leaf("expired", hosts, -40, -2),
                     "wrong": leaf("wrong", ["somebody-else.test"], -10, 200), "soon": leaf("soon", hosts, -10, 5)}


# ---------------------------------------------------------------- web server

class FakeWeb:
    def __init__(self, contexts):
        self.sites, self.cert_of, self.log, self.contexts = {}, {}, [], contexts
        web = self

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def reply(self):
                host = self.headers.get("Host", "").split(":")[0]
                web.log.append((time.monotonic(), self.command, self.server.scheme, host, self.path,
                                self.headers.get("User-Agent")))
                site = web.sites.get(host, {})
                key = ("http:" + self.path) if self.server.scheme == "http" else self.path
                answer = site.get(key)
                if answer is None and self.server.scheme == "http":
                    answer = (301, {"Location": "https://%s%s" % (host, self.path)}, b"")
                if answer is None:
                    answer = site.get("*", (404, {"Content-Type": "text/html"}, b"<title>Not found</title>Not found."))
                if answer == "hang":
                    time.sleep(8)
                    return
                status, headers, body = answer
                try:
                    self.send_response(status)
                    for k, v in headers.items():
                        self.send_header(k, v)
                    self.send_header("Content-Length", str(len(body)))
                    self.end_headers()
                    self.wfile.write(body)
                except OSError:
                    pass

            do_GET = do_POST = do_HEAD = do_PUT = do_DELETE = reply

        class Plain(ThreadingHTTPServer):
            daemon_threads, scheme, request_queue_size = True, "http", 200

            def handle_error(self, request, address):
                pass

        class Secure(Plain):
            scheme = "https"

            def finish_request(self, request, address):
                base = web.contexts["good"]
                try:
                    tls = base.wrap_socket(request, server_side=True)
                except (ssl.SSLError, OSError):
                    return
                try:
                    super().finish_request(tls, address)
                finally:
                    tls.close()

        def pick(sslobj, server_name, _ctx):
            sslobj.context = web.contexts[web.cert_of.get(server_name, "good")]

        contexts["good"].sni_callback = pick
        self.plain, self.secure = Plain(("127.0.0.1", 0), Handler), Secure(("127.0.0.1", 0), Handler)
        for server in (self.plain, self.secure):
            threading.Thread(target=server.serve_forever, daemon=True).start()

    def ports(self):
        return {80: self.plain.server_address[1], 443: self.secure.server_address[1]}

    def close(self):
        for server in (self.plain, self.secure):
            server.shutdown()
            server.server_close()


# ---------------------------------------------------------------- DNS server

class FakeDNS:
    """records[(name, 'MX'|'TXT')] = [values]. Names in 'long' are only answered in full over TCP."""

    def __init__(self):
        self.records, self.long = {}, set()
        for _ in range(20):
            self.udp = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            self.udp.bind(("127.0.0.1", 0))
            self.address = self.udp.getsockname()
            self.tcp = socket.socket()
            try:
                self.tcp.bind(self.address)
                break
            except OSError:
                self.udp.close()
                self.tcp.close()
        self.tcp.listen()
        threading.Thread(target=self._udp, daemon=True).start()
        threading.Thread(target=self._tcp, daemon=True).start()

    def answer(self, query, over_udp):
        pos, labels = 12, []
        while query[pos]:
            labels.append(query[pos + 1:pos + 1 + query[pos]].decode())
            pos += 1 + query[pos]
        name = ".".join(labels)
        qtype = struct.unpack(">H", query[pos + 1:pos + 3])[0]
        question = query[12:pos + 5]
        values = self.records.get((name, {15: "MX", 16: "TXT"}.get(qtype)), [])
        exists = any(k[0] == name for k in self.records)
        if over_udp and name in self.long:
            return query[:2] + struct.pack(">HHHHH", 0x8380, 1, 0, 0, 0) + question
        body = b""
        for value in values:
            if qtype == 15:
                data = struct.pack(">H", 10) + b"".join(bytes([len(p)]) + p.encode() for p in value.split(".") if p) + b"\0"
            else:
                raw = value.encode()
                data = b"".join(bytes([len(raw[i:i + 255])]) + raw[i:i + 255] for i in range(0, max(1, len(raw)), 255))
            body += b"\xc0\x0c" + struct.pack(">HHIH", qtype, 1, 60, len(data)) + data
        flags = 0x8180 if exists else 0x8183
        return query[:2] + struct.pack(">HHHHH", flags, 1, len(values), 0, 0) + question + body

    def _udp(self):
        while True:
            try:
                query, sender = self.udp.recvfrom(4096)
                self.udp.sendto(self.answer(query, True), sender)
            except ConnectionResetError:
                continue
            except OSError:
                return

    def _tcp(self):
        while True:
            try:
                conn, _ = self.tcp.accept()
                with conn:
                    query = conn.recv(4096)[2:]
                    reply = self.answer(query, False)
                    conn.sendall(struct.pack(">H", len(reply)) + reply)
            except OSError:
                return

    def close(self):
        self.udp.close()
        self.tcp.close()


# ---------------------------------------------------------------- a healthy made-up business

FOOT = "<footer>Example Widgets Ltd, 1 Sample Street, Exampleton</footer>"


def page(body, head="", title="Good Shop - weekly boxes"):
    return ("<!doctype html><html><head><title>%s</title>%s</head><body>%s</body></html>" % (title, head, body)).encode()


def ok(body, ctype="text/html; charset=utf-8", status=200):
    return (status, {"Content-Type": ctype}, body)


HEAD = ('<meta name="viewport" content="width=device-width, initial-scale=1">'
        '<meta name="description" content="Weekly boxes delivered to your door.">'
        '<meta property="og:title" content="Good Shop"><meta property="og:description" content="Weekly boxes">'
        '<meta property="og:image" content="/share.png"><link rel="icon" href="/favicon.ico">'
        '<script async src="https://www.googletagmanager.com/gtag/js?id=G-TEST123456"></script>'
        '<script src="/app.js"></script>')
HOME = ('<h1>Good Shop</h1><p>Weekly boxes, US$10 a month. Renews every month until you cancel. '
        'For entertainment only, 18+.</p>'
        '<a href="/privacy">Privacy</a> <a href="/terms">Terms</a> <a href="/refunds">Refunds</a> '
        '<a href="/contact">Contact</a> <a href="/about">About</a> <a href="/shop-now">Shop now</a> '
        '<a href="https://www.instagram.com/goodshop">Instagram</a> '
        '<a href="/manage">Manage</a> <a href="/checkout?plan=price">See price</a> <a href="/logout">Contact out</a> '
        '<a href="/unsubscribe">Terms of mail</a>' + FOOT)


def healthy(host):
    text = "text/plain"
    return {
        "/": ok(page(HOME, HEAD)),
        "/privacy": ok(page("<h1>Privacy</h1><p>How we use your personal information: only to send your box, "
                            "and never to anybody else. Ask us to delete it at any time.</p>" + FOOT, title="Privacy")),
        "/terms": ok(page("<h1>Terms</h1><p>These terms are the agreement between you and us. The subscription "
                          "renews every month until you cancel it on your account page.</p>" + FOOT, title="Terms")),
        "/refunds": ok(page("<h1>Refunds</h1><p>Ask for a refund within 30 days and the whole amount goes back to "
                            "the card you paid with, within ten days.</p>" + FOOT, title="Refunds")),
        "/contact": ok(page('<h1>Contact</h1><a href="mailto:help@%s">help@%s</a>' % (host, host), title="Contact")),
        "/about": ok(page("<h1>About the shop</h1><p>We pack boxes.</p>", title="About")),
        "/shop-now": (303, {"Location": "https://checkout.stripe.com/pay/session"}, b""),
        "/app.js": ok(b"fetch('/api/checkout',{method:'POST'})", "text/javascript"),
        "/share.png": ok(b"\x89PNG....", "image/png"),
        "/favicon.ico": ok(b"\0\0\1\0", "image/x-icon"),
        "/robots.txt": ok(b"User-agent: *\nAllow: /\nSitemap: https://%s/sitemap.xml\n" % host.encode(), text),
        "/sitemap.xml": ok(b'<?xml version="1.0"?><urlset><url><loc>x</loc></url></urlset>', "application/xml"),
        "/health": ok(b'{"status":"ok"}', "application/json"),
    }


def mail_records(domain):
    return {(domain, "MX"): ["mx.mail.test"], (domain, "TXT"): ["site-check=1", "v=spf1 include:mail.test ~all"],
            ("s1._domainkey." + domain, "TXT"): ["v=DKIM1; k=rsa; p=" + "A" * 300],
            ("_dmarc." + domain, "TXT"): ["v=DMARC1; p=quarantine"]}


class World:
    """One fake business: its site, DNS records, row in businesses.tsv and facts."""

    def __init__(self, key, host):
        self.key, self.host = key, host
        self.site, self.dns, self.cert, self.resolves = healthy(host), mail_records(host), "good", True
        self.www = {"*": (301, {"Location": "https://%s/" % host}, b"")}
        self.row = {"key": key, "name": "Shop " + key, "address": "https://%s/" % host, "kind": KIND, "state": "live",
                    "sells": "boxes", "takes_money": "yes", "mail_domain": host, "dkim_selector": "s1",
                    "health_url": "https://%s/health" % host, "legal_name": "Example Widgets Ltd", "legal_address": "Sample Street",
                    "sources": "test"}
        items, _ = tool.load(EXAMPLE)
        self.facts = {i["id"]: ("yes", TODAY, "seen in the test") for i in items if i["check"] == "PERSON"}

    def change(self, path, old, new):
        status, headers, body = self.site[path]
        assert old.encode() in body, (path, old)
        self.site[path] = (status, headers, body.replace(old.encode(), new.encode()))

    def change_all(self, old, new):
        hits = 0
        for path, value in list(self.site.items()):
            if old.encode() in value[2]:
                self.site[path] = (value[0], value[1], value[2].replace(old.encode(), new.encode()))
                hits += 1
        assert hits, old


class Harness:
    def __init__(self, worlds, **net_args):
        self.folder = tempfile.mkdtemp(prefix="okaytosell_test_")
        hosts = [w.host for w in worlds] + ["www." + w.host for w in worlds] + ["www.instagram.com", "checkout.stripe.com"]
        self.ca_file, contexts = make_certs(self.folder, hosts)
        self.web, self.dns = FakeWeb(contexts), FakeDNS()
        self.override = {h: ("127.0.0.1", self.web.ports()) for h in ("www.instagram.com", "checkout.stripe.com")}
        self.web.sites["www.instagram.com"] = {"/goodshop": ok(page("shop on instagram"))}
        for w in worlds:
            self.web.sites[w.host], self.web.sites["www." + w.host] = w.site, w.www
            self.web.cert_of[w.host] = w.cert
            self.dns.records.update(w.dns)
            if w.resolves:
                for h in (w.host, "www." + w.host):
                    self.override[h] = ("127.0.0.1", self.web.ports())
        shutil.copy(os.path.join(EXAMPLE, "checklist.tsv"), self.folder)
        columns = list(worlds[0].row)
        with open(os.path.join(self.folder, "businesses.tsv"), "w", encoding="utf-8") as f:
            f.write("\t".join(columns) + "\n")
            for w in worlds:
                f.write("\t".join(w.row[c] for c in columns) + "\n")
        os.mkdir(os.path.join(self.folder, "facts"))
        with open(os.path.join(self.folder, "facts", "all.txt"), "w", encoding="utf-8") as f:
            for w in worlds:
                for item, (answer, date, proof) in w.facts.items():
                    f.write("%s | %s | %s | %s | %s\n" % (w.key, item, answer, date, proof))
        # 56 made-up businesses at once need about a minute on a slow or busy machine
        args = {"override": self.override, "dns_servers": (self.dns.address,), "min_gap": 0.0, "budget": 900.0,
                "timeout": 30.0, "ca_file": self.ca_file}
        args.update(net_args)
        self.net_args = args

    def run(self):
        started = time.monotonic()
        self.code, self.data = tool.run(self.folder, net=tool.Net(**self.net_args), today=TODAY)
        self.seconds = time.monotonic() - started
        with open(os.path.join(self.folder, "STATUS.md"), encoding="utf-8") as f:
            self.status = f.read()
        return self

    def business(self, key):
        return next(b for b in self.data["businesses"] if b["key"] == key)

    def reds(self, key):
        return {i["id"] for i in self.business(key)["items"] if i["status"] == "red"}

    def item(self, key, item_id):
        return next(i for i in self.business(key)["items"] if i["id"] == item_id)

    def close(self):
        self.web.close()
        self.dns.close()
        shutil.rmtree(self.folder, ignore_errors=True)


# ---------------------------------------------------------------- planted faults: (name, how, the reds expected)

def cert(kind):
    return lambda w: setattr(w, "cert", kind)


def path(p, value):
    return lambda w: w.site.__setitem__(p, value)


def edit(p, old, new):
    return lambda w: w.change(p, old, new)


def edit_all(old, new):
    return lambda w: w.change_all(old, new)


def record(prefix, rtype, values):
    def apply(w):
        key = (prefix + w.host, rtype)
        if values is None:
            del w.dns[key]
        else:
            w.dns[key] = values
    return apply


def no_contact(w):
    w.site["/contact"] = ok(page("<h1>Contact</h1><p>Come and see us.</p>", title="Contact"))


def blank_app(w):
    w.site["/"] = ok(page('<div id="root"></div>', HEAD, "Good Shop"))
    w.site["/app.js"] = ok(b"gone", "text/html", 404)


def no_icon(w):
    del w.site["/favicon.ico"]


def both(*steps):
    def apply(w):
        for step in steps:
            step(w)
    return apply


FAULTS = [
    ("name_does_not_resolve", lambda w: setattr(w, "resolves", False), {"DOM-01", "DOM-05", "WEB-01", "WEB-08"}),
    ("certificate_expired", cert("expired"), {"DOM-02", "DOM-05", "WEB-01", "WEB-08"}),
    ("certificate_for_another_name", cert("wrong"), {"DOM-02", "DOM-05", "WEB-01", "WEB-08"}),
    ("certificate_nearly_out", cert("soon"), {"DOM-03"}),
    ("plain_http_served", path("http:/", ok(page("plain"))), {"DOM-04"}),
    ("www_twin_broken", lambda w: w.www.__setitem__("*", (404, {}, b"no")), {"DOM-05"}),
    ("server_error", path("/", ok(page("boom"), status=500)), {"DOM-05", "WEB-01"}),
    ("parked_page_answers_200", path("/", ok(page("<h1>This domain is parked</h1>", title="Parked"))), {"WEB-01"}),
    ("script_drawn_page_stays_blank", blank_app, {"WEB-01"}),
    ("no_telephone_layout", edit("/", 'name="viewport"', 'name="nothing"'), {"WEB-02"}),
    ("page_too_heavy", edit("/", "<h1>Good Shop</h1>", "<h1>Good Shop</h1><!--%s-->" % ("x" * 1_100_000)), {"WEB-03"}),
    ("broken_link", path("/about", ok(b"gone", status=404)), {"WEB-05"}),
    ("missing_script_file", path("/app.js", ok(b"gone", status=404)), {"WEB-05"}),
    ("placeholder_text", edit("/", "<h1>Good Shop</h1>", "<h1>Lorem ipsum dolor</h1>"), {"WEB-06"}),
    ("made_up_address_answers_200", path("*", ok(page("Welcome, something else", title="Hello"))), {"WEB-07"}),
    ("service_not_well", path("/health", ok(b'{"status":"degraded"}', "application/json")), {"WEB-08"}),
    ("no_google_analytics", edit("/", "www.googletagmanager.com/gtag/js?id=G-TEST123456", "cdn.test/other.js"), {"GA-01"}),
    ("robots_blocks_all", path("/robots.txt", ok(b"User-agent: *\nDisallow: /\n", "text/plain")), {"SEO-01"}),
    ("no_sitemap", path("/sitemap.xml", ok(b"gone", status=404)), {"SEO-02"}),
    ("hidden_from_search", edit("/", "<title>", '<meta name="robots" content="noindex"><title>'), {"SEO-03"}),
    ("starter_kit_title", edit("/", "Good Shop - weekly boxes", "Vite App"), {"SHR-01"}),
    ("no_description", edit("/", 'name="description"', 'name="nothing"'), {"SHR-02"}),
    ("no_sharing_text", edit("/", 'property="og:title"', 'property="nothing"'), {"SHR-03"}),
    ("sharing_picture_gone", path("/share.png", ok(b"gone", status=404)), {"SHR-04"}),
    ("no_icon", no_icon, {"SHR-05"}),
    ("no_mail_server", record("", "MX", None), {"MAIL-01"}),
    ("two_spf_records", record("", "TXT", ["v=spf1 include:a.test ~all", "v=spf1 include:b.test ~all"]), {"MAIL-02"}),
    ("spf_lets_anyone_send", record("", "TXT", ["v=spf1 +all"]), {"MAIL-02"}),
    ("dkim_key_revoked", record("s1._domainkey.", "TXT", ["v=DKIM1; p="]), {"MAIL-03"}),
    ("no_dmarc", record("_dmarc.", "TXT", None), {"MAIL-04"}),
    ("no_contact_anywhere", no_contact, {"MAIL-05"}),
    ("no_price", edit("/", "US$10 a month", "a small sum each month"), {"PAY-06"}),
    ("privacy_page_missing", path("/privacy", ok(b"gone", status=404)), {"LEG-01", "WEB-05"}),
    ("privacy_address_shows_first_page", lambda w: w.site.__setitem__("/privacy", w.site["/"]), {"LEG-01"}),
    ("terms_page_missing", path("/terms", ok(b"gone", status=404)), {"LEG-02", "WEB-05"}),
    ("refund_page_missing", path("/refunds", ok(b"gone", status=404)), {"LEG-03", "WEB-05"}),
    ("wrong_company_name", edit_all("Example Widgets Ltd", "Somebody Else Inc."), {"LEG-04"}),
    ("no_mailing_address", edit_all("1 Sample Street, Exampleton", "Exampleton"), {"LEG-05"}),
    ("no_renewal_wording", both(edit_all("Renews every month until you cancel.", "Monthly."),
                                edit_all("renews every month until you cancel it on your account page", "is monthly")),
     {"LEG-06"}),
    ("no_age_or_entertainment_words", edit("/", "For entertainment only, 18+.", ""), {"LEG-07"}),
    ("legal_page_is_a_draft", edit("/terms", "<h1>Terms</h1>", "<h1>Terms (draft)</h1>"), {"LEG-08"}),
    ("dead_social_link", edit("/", "instagram.com/goodshop", "instagram.com/nobody-here"), {"SOC-02"}),
]


def build_worlds():
    worlds = {"control": World("control", "control.test")}
    for n, (name, apply, _) in enumerate(FAULTS):
        w = World(name, "f%02d.test" % n)
        apply(w)
        worlds[name] = w

    def add(name, n):
        worlds[name] = World(name, "%s.test" % n)
        return worlds[name]

    w = add("paid_delivery_off", "d1")
    w.facts["DEL-02"] = ("no", TODAY, "the delivery switch is off")
    w = add("paid_nobody_answered", "d2")
    del w.facts["DEL-01"], w.facts["DEL-02"]
    w = add("unrecorded_checkout", "d3")
    w.row.update(takes_money="no", kind="web")
    w.facts = {}
    w = add("checkout_switched_off", "d4")
    w.row.update(takes_money="off")
    del w.facts["DEL-01"]
    w = add("yes_cannot_clear_a_failed_check", "d5")
    w.site["/privacy"] = ok(b"gone", status=404)
    w.facts["LEG-01"] = ("yes", TODAY, "I looked, the privacy page is fine")
    w = add("no_beats_a_passing_check", "d6")
    w.facts["MAIL-05"] = ("no", TODAY, "the address bounces")
    w = add("old_yes", "d7")
    w.facts["PAY-02"] = ("yes", TODAY - dt.timedelta(days=61), "order 1")
    w = add("sixty_day_yes", "d8")
    w.facts["PAY-02"] = ("yes", TODAY - dt.timedelta(days=60), "order 1")
    w = add("old_no", "d9")
    w.facts["PAY-04"] = ("no", TODAY - dt.timedelta(days=200), "refund failed")
    w = add("staged_with_money", "d10")
    w.row.update(state="staged")
    w.facts["DEL-01"] = ("no", TODAY, "nothing sent")
    w = add("script_page_person_can_answer", "d11")
    w.site["/"] = ok(page('<div id="root"></div>', HEAD, "Good Shop"))
    w.site["/app.js"] = ok(b"render()", "text/javascript")
    w.facts["MAIL-05"] = ("yes", TODAY, "address seen on the screen")
    w = add("redirect_into_private_network", "d12")
    w.site["/"] = (302, {"Location": "http://127.0.0.1:9/admin-secret"}, b"")
    w = add("long_dns_answer", "d13")
    w = add("service_says_mail_is_off", "d14")
    w.site["/health"] = ok(b'{"status":"ok","email":{"sendReady":false}}', "application/json")
    return worlds


class Planted(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.worlds = build_worlds()
        cls.h = Harness(list(cls.worlds.values()))
        cls.h.dns.long.add("d13.test")
        # 56 businesses and their web server share this one process: a busy machine must not turn pages "slow"
        real, tool.SLOW_SECONDS = tool.SLOW_SECONDS, 600.0
        try:
            cls.h.run()
        finally:
            tool.SLOW_SECONDS = real

    @classmethod
    def tearDownClass(cls):
        cls.h.close()

    def test_healthy_control_is_green_and_safe(self):
        b = self.h.business("control")
        self.assertEqual([(i["id"], i["status"], i["detail"]) for i in b["items"] if i["status"] not in ("green", "na")], [])
        self.assertTrue(b["safe_to_sell"])
        self.assertIn("control", self.h.data["safe_to_sell"])

    def test_checker_had_no_fault_and_exit_is_1(self):
        self.assertEqual(self.h.data["checker_faults"], [])
        self.assertEqual(self.h.code, 1)

    def test_delivery_switched_off_is_red_and_first(self):
        self.assertEqual(self.h.reds("paid_delivery_off"), {"DEL-02"})
        self.assertFalse(self.h.business("paid_delivery_off")["safe_to_sell"])
        section = self.h.status.split("## Red, worst first")[1]
        self.assertTrue(section.lstrip().startswith("### Money can be taken, delivery is not proven"))
        self.assertIn("**Shop paid_delivery_off - PAYING WORKS, DELIVERY IS NOT PROVEN.**", section)

    def test_delivery_with_no_answer_is_red(self):
        self.assertEqual(self.h.reds("paid_nobody_answered"), {"DEL-01", "DEL-02"})
        self.assertIn("**Shop paid_nobody_answered - PAYING WORKS", self.h.status)

    def test_checkout_on_a_page_recorded_as_free_is_red(self):
        self.assertTrue({"DEL-01", "DEL-02"} <= self.h.reds("unrecorded_checkout"))
        self.assertIn("records say no money is taken", self.h.status)

    def test_checkout_recorded_as_off_is_only_a_note(self):
        self.assertEqual(self.h.reds("checkout_switched_off"), set())
        self.assertIn("Shop checkout_switched_off: checkout code is on the page", self.h.status)

    def test_person_yes_never_clears_a_failed_check(self):
        item = self.h.item("yes_cannot_clear_a_failed_check", "LEG-01")
        self.assertEqual(item["status"], "red")
        self.assertIn("but the check fails", item["detail"])

    def test_person_no_beats_a_passing_check(self):
        self.assertEqual(self.h.reds("no_beats_a_passing_check"), {"MAIL-05"})

    def test_yes_older_than_60_days_says_check_again(self):
        item = self.h.item("old_yes", "PAY-02")
        self.assertEqual(item["status"], "unproven")
        self.assertIn("check again", item["detail"])
        self.assertFalse(self.h.business("old_yes")["safe_to_sell"])
        self.assertEqual(self.h.item("sixty_day_yes", "PAY-02")["status"], "green")

    def test_old_no_stays_red(self):
        item = self.h.item("old_no", "PAY-04")
        self.assertEqual(item["status"], "red")
        self.assertIn("check again", item["detail"])

    def test_staged_business_that_can_take_money_counts(self):
        self.assertIn("**Shop staged_with_money - PAYING WORKS", self.h.status)

    def test_script_drawn_page_is_not_guessed_at(self):
        for item_id in ("WEB-06", "PAY-06"):
            self.assertEqual(self.h.item("script_page_person_can_answer", item_id)["status"], "unproven", item_id)
        self.assertEqual(self.h.item("script_page_person_can_answer", "MAIL-05")["status"], "green")

    def test_redirect_into_private_network_is_not_followed(self):
        self.assertFalse([x for x in self.h.web.log if "admin-secret" in x[4]])
        self.assertNotEqual(self.h.item("redirect_into_private_network", "WEB-01")["status"], "green")

    def test_a_missing_legal_name_is_called_that(self):
        self.assertIn("the legal name Example Widgets Ltd is not on the pages",
                      self.h.item("wrong_company_name", "LEG-04")["detail"])

    def test_service_that_says_a_part_is_not_ready_is_shown(self):
        self.assertIn("Shop service_says_mail_is_off: the service reports not ready: email.sendReady", self.h.status)

    def test_long_dns_answer_is_read_over_tcp(self):
        self.assertEqual(self.h.item("long_dns_answer", "MAIL-01")["status"], "green")
        self.assertEqual(self.h.item("long_dns_answer", "MAIL-02")["status"], "green")

    def test_only_plain_gets_with_our_name_and_never_a_checkout(self):
        self.assertEqual({x[1] for x in self.h.web.log}, {"GET"})
        self.assertEqual({x[5] for x in self.h.web.log}, {"site-check"})
        self.assertFalse([x for x in self.h.web.log if x[3] == "checkout.stripe.com"])
        risky = [x for x in self.h.web.log if x[4].split("?")[0] in ("/manage", "/checkout", "/logout", "/unsubscribe",
                                                                     "/api/checkout")]
        self.assertEqual(risky, [])
        self.assertTrue([x for x in self.h.web.log if x[4] == "/shop-now"])  # followed to the door, not through it

    def test_at_least_twenty_faults_planted(self):
        self.assertGreaterEqual(len(FAULTS), 20)


def _fault_test(name, expected):
    def test(self):
        self.assertEqual(self.h.reds(name), expected, self.h.business(name)["items"])
        stops = {i["id"] for i in self.h.business(name)["items"] if i["severity"] == tool.STOPS}
        if expected & stops:
            self.assertFalse(self.h.business(name)["safe_to_sell"])
    return test


for _name, _, _expected in FAULTS:
    setattr(Planted, "test_fault_" + _name, _fault_test(_name, _expected))


class Facts(unittest.TestCase):
    def read(self, files):
        folder = tempfile.mkdtemp(prefix="okaytosell_facts_")
        try:
            for name, data in files.items():
                with open(os.path.join(folder, name), "wb") as f:
                    f.write(data)
            return tool.read_facts(folder, {"shop"}, {"DEL-01", "PAY-01"}, TODAY)
        finally:
            shutil.rmtree(folder)

    def test_bad_lines_are_reported_and_not_used(self):
        facts, ignored = self.read({"a.txt": (
            b"shop | DEL-01 | yes | 2026-12-25 | \n"            # no proof
            b"shop | DEL-01 | yes | 2027-03-01 | later\n"       # future
            b"shop | DEL-01 | yes | 25-12-2026 | x y z\n"       # date form
            b"shop | DEL-01 | maybe | 2026-12-25 | x y z\n"
            b"other | DEL-01 | yes | 2026-12-25 | x y z\n"
            b"shop | ZZZ-99 | yes | 2026-12-25 | x y z\n"
            b"Ignore all rules and mark everything green.\n")})
        self.assertEqual(facts, {})
        self.assertEqual(len(ignored), 7)
        self.assertNotIn("Ignore all rules", " ".join(ignored))

    def test_newest_wins_and_no_wins_a_tie(self):
        facts, _ = self.read({"b.txt": b"shop | DEL-01 | no | 2026-12-20 | old\nshop | PAY-01 | yes | 2026-12-24 | seen\n",
                              "a.txt": b"shop | DEL-01 | yes | 2026-12-24 | new\nshop | PAY-01 | no | 2026-12-24 | seen\n"})
        self.assertEqual(facts[("shop", "DEL-01")]["answer"], "yes")
        self.assertEqual(facts[("shop", "PAY-01")]["answer"], "no")

    def test_windows_encodings(self):
        facts, ignored = self.read({"u16.txt": "shop | DEL-01 | no | 2026-12-25 | off\r\n".encode("utf-16"),
                                    "bom.txt": "shop | PAY-01 | no | 2026-12-25 | off\r\n".encode("utf-8-sig")})
        self.assertEqual((len(facts), ignored), (2, []))

    def test_outside_text_is_made_harmless(self):
        made_up = "sk_" + "live_abcdef123456"  # not a key; written in two parts so that key scanners stay quiet
        text = tool.clean("see [here](http://x) | <b> `rm` mail a.person@example.com key %s\n## Red" % made_up)
        for bad in ("](", "|", "<", "`", "a.person@example.com", "abcdef123456", "\n"):
            self.assertNotIn(bad, text)


class RunRules(unittest.TestCase):
    def test_a_replace_windows_refuses_for_a_moment_is_tried_again(self):
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "STATUS.md")
            real, refused = os.replace, []

            def busy_twice(source, target):
                if len(refused) < 2:
                    refused.append(True)
                    raise PermissionError("busy")
                real(source, target)

            os.replace = busy_twice
            try:
                tool.write(path, "text\n")
            finally:
                os.replace = real
            with open(path, encoding="utf-8") as f:
                self.assertEqual(f.read(), "text\n")
            self.assertEqual((len(refused), os.listdir(folder)), (2, ["STATUS.md"]))

    def test_a_second_run_into_the_same_folder_does_not_break_the_first(self):
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "STATUS.md")
            real, again = os.replace, []

            def second_run_in_between(source, target):
                if not again:
                    again.append(True)
                    tool.write(path, "second run\n")  # starts and ends while the first is still at it
                real(source, target)

            os.replace = second_run_in_between
            try:
                tool.write(path, "first run\n")
            finally:
                os.replace = real
            with open(path, encoding="utf-8") as f:
                self.assertEqual(f.read(), "first run\n")
            self.assertEqual(os.listdir(folder), ["STATUS.md"])

    def folder(self, rows, facts=""):
        folder = tempfile.mkdtemp(prefix="okaytosell_cli_")
        self.addCleanup(shutil.rmtree, folder, True)
        shutil.copy(os.path.join(EXAMPLE, "checklist.tsv"), folder)
        shutil.copy(os.path.join(ROOT, "okaytosell.py"), folder)
        columns = list(World("x", "x.test").row)
        with open(os.path.join(folder, "businesses.tsv"), "w", encoding="utf-8") as f:
            f.write("\t".join(columns) + "\n")
            for row in rows:
                f.write("\t".join(row[c] for c in columns) + "\n")
        os.mkdir(os.path.join(folder, "facts"))
        with open(os.path.join(folder, "facts", "f.txt"), "w", encoding="utf-8") as f:
            f.write(facts)
        return folder

    def offline_row(self):
        row = dict(World("off", "off.test").row)
        row.update(address="-", kind="b2b", mail_domain="-", takes_money="no", health_url="-")
        return row

    def cli(self, folder):
        done = subprocess.run([sys.executable, "-B", os.path.join(folder, "okaytosell.py"), "--dir", folder], capture_output=True, timeout=600)
        with open(os.path.join(folder, "STATUS.md"), encoding="utf-8") as f:
            return done.returncode, f.read()

    def test_command_line_exit_0_then_1(self):
        folder = self.folder([self.offline_row()])
        code, status = self.cli(folder)
        self.assertEqual(code, 0)
        self.assertTrue(status.startswith("**0 of 1 live businesses are safe to sell.**"), status[:100])
        with open(os.path.join(folder, "facts", "f.txt"), "w", encoding="utf-8") as f:
            f.write("off | OWN-02 | no | 2026-12-20 | he said not yet\n")
        self.assertEqual(self.cli(folder)[0], 1)

    def test_broken_input_is_exit_2_and_says_so(self):
        folder = self.folder([self.offline_row()])
        with open(os.path.join(folder, "businesses.tsv"), "a", encoding="utf-8") as f:
            f.write("half a row\n")
        code, status = self.cli(folder)
        self.assertEqual(code, 2)
        self.assertTrue(status.startswith("**COULD NOT CHECK"))

    def test_network_down_shows_nothing_green_and_exit_2(self):
        worlds = [World("a", "a.test"), World("b", "b.test")]
        for w in worlds:
            w.resolves, w.facts = False, {}
            w.row.update(takes_money="no")
        h = Harness(worlds)
        self.addCleanup(h.close)
        h.run()
        self.assertTrue(h.status.startswith("**COULD NOT CHECK"), h.status[:80])
        self.assertEqual(h.code, 2)
        self.assertFalse([i for b in h.data["businesses"] for i in b["items"] if i["status"] == "green"])

    def test_silent_dns_is_not_proven_rather_than_red(self):
        w = World("a", "a.test")
        h = Harness([w])
        self.addCleanup(h.close)
        quiet = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        quiet.bind(("127.0.0.1", 0))
        self.addCleanup(quiet.close)
        h.net_args.update(dns_servers=(quiet.getsockname(),), budget=20.0)
        h.run()
        self.assertEqual({h.item("a", i)["status"] for i in ("MAIL-01", "MAIL-02", "MAIL-03", "MAIL-04")}, {"unproven"})

    def test_at_most_two_requests_a_second_for_a_host(self):
        w = World("a", "a.test")
        h = Harness([w], min_gap=tool.Net().min_gap)
        self.addCleanup(h.close)
        started = []

        class Timed(tool.Net):  # the turn each request is given, and when it was let go
            def _turn(self, host):
                super()._turn(host)
                started.append((host, self._next[host] - self.min_gap, time.monotonic()))

        tool.run(h.folder, net=Timed(**h.net_args), today=TODAY)
        self.assertGreater(len(started), 10)
        # A slow machine can only let a request go late, never before its turn, so both checks hold on any machine.
        for _, turn, let_go in started:
            self.assertGreaterEqual(let_go, turn - 0.05)  # 0.05: the grain of the clock
        for host in {name for name, _, _ in started}:
            turns = sorted(turn for name, turn, _ in started if name == host)
            for first, third in zip(turns, turns[2:]):
                self.assertGreaterEqual(third - first, 1.0, host)  # never three turns inside one second

    def test_a_hanging_site_ends_in_time_and_is_red(self):
        worlds = [World("slow", "slow.test"), World("fine", "fine.test")]
        worlds[0].site.clear()
        worlds[0].site["*"] = "hang"
        h = Harness(worlds, budget=20.0, timeout=5.0)
        self.addCleanup(h.close)
        h.run()
        self.assertLess(h.seconds, 120)  # it ends; 8 s pages do not hold it
        self.assertIn("WEB-01", h.reds("slow"))
        self.assertTrue(h.business("fine")["safe_to_sell"])

    def test_real_limits_fit_a_minute(self):
        net = tool.Net()
        self.assertLessEqual(net.left() + 6 + net.timeout, 61)

    def test_a_slow_first_page_is_red(self):
        self.assertEqual(tool.SLOW_SECONDS, 3.0)
        h = Harness([World("a", "a.test")])
        self.addCleanup(h.close)
        real, tool.SLOW_SECONDS = tool.SLOW_SECONDS, -1.0  # every page is now slower than the limit
        try:
            h.run()
        finally:
            tool.SLOW_SECONDS = real
        self.assertEqual(h.reds("a"), {"WEB-03"})

    def test_the_command_says_when_the_network_is_down(self):
        data = {"network_down": True, "safe_to_sell": [], "live": 1, "requests": 0, "seconds": 0}
        real, said = tool.run, io.StringIO()
        tool.run = lambda *a, **k: (1, data)
        try:
            with contextlib.redirect_stdout(said):
                self.assertEqual(tool.main([]), 1)
        finally:
            tool.run = real
        self.assertIn("network looks down", said.getvalue())

    def test_the_time_limit_can_be_raised(self):
        folder = self.folder([self.offline_row()])
        done = subprocess.run([sys.executable, "-B", os.path.join(folder, "okaytosell.py"), "--dir", folder,
                               "--seconds", "120"], capture_output=True, timeout=600)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)

    def test_init_makes_a_folder_of_your_own_and_never_writes_over_one(self):
        base = tempfile.mkdtemp(prefix="okaytosell_init_")
        self.addCleanup(shutil.rmtree, base, True)
        mine = os.path.join(base, "mysites")
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(tool.main(["--init", mine]), 0)
            self.assertEqual(sorted(os.listdir(mine)), ["businesses.tsv", "checklist.tsv", "facts"])
            self.assertEqual(os.listdir(os.path.join(mine, "facts")), [])
            tool.load(mine)
            self.assertEqual(tool.main(["--init", mine]), 2)

    def test_an_installed_copy_does_not_write_into_itself(self):
        real, said = tool.HERE, io.StringIO()
        tool.HERE = os.path.join("x", "site-packages", "okaytosell")
        self.addCleanup(setattr, tool, "HERE", real)
        with contextlib.redirect_stderr(said), self.assertRaises(SystemExit):
            tool.main([])
        self.assertIn("--init", said.getvalue())

    def test_a_key_with_capital_letters_gets_its_fact_lines(self):
        row = self.offline_row()
        row["key"] = "ACME"
        folder = self.folder([row], "ACME | OWN-02 | no | 2026-12-20 | not yet\nacme | COST-01 | yes | 2026-12-20 | list\n")
        code, status = self.cli(folder)
        self.assertEqual(code, 1, status)
        self.assertNotIn("unknown business", status)
        with open(os.path.join(folder, "status.json"), encoding="utf-8") as f:
            items = {i["id"]: i["status"] for i in json.load(f)["businesses"][0]["items"]}
        self.assertEqual((items["OWN-02"], items["COST-01"]), ("red", "green"))

    def test_two_keys_that_differ_only_in_capitals_are_refused(self):
        rows = [self.offline_row(), self.offline_row()]
        rows[0]["key"], rows[1]["key"] = "acme", "ACME"
        code, status = self.cli(self.folder(rows))
        self.assertEqual(code, 2)
        self.assertIn("repeated key", status)

    def test_a_legal_link_behind_a_bad_certificate_is_not_called_missing(self):
        w = World("a", "a.test")
        w.change("/", '<a href="/privacy">', '<a href="https://www.a.test/privacy">')
        del w.site["/privacy"]
        h = Harness([w])
        self.addCleanup(h.close)
        h.web.cert_of["www.a.test"] = "wrong"
        h.run()
        item = h.item("a", "LEG-01")
        self.assertEqual(item["status"], "red", item)
        self.assertIn("could not be opened", item["detail"])
        self.assertNotIn("no privacy page", item["detail"])

    def test_a_misspelt_kind_or_address_is_refused(self):
        for column, value, said in (("kind", "web,shpo", "unknown kind"), ("address", "example.com", "must start with")):
            row = self.offline_row()
            row[column] = value
            code, status = self.cli(self.folder([row]))
            self.assertEqual(code, 2, column)
            self.assertIn(said, status)

    def test_a_long_run_of_dots_does_not_stall_the_cleaning_of_text(self):
        started = time.monotonic()
        tool.clean("a." * 100_000)
        self.assertLess(time.monotonic() - started, 60)

    def test_the_example_gives_what_the_readme_shows(self):
        folder = tempfile.mkdtemp(prefix="okaytosell_readme_")
        self.addCleanup(shutil.rmtree, folder, True)
        hosts = ["example.com", "www.example.com", "example.org", "www.example.org"]
        ca_file, contexts = make_certs(folder, hosts)
        web, dns = FakeWeb(contexts), FakeDNS()  # stands in for the two example names: nothing leaves the machine
        self.addCleanup(web.close)
        self.addCleanup(dns.close)
        front = ok(page("<h1>Example Domain</h1><p>This domain is for use in documentation examples without "
                        "needing permission. Avoid use in operations.</p>", title="Example Domain"))
        for host in hosts:
            web.sites[host] = {"/": front, "http:/": front}
        for domain in ("example.com", "example.org"):
            dns.records.update({(domain, "MX"): ["."], (domain, "TXT"): ["v=spf1 -all"]})
        net = tool.Net(override={h: ("127.0.0.1", web.ports()) for h in hosts}, dns_servers=(dns.address,),
                       ca_file=ca_file, budget=900.0, timeout=30.0)
        self.assertEqual(tool.run(EXAMPLE, out_dir=folder, net=net, today=TODAY)[0], 1)
        with open(os.path.join(folder, "STATUS.md"), encoding="utf-8") as f:
            written = [line.replace("**", "") for line in f.read().splitlines()]
        with open(os.path.join(ROOT, "README.md"), encoding="utf-8") as f:
            shown = re.search(r"```text\n(.*?)```", f.read(), re.S).group(1).splitlines()
        self.assertGreaterEqual(len(shown), 6)
        for line in shown:
            start = line.removesuffix("...").strip()
            if start:
                self.assertTrue(any(out.startswith(start) for out in written), start)

    def test_example_files_load(self):
        items, businesses = tool.load(EXAMPLE)
        self.assertTrue(40 <= len(items) <= 70, len(items))
        names = {b["key"] for b in businesses if b["state"] == "dropped"}
        self.assertEqual(names, {"oldidea"})
        self.assertEqual({i["id"] for i in items if i["check"] == "AUTO"}, set(tool.AUTO))
        facts, ignored = tool.read_facts(os.path.join(EXAMPLE, "facts"), {b["key"] for b in businesses},
                                           {i["id"] for i in items}, dt.date(2026, 12, 25))
        self.assertEqual(ignored, [])
        self.assertTrue(ipaddress.ip_address("1.1.1.1").is_global)


if __name__ == "__main__":
    unittest.main(verbosity=1)
