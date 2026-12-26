# okaytosell

What it does: checks which of your businesses is safe to send a buyer to today, on one page, worst first.

For whom: someone who runs several small sites, shops or subscriptions.

okaytosell looks from outside at what a
machine can see (web name, certificate, pages, legal pages, contact, mail records) and keeps a list of what only
a person can show (a real test order, a refund, delivery switched on). What nobody has shown does not count
as a pass.

One Python file, one checklist, no packages. Linux and Windows.

The top of the page for the made-up example that comes with it:

```text
0 of 1 live businesses are safe to sell. 1 can take money now (Example Widgets (made up)); 1 of them cannot show delivery.

## Red, worst first

### Money can be taken, delivery is not proven
- Example Widgets (made up) - PAYING WORKS, DELIVERY IS NOT PROVEN. one real delivery: nobody has answered yet; delivery switched on: answered NO ...

### Stops selling - takes money now
- Example Widgets (made up) - Privacy page: no privacy page: tried the page's links and /privacy, /privacy-policy. ...
- Example Widgets (made up) - Can receive mail: example.com cannot receive mail (no MX). ...
```

## Try it

Get this folder, open a terminal in it, and run (on Windows type `py` instead of `python3`):

    python3 okaytosell.py

It sends read-only requests to example.com and example.org, asks 1.1.1.1 and 8.8.8.8 for their mail records,
and writes `example/STATUS.md` (and `example/status.json`). It ends with exit code 1, because the made-up shop
has red lines.

## Your own businesses

1. Run `python3 okaytosell.py --init mysites`. It makes the folder with the checklist, the example rows and an
   empty `facts` folder, and never writes over a folder that is there.
2. Edit `mysites/businesses.tsv`, one row a business, in place of the example rows. The columns are separated by
   **tabs**.
3. Run `python3 okaytosell.py --dir mysites` and read `mysites/STATUS.md`.

| column | what to write |
|---|---|
| key | a short name of your own, used in the fact lines |
| name | the name shown on the page |
| address | `https://...`, or `-` if there is no site |
| kind | one or more of `web shop sub app b2b fun media backend`, with commas; it decides which lines apply |
| state | `live`, `staged`, `parked` or `dropped` |
| takes_money | `yes`, `no`, or `off` (a checkout is on the page but switched off) |
| mail_domain | the domain your mail uses, or `-` |
| dkim_selector | your mail sender's DKIM selector, or `-` |
| health_url | an address that answers for the service behind the page, or `-` |
| legal_name, legal_address | text that must appear on your pages, or `-` |
| sells, sources | notes for yourself; not read |

A person's answer is one line in a `.txt` file in `mysites/facts/`:

    business key | item id | yes or no | YYYY-MM-DD | proof

The item ids and their questions are in `checklist.tsv`. Capitals in the key and the item id do not matter. A "yes" never clears a failed check, and a "yes" older
than 60 days must be checked again.

Exit code: 0 nothing that stops selling is red, 1 something is, 2 it could not check. 0 does not mean safe to
sell: lines nobody has answered are not red. Read the first line of the page.

## What it does NOT do

- It never signs in, sends a form, or opens a checkout. It does not test payment.
- It is not legal advice: it sees that a privacy page exists, not that it is right.
- It does not run a browser, so what a script draws is left for a person to look at.
- It does not check addresses inside a private network, and it does not use a proxy.
- A whole run has 48 seconds. What it did not reach is marked as not checked; `--seconds 120` gives it longer.
- The word checks are English.

It is meant for sites you run yourself. It starts at most two requests a second to each host, under the name
`site-check`.

## Others like this (read on their front pages, December 2026)

site-launch-check (MIT: automated checks, one address a run), pageprobe (MIT: automated audit of many
addresses), flightcheck (GPL-3.0: crawl audit). None of those pages describes answers from people that expire,
or one page across businesses.

## Tests

    python3 tests/test_okaytosell.py

The tests need the `cryptography` package (Apache-2.0 or BSD) to make test certificates; it is not included.
They use only this machine. Tried with Python 3.12 and 3.13 on Windows and 3.12 on Ubuntu. No third-party code
is included. Licence: MIT.
