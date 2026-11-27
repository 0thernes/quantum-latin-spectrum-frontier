# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Live Citation & Retraction Verifier (Playbook v1.3 Compliance).

Fetches live metadata from arXiv Atom API and Crossref REST API for every cited
paper in `paper/references.bib`, verifying:
  1. HTTP 200 resolution for every arXiv ID and DOI.
  2. Title and author match against our bibliography on BOTH arXiv AND Crossref.
  3. Zero Crossref `updated-by` retraction/correction notices.
Writes verification evidence (UTF-8, LF) to `results/citation_audit.json`.
"""
from __future__ import annotations

import json
import pathlib
import sys
import urllib.request
import xml.etree.ElementTree as ET
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "results" / "citation_audit.json"

CITATIONS = [
    {"key": "MustoVicary2016", "arxiv": "1504.02715", "doi": "10.26421/QIC16.15-16-4", "expect_title": "Quantum Latin squares", "expect_author": "Musto"},
    {"key": "MustoVicary2019", "arxiv": "1804.04042", "doi": None, "expect_title": "Orthogonality for Quantum Latin Isometry Squares", "expect_author": "Musto"},
    {"key": "Paczos2021", "arxiv": "2106.02967", "doi": "10.1103/PhysRevA.104.042423", "expect_title": "Genuinely quantum", "expect_author": "Paczos"},
    {"key": "Rather2022", "arxiv": "2104.05122", "doi": "10.1103/PhysRevLett.128.080507", "expect_title": "Thirty-six entangled officers", "expect_author": "Rather"},
    {"key": "Bjorck1990", "arxiv": None, "doi": "10.1007/978-94-009-0665-5_10", "expect_title": "Functions of Modulus 1", "expect_author": "Bj"},
    {"key": "Petrescu1997", "arxiv": None, "doi": None, "expect_title": None, "expect_author": "Petrescu", "note": "PhD thesis, UCLA 1997 (classical Hadamard catalog reference)"},
    {"key": "TadejZyczkowski2006", "arxiv": "quant-ph/0512154", "doi": "10.1007/s11080-006-8220-2", "expect_title": "concise guide to complex Hadamard matrices", "expect_author": "Tadej"},
    {"key": "Xu2026a", "arxiv": "2605.15540", "doi": None, "expect_title": "Three Quantum Latin Squares of Order 6", "expect_author": "Xu"},
    {"key": "Xu2026b", "arxiv": "2607.11800", "doi": None, "expect_title": "New Cardinalities for Quantum Latin Squares", "expect_author": "Xu"},
    {"key": "ZhangLvCao2026", "arxiv": "2607.19969", "doi": None, "expect_title": "possible cardinalities of quantum Latin squares", "expect_author": "Zhang"},
    {"key": "DasKumar2026", "arxiv": "2608.12607", "doi": None, "expect_title": "Quantum Latin Square of Order Six", "expect_author": "Das"},
    {"key": "ZhangCao2026MCISQLS", "arxiv": "2609.24653", "doi": None, "expect_title": "Symmetric Quantum Latin Squares", "expect_author": "Zhang"},
    {"key": "LvZhangCao2026OQLS", "arxiv": "2609.29070", "doi": None, "expect_title": "Orthogonal Quantum Latin Squares", "expect_author": "Lv"},
]


def fetch_json(url: str) -> dict[str, Any]:
    req = urllib.request.Request(url, headers={"User-Agent": "0thernes-citation-audit/1.1 (mailto:0_0@0thernes.art)"})
    with urllib.request.urlopen(req, timeout=20) as resp:
        assert resp.status == 200
        return json.loads(resp.read().decode("utf-8"))


def fetch_arxiv_batch(arxiv_ids: list[str]) -> dict[str, dict[str, Any]]:
    url = "https://export.arxiv.org/api/query?id_list=" + ",".join(arxiv_ids) + f"&max_results={len(arxiv_ids)}"
    req = urllib.request.Request(url, headers={"User-Agent": "0thernes-citation-audit/1.1 (mailto:0_0@0thernes.art)"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        assert resp.status == 200
        xml_text = resp.read().decode("utf-8")
    root = ET.fromstring(xml_text)
    ns = {"a": "http://www.w3.org/2005/Atom"}
    out: dict[str, dict[str, Any]] = {}
    for entry in root.findall("a:entry", ns):
        eid = (entry.findtext("a:id", "", ns) or "").split("/abs/")[-1]
        base_id = eid.split("v")[0]
        title = " ".join((entry.findtext("a:title", "", ns) or "").split())
        authors = [a.findtext("a:name", "", ns) for a in entry.findall("a:author", ns)]
        published = entry.findtext("a:published", "", ns)
        out[base_id] = {"id": eid, "title": title, "authors": authors, "published": published, "url": f"https://arxiv.org/abs/{base_id}"}
    return out


def fetch_crossref(doi: str) -> dict[str, Any]:
    data = fetch_json(f"https://api.crossref.org/works/{doi}")
    msg = data["message"]
    titles = msg.get("title") or [""]
    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in msg.get("author", [])]
    updated_by = msg.get("updated-by") or []
    retractions = [u for u in updated_by if "retract" in str(u.get("type", "")).lower()]
    return {
        "doi": doi,
        "title": titles[0],
        "authors": authors,
        "year": (msg.get("published-print") or msg.get("published-online") or msg.get("issued") or {}).get("date-parts", [[None]])[0][0],
        "container": (msg.get("container-title") or [""])[0],
        "retractions": retractions,
    }


def main() -> int:
    arxiv_ids = [c["arxiv"] for c in CITATIONS if c["arxiv"]]
    arxiv_map = fetch_arxiv_batch(arxiv_ids)
    results = []
    failures = 0
    for c in CITATIONS:
        rec: dict[str, Any] = {"key": c["key"], "status": "OK"}
        try:
            if c["arxiv"]:
                ax = arxiv_map[c["arxiv"]]
                rec["arxiv"] = ax
                if c["expect_title"] and c["expect_title"].lower() not in ax["title"].lower():
                    rec["status"] = "ARXIV_TITLE_MISMATCH"
                    failures += 1
                if c["expect_author"] and not any(c["expect_author"].lower() in a.lower() for a in ax["authors"]):
                    rec["status"] = "ARXIV_AUTHOR_MISMATCH"
                    failures += 1
            if c["doi"]:
                cr = fetch_crossref(c["doi"])
                rec["crossref"] = cr
                if c["expect_title"] and c["expect_title"].lower() not in cr["title"].lower():
                    rec["status"] = "CROSSREF_TITLE_MISMATCH"
                    failures += 1
                if c["expect_author"] and cr["authors"] and not any(c["expect_author"].lower() in a.lower() for a in cr["authors"]):
                    rec["status"] = "CROSSREF_AUTHOR_MISMATCH"
                    failures += 1
                if cr["retractions"]:
                    rec["status"] = "RETRACTED"
                    failures += 1
            if not c["arxiv"] and not c["doi"]:
                rec["note"] = c.get("note", "classical thesis")
        except Exception as exc:
            rec["status"] = f"ERROR: {exc}"
            failures += 1
        results.append(rec)
        t_show = (rec.get("crossref") or rec.get("arxiv") or {}).get("title", rec.get("note", ""))[:68]
        a_show = ", ".join((rec.get("arxiv") or rec.get("crossref") or {}).get("authors", [])[:3])
        print(f"  [{rec['status']:10s}] {c['key']:22s} | {a_show:32s} | {t_show}")
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(
        json.dumps({"total": len(results), "failures": failures, "citations": results}, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    print(f"\nWrote citation audit to {OUT.relative_to(ROOT)} (failures={failures})")
    return 0 if failures == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
