#!/usr/bin/env python3
"""Score audit_dataset.py out.jsonl files for datasets/leeky_v2/adapted/
following the v2 README scoring rules:
  - Per-panel, per-family, and family-equal-weighted exact-hit rates
  - Separate dev / val (aggregate-only!) / regression split reporting
  - Proved / refuted / unknown / error / timeout / strict-decrease / geomean quality
"""

from __future__ import annotations

import collections
import json
import math
from pathlib import Path
import sys


REPO_ROOT = Path(__file__).resolve().parent.parent
ADAPTED_ROOT = REPO_ROOT / "datasets" / "leeky_v2" / "adapted"


def load_meta(needed_sources: set[Path] | None = None) -> dict[str, dict]:
    meta: dict[str, dict] = {}
    paths: list[Path] = []
    if needed_sources:
        paths = [p for p in needed_sources if p.is_file() and p.suffix == ".json"]
    if not paths:
        paths = [p for p in ADAPTED_ROOT.rglob("*.json") if p.name != "manifest.json"]
    for path in paths:
        if path.name == "manifest.json":
            continue
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except Exception:
            continue
        if isinstance(data, dict) and "leeky_id" in data:
            meta[str(path)] = data
            meta[path.stem] = data
            meta[data["leeky_id"]] = data
            if "target" in data:
                meta[data["target"]] = data
    return meta


def geomean(values: list[float]) -> float:
    if not values:
        return 0.0
    return math.exp(sum(math.log(max(v, 1e-9)) for v in values) / len(values))


def summarize_group(rows: list[dict]) -> dict:
    total = len(rows)
    proved = [r for r in rows if r.get("verdict") in ("proved", "proved_compositional")]
    refuted = sum(1 for r in rows if r.get("verdict") == "refuted")
    unknown = sum(1 for r in rows if r.get("verdict") == "unknown")
    errors = sum(1 for r in rows if r.get("verdict") == "error")
    timeouts = sum(1 for r in rows if r.get("verdict") == "timeout")
    strict = 0
    exact = 0
    ratios: list[float] = []
    for r in proved:
        costs = r.get("costs") or {}
        in_c = (costs.get("input") or {}).get("legacy")
        out_c = (costs.get("output") or {}).get("legacy")
        gt_c = (costs.get("ground_truth") or {}).get("legacy")
        if in_c is not None and out_c is not None and out_c < in_c:
            strict += 1
        if gt_c is not None and out_c is not None:
            if out_c <= gt_c:
                exact += 1
            ratios.append(out_c / max(1, gt_c))
    return {
        "total": total,
        "proved": len(proved),
        "refuted": refuted,
        "unknown": unknown,
        "error": errors,
        "timeout": timeouts,
        "strict": strict,
        "exact": exact,
        "exact_pct": (100.0 * exact / total) if total else 0.0,
        "geomean": geomean(ratios),
    }


def main() -> int:
    if len(sys.argv) < 2:
        print("usage: score_leeky_v2.py <out.jsonl> [<out2.jsonl> ...]", file=sys.stderr)
        return 1
    raw_rows: list[dict] = []
    needed_sources: set[Path] = set()
    for arg in sys.argv[1:]:
        for line in Path(arg).read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            raw_rows.append(r)
            src = r.get("source", "")
            if src:
                needed_sources.add(Path(src))
    meta = load_meta(needed_sources)
    missing = any(
        not (meta.get(r.get("source", "")) or meta.get(Path(r.get("source", "")).stem) or meta.get(r.get("id", "").split("/")[-1]))
        for r in raw_rows
    )
    if missing:
        meta = load_meta(None)
    rows: list[tuple[dict, dict]] = []
    for r in raw_rows:
        src = r.get("source", "")
        stem = Path(src).stem or r.get("id", "").split("/")[-1]
        m = meta.get(src) or meta.get(stem) or meta.get(r.get("id", "")) or {}
        rows.append((r, m))

    by_panel: dict[str, list[dict]] = collections.defaultdict(list)
    by_family: dict[tuple[str, str], list[dict]] = collections.defaultdict(list)
    by_split: dict[tuple[str, str], list[dict]] = collections.defaultdict(list)

    for r, m in rows:
        track = m.get("track", "?")
        panel = m.get("panel", "?")
        family = m.get("family", "?")
        split = m.get("split", "?")
        by_panel[f"{track}/{panel}"].append(r)
        by_family[(f"{track}/{panel}", family)].append(r)
        by_split[(track, split)].append(r)

    print("=== BY PANEL ===")
    for pkey in sorted(by_panel):
        s = summarize_group(by_panel[pkey])
        fams = [summarize_group(frows)["exact_pct"] for (pk, _), frows in by_family.items() if pk == pkey]
        fam_eq = sum(fams) / len(fams) if fams else 0.0
        print(
            f"  {pkey:38s} proved={s['proved']:3d}/{s['total']:3d} ref={s['refuted']} "
            f"U/E/T={s['unknown']}/{s['error']}/{s['timeout']} strict={s['strict']:3d} "
            f"exact={s['exact']:3d}/{s['total']:3d} ({s['exact_pct']:5.1f}%, fam-eq={fam_eq:5.1f}%) "
            f"gm={s['geomean']:.4f}x"
        )

    print("\n=== BY SPLIT (val is aggregate-only!) ===")
    for (track, split) in sorted(by_split):
        s = summarize_group(by_split[(track, split)])
        print(
            f"  {track:5s}/{split:10s} proved={s['proved']:3d}/{s['total']:3d} ref={s['refuted']} "
            f"U/E/T={s['unknown']}/{s['error']}/{s['timeout']} strict={s['strict']:3d} "
            f"exact={s['exact']:3d}/{s['total']:3d} ({s['exact_pct']:5.1f}%) gm={s['geomean']:.4f}x"
        )

    print("\n=== BY FAMILY (sorted by exact_pct ascending, then geomean descending) ===")
    fam_rows = []
    for (pkey, fam), frows in by_family.items():
        s = summarize_group(frows)
        fam_rows.append((s["exact_pct"], -s["geomean"], pkey, fam, s))
    fam_rows.sort()
    for _, _, pkey, fam, s in fam_rows:
        print(
            f"  {pkey.split('/')[1]:25s} {fam:38s} "
            f"proved={s['proved']:2d}/{s['total']:2d} ref={s['refuted']} "
            f"U/E/T={s['unknown']}/{s['error']}/{s['timeout']} "
            f"exact={s['exact']:2d}/{s['total']:2d} ({s['exact_pct']:5.1f}%) gm={s['geomean']:.3f}x"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
