#!/usr/bin/env python3
"""Convert datasets/leeky_v2/ (Schema-1 core.jsonl + Schema-2 typed.jsonl + panels.json)
into audit_dataset.py-compatible JSON directories under datasets/leeky_v2/adapted/,
with family labels, deterministic 80/20 dev/val split tags, and optional overlap audit.

Outputs (all under datasets/leeky_v2/adapted/, git-excluded):
  - core_64/<panel>/<id>_w64.json          : 660 uniform 64-bit cases grouped by panel
  - typed_64/<panel>/<id>_w64.json         : 208 typed 64-bit cases grouped by panel
  - cross_width/core/w<W>/<id>_w<W>.json   : non-64-bit core cases (w=2,8,16,32,128)
  - cross_width/typed/w<W>/<id>_w<W>.json  : non-64-bit typed cases (w=8,16,32,128)
  - manifest.json                          : exact counts, panel/family maps, overlap audit
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
from typing import Any


REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_IN = REPO_ROOT / "datasets" / "leeky_v2"
DEFAULT_OUT = DEFAULT_IN / "adapted"

WS_AND_WIDTH = re.compile(r"\s+|<\d+>")
RESERVED_IDENTS = {"rol", "ror", "uext", "sext", "restrict"}
SIMPLE_IDENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")

SCHEMA2_BINOPS = {
    "add": "+",
    "sub": "-",
    "mul": "*",
    "and": "&",
    "or": "|",
    "xor": "^",
    "shl": "<<",
    "lshr": ">>",
    "ashr": ">>s",
    "rotl": "rol",
    "rotr": "ror",
    "concat": "++",
    "eq": "==",
    "ult": "<u",
    "slt": "<s",
    "udiv": "/",
    "urem": "%",
    "sdiv": "/s",
    "srem": "%s",
}


def normalize_expr(expr: str) -> str:
    return WS_AND_WIDTH.sub("", expr)


def format_var(name: str, width: int) -> str:
    if SIMPLE_IDENT.match(name) and name not in RESERVED_IDENTS:
        return f"{name}<{width}>"
    escaped = name.replace("\\", "\\\\").replace('"', '\\"')
    return f'"{escaped}"<{width}>'


def schema2_to_sexpr(node: Any) -> str:
    """Convert a Schema-2 JSON bitvector AST node [op, width, ...] to String_to_sexpr syntax."""
    if not isinstance(node, list) or len(node) < 3:
        raise ValueError(f"Invalid Schema-2 AST node: {node!r}")
    op = node[0]
    width = int(node[1])
    if op == "var":
        return format_var(str(node[2]), width)
    if op == "const":
        val = int(node[2])
        if val < 0:
            val &= (1 << width) - 1
        return f"0x{val:x}<{width}>"
    if op == "not":
        return f"(~ {schema2_to_sexpr(node[2])})"
    if op == "zext":
        child = node[2]
        child_w = int(child[1])
        delta = width - child_w
        if delta < 0:
            raise ValueError(f"zext narrowing {child_w} -> {width}")
        inner = schema2_to_sexpr(child)
        return inner if delta == 0 else f"(uext({delta}) {inner})"
    if op == "sext":
        child = node[2]
        child_w = int(child[1])
        delta = width - child_w
        if delta < 0:
            raise ValueError(f"sext narrowing {child_w} -> {width}")
        inner = schema2_to_sexpr(child)
        return inner if delta == 0 else f"(sext({delta}) {inner})"
    if op == "extract":
        child = node[2]
        lo = int(node[3])
        hi = lo + width - 1
        return f"(restrict({lo},{hi}) {schema2_to_sexpr(child)})"
    if op == "ite":
        c = schema2_to_sexpr(node[2])
        t = schema2_to_sexpr(node[3])
        e = schema2_to_sexpr(node[4])
        return f"({c} ? {t} : {e})"
    if op in SCHEMA2_BINOPS:
        sym = SCHEMA2_BINOPS[op]
        left = schema2_to_sexpr(node[2])
        right = schema2_to_sexpr(node[3])
        return f"({left} {sym} {right})"
    raise ValueError(f"Unsupported Schema-2 op: {op!r}")


def deterministic_split(case_id: str) -> str:
    """Reserve a deterministic 20% validation fold per case ID for local anti-overfitting checks."""
    h = int(hashlib.sha256(case_id.encode("utf-8")).hexdigest()[:8], 16)
    return "val" if (h % 5 == 0) else "dev"


def collect_existing_corpus_exprs(datasets_root: Path, skip_dir: Path) -> tuple[set[str], int]:
    inputs: set[str] = set()
    files_scanned = 0
    skip_resolved = skip_dir.resolve()
    for path in sorted(datasets_root.rglob("*")):
        if not path.is_file():
            continue
        resolved = path.resolve()
        if skip_resolved == resolved or skip_resolved in resolved.parents:
            continue
        if path.stat().st_size > 20_000_000:
            continue
        suffix = path.suffix.lower()
        if suffix == ".json":
            try:
                data = json.loads(path.read_text(encoding="utf-8"))
            except Exception:
                continue
            if isinstance(data, dict):
                files_scanned += 1
                obf = data.get("obf_expr") or data.get("input") or data.get("expression")
                if isinstance(obf, str):
                    inputs.add(normalize_expr(obf))
        elif suffix == ".jsonl":
            try:
                text = path.read_text(encoding="utf-8", errors="ignore")
            except Exception:
                continue
            files_scanned += 1
            for line in text.splitlines():
                if not line.strip():
                    continue
                try:
                    row = json.loads(line)
                except Exception:
                    continue
                obf = row.get("input") or row.get("obf_expr")
                if isinstance(obf, str):
                    inputs.add(normalize_expr(obf))
        elif suffix in (".csv", ".txt") and "hard_cases" not in path.parts:
            try:
                text = path.read_text(encoding="utf-8", errors="ignore")
            except Exception:
                continue
            files_scanned += 1
            for line in text.splitlines():
                line = line.strip()
                if not line or line.startswith("#"):
                    continue
                parts = line.split(",", 1)
                inputs.add(normalize_expr(parts[0]))
    return inputs, files_scanned


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--in-dir", default=str(DEFAULT_IN))
    parser.add_argument("--out-dir", default=str(DEFAULT_OUT))
    parser.add_argument("--check-overlap", action="store_true")
    args = parser.parse_args()

    in_dir = Path(args.in_dir)
    out_dir = Path(args.out_dir)
    panels_data = json.loads((in_dir / "panels.json").read_text(encoding="utf-8"))

    # Build (track, id) -> (panel, family) maps
    id_panel: dict[tuple[str, str], str] = {}
    id_family: dict[tuple[str, str], str] = {}
    for panel_name, tracks in panels_data.get("panels", {}).items():
        for track, cids in tracks.items():
            for cid in cids:
                id_panel[(track, cid)] = panel_name
    for panel_name, tracks in panels_data.get("families", {}).items():
        for track, fams in tracks.items():
            for fam_name, cids in fams.items():
                for cid in cids:
                    id_family[(track, cid)] = fam_name

    existing_inputs: set[str] = set()
    files_scanned = 0
    if args.check_overlap:
        existing_inputs, files_scanned = collect_existing_corpus_exprs(REPO_ROOT / "datasets", in_dir)

    if out_dir.exists():
        shutil.rmtree(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    counts = collections.Counter()
    panel_counts_64 = collections.Counter()
    family_counts_64 = collections.Counter()
    split_counts_64 = collections.Counter()
    overlap_counts = collections.Counter()

    for track, filename in [("core", "core.jsonl"), ("typed", "typed.jsonl")]:
        src_path = in_dir / filename
        if not src_path.exists():
            continue
        for line in src_path.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            cid = row["id"]
            width = int(row["width"])
            schema_v = int(row.get("schema_version", 1 if track == "core" else 2))
            if schema_v == 1:
                obf = str(row["input"])
                ref = str(row["reference"])
            else:
                obf = schema2_to_sexpr(row["input"])
                ref = schema2_to_sexpr(row["reference"])

            panel = id_panel.get((track, cid), "unassigned")
            family = id_family.get((track, cid), "unassigned")
            split = "regression" if panel == "mba-regression-v2" else deterministic_split(cid)
            in_overlap = normalize_expr(obf) in existing_inputs if args.check_overlap else False
            if in_overlap:
                overlap_counts[track] += 1

            payload = {
                "target": f"leeky_v2_{track}__{cid[:16]}",
                "leeky_id": cid,
                "track": track,
                "panel": panel,
                "family": family,
                "split": split,
                "obf_expr": obf,
                "gt_expr": ref,
                "bitwidth": width,
                "is_control": (obf == ref),
                "overlap_input": in_overlap,
            }
            fname = f"{cid[:16]}_w{width}.json"
            blob = json.dumps(payload, indent=2) + "\n"

            counts[f"{track}_total"] += 1
            if width == 64:
                counts[f"{track}_64"] += 1
                panel_counts_64[f"{track}/{panel}"] += 1
                family_counts_64[f"{track}/{panel}/{family}"] += 1
                split_counts_64[f"{track}/{split}"] += 1
                dest = out_dir / f"{track}_64" / panel
                dest.mkdir(parents=True, exist_ok=True)
                (dest / fname).write_text(blob, encoding="utf-8")
            else:
                counts[f"{track}_w{width}"] += 1
                dest = out_dir / "cross_width" / track / f"w{width}"
                dest.mkdir(parents=True, exist_ok=True)
                (dest / fname).write_text(blob, encoding="utf-8")

    manifest = {
        "benchmark_version": panels_data.get("benchmark_version", 2),
        "counts": dict(sorted(counts.items())),
        "panel_counts_64": dict(sorted(panel_counts_64.items())),
        "split_counts_64": dict(sorted(split_counts_64.items())),
        "family_counts_64": dict(sorted(family_counts_64.items())),
        "overlap_audit": {
            "checked": bool(args.check_overlap),
            "existing_files_scanned": files_scanned,
            "input_overlaps": dict(sorted(overlap_counts.items())),
        },
    }
    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(manifest, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
