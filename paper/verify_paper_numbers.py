#!/usr/bin/env python3
"""Whole-block positional number, equation, theorem/proof, table, figure, Markdown, and Lean gate.

Stdlib-only, zero floats, fail-closed (no reliance on assert), zero disk writes during
verification or --mutate in-memory mutation testing.

Usage:
  python -B -X utf8 paper/verify_paper_numbers.py                  # verify against manifest
  python -B -X utf8 paper/verify_paper_numbers.py --mutate         # verify + in-memory mutations
  python -B -X utf8 paper/verify_paper_numbers.py --write-manifest # regenerate number_manifest.json
  python -B -X utf8 paper/verify_paper_numbers.py --paper-dir DIR  # verify an immutable staged copy
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

PAPER_DIR = Path(__file__).resolve().parent
REPO_ROOT = PAPER_DIR.parent
SECTIONS_DIR = PAPER_DIR / "sections"
MANIFEST_PATH = PAPER_DIR / "number_manifest.json"
PAPER_MD_PATH = PAPER_DIR / "paper.md"
PAPER_TEX_PATH = PAPER_DIR / "paper.tex"
REFERENCES_BIB_PATH = PAPER_DIR / "references.bib"
README_PATH = REPO_ROOT / "README.md"
FACT_SUMMARY_PATH = REPO_ROOT / "verification" / "certificates" / "fact_summary.json"
AXCHECK_LEAN_PATH = REPO_ROOT / "lean" / "seamisotropy" / "axcheck.lean"
AXCHECK_LOG_PATH = REPO_ROOT / "lean" / "seamisotropy" / "axcheck.log"
LEAN_DIR = REPO_ROOT / "lean" / "seamisotropy"

AX_ORDER = {"0": 0, "P": 1, "Q": 2, "PQ": 3}
EXPECTED_AX_COUNTS = {"0": 345, "P": 118, "Q": 16, "PQ": 325}
EXPECTED_AX_TOTAL = 804
EXPECTED_ENV_SWEEP_LINE = (
    "ENV_SWEEP_PASS: total_declarations=2507, public_listed=804 "
    "(479 theorems, 325 defs/types), disallowed=0, axioms_used=[Quot.sound, propext]"
)
EXPECTED_SUB_LINES = 13078
EXPECTED_ROOT_LINES = 25
EXPECTED_MD_RESULTS = 26
EXPECTED_MD_PROOFS = 22
EXPECTED_MD_TABLES = 9

MATH_RESULT_ENVS = ("theorem", "proposition", "corollary", "lemma", "definition", "remark", "fact", "openproblem")
ALL_LABELED_ENVS = MATH_RESULT_ENVS + ("equation", "align")


def fail(msg: str) -> None:
    raise RuntimeError(msg)


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def load_sections(sections_dir: Path = SECTIONS_DIR) -> dict[str, str]:
    out: dict[str, str] = {}
    for p in sorted(sections_dir.glob("*.tex")):
        out[p.name] = p.read_text(encoding="utf-8")
    if not out:
        fail(f"No section files found in {sections_dir}")
    return out


def extract_env_block(tex: str, label: str, env_names: tuple[str, ...]) -> str:
    idx = tex.find(f"\\label{{{label}}}")
    if idx < 0:
        fail(f"Label not found: {label}")
    best_start = -1
    best_env = ""
    for env in env_names:
        token = f"\\begin{{{env}}}"
        pos = tex.rfind(token, 0, idx)
        if pos > best_start:
            best_start = pos
            best_env = env
    if best_start < 0:
        fail(f"Enclosing environment {env_names} not found for label {label}")
    end_tok = f"\\end{{{best_env}}}"
    end_pos = tex.find(end_tok, idx)
    if end_pos < 0:
        fail(f"Closing {end_tok} not found for label {label}")
    return tex[best_start : end_pos + len(end_tok)]


def extract_all_math_blocks(sections: dict[str, str]) -> dict[str, str]:
    blocks: dict[str, str] = {}
    env_pat = re.compile(
        r"\\begin\{(" + "|".join(ALL_LABELED_ENVS) + r")\}(.*?)\\end\{\1\}",
        re.DOTALL,
    )
    proof_pat = re.compile(r"\\begin\{proof\}(.*?)\\end\{proof\}", re.DOTALL)

    for fname, tex in sorted(sections.items()):
        for m in env_pat.finditer(tex):
            env = m.group(1)
            full = m.group(0)
            lbl_m = re.search(r"\\label\{([^}]+)\}", full)
            if not lbl_m:
                fail(f"Unlabeled \\begin{{{env}}} in {fname}")
            lbl = lbl_m.group(1)
            key = f"{fname}::{env}::{lbl}"
            if key in blocks:
                fail(f"Duplicate block key: {key}")
            blocks[key] = sha256_text(full)
        for idx, pm in enumerate(proof_pat.finditer(tex), 1):
            key = f"{fname}::proof::{idx:02d}"
            blocks[key] = sha256_text(pm.group(0))

    for fname in sorted(sections.keys()):
        blocks[f"{fname}::whole"] = sha256_text(sections[fname])
    return blocks


def parse_all_booktabs_in_block(block: str) -> list[tuple[list[str], list[list[str]]]]:
    """Parse one or more booktabs tables (tabular/tabularx/longtable) inside a float block."""
    if "\\endlastfoot" in block:
        top = block.find("\\toprule")
        mid = block.find("\\midrule", top)
        if top < 0 or mid < 0:
            fail("Missing booktabs header rules in longtable")
        header_raw = block[top + len("\\toprule") : mid].strip()
        foot_idx = block.find("\\endlastfoot")
        end_idx = block.find("\\end{longtable}", foot_idx)
        if end_idx < 0:
            fail("Missing \\end{longtable} after \\endlastfoot")
        body_raw = block[foot_idx + len("\\endlastfoot") : end_idx].strip()
        fh_idx = block.find("\\endfirsthead")
        eh_idx = block.find("\\endhead")
        if fh_idx < 0 or eh_idx < 0 or eh_idx <= fh_idx:
            fail("Missing \\endfirsthead / \\endhead in longtable")
        cont_block = block[fh_idx:eh_idx]
        c_top = cont_block.find("\\toprule")
        c_mid = cont_block.find("\\midrule", c_top)
        if c_top < 0 or c_mid < 0:
            fail("Missing \\toprule/\\midrule in longtable continuation header")
        cont_hdr_raw = cont_block[c_top + len("\\toprule") : c_mid].strip()
        pairs = [(header_raw, body_raw, cont_hdr_raw)]
    else:
        pairs = []
        pos = 0
        while True:
            top = block.find("\\toprule", pos)
            if top < 0:
                break
            mid = block.find("\\midrule", top)
            bot = block.find("\\bottomrule", mid) if mid >= 0 else -1
            if mid < 0 or bot < 0:
                fail("Malformed booktabs block (missing \\midrule or \\bottomrule)")
            pairs.append((block[top + len("\\toprule") : mid].strip(), block[mid + len("\\midrule") : bot].strip(), None))
            pos = bot + len("\\bottomrule")
        if not pairs:
            fail("No booktabs table found in block")

    def split_rows(chunk: str) -> list[list[str]]:
        rows: list[list[str]] = []
        cleaned = re.sub(r"\\addlinespace(?:\[[^\]]*\])?", "", chunk)
        for raw_row in cleaned.split("\\\\"):
            line = " ".join(raw_row.strip().split())
            if (
                not line
                or line.startswith("\\multicolumn")
                or line.startswith("\\endfirsthead")
                or line.startswith("\\endhead")
                or line.startswith("\\endfoot")
                or line.startswith("\\endlastfoot")
            ):
                continue
            cells = [" ".join(c.strip().split()) for c in re.split(r"(?<!\\)&", line)]
            rows.append(cells)
        return rows

    results: list[tuple[list[str], list[list[str]]]] = []
    for header_raw, body_raw, cont_hdr_raw in pairs:
        h_rows = split_rows(header_raw)
        if not h_rows:
            fail("Empty table header")
        if cont_hdr_raw is not None:
            ch_rows = split_rows(cont_hdr_raw)
            if not ch_rows or ch_rows[0] != h_rows[0]:
                fail(f"longtable continuation header mismatch: {ch_rows} != {h_rows}")
        b_rows = split_rows(body_raw)
        if not b_rows:
            fail("Empty table body")
        results.append((h_rows[0], b_rows))
    return results


def extract_ordered_tokens(text: str, ordered_patterns: list[str], context: str) -> list[str]:
    pos = 0
    matched: list[str] = []
    for pat in ordered_patterns:
        idx = text.find(pat, pos)
        if idx < 0:
            fail(f"[{context}] Ordered token not found after pos {pos}: {pat!r}")
        matched.append(pat)
        pos = idx + len(pat)
    return matched


def extract_figure_signature(tex: str, label: str) -> dict[str, object]:
    block = extract_env_block(tex, label, ("figure",))
    tikz_m = re.search(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", block, re.DOTALL)
    if not tikz_m:
        fail(f"No tikzpicture inside figure {label}")
    tikz = tikz_m.group(0)
    coords = re.findall(r"coordinates\s*\{([^}]+)\}", tikz)
    nodes = re.findall(
        r"\\node(?:\[[^\]]*\])?(?:\s*\([^)]*\))?(?:\s*at\s*\([^)]*\))?\s*\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}",
        tikz,
    )
    legends = re.findall(r"\\addlegendentry\{([^}]+)\}", tikz)
    caption_m = re.search(r"\\caption\{(.*?)\}\\label\{" + re.escape(label) + r"\}", block, re.DOTALL)
    caption = caption_m.group(1) if caption_m else ""
    sig_payload = json.dumps(
        {
            "label": label,
            "tikz_norm": tikz,
            "coords": coords,
            "nodes": nodes,
            "legends": legends,
            "caption": caption,
        },
        sort_keys=True,
    )
    return {
        "label": label,
        "coords_count": len(coords),
        "nodes_count": len(nodes),
        "legends_count": len(legends),
        "coords": coords,
        "digest": sha256_text(sig_payload),
    }


def extract_lean_crosswalk_rows(tex: str) -> tuple[list[str], list[dict[str, object]]]:
    block = extract_env_block(tex, "tab:lean_crosswalk", ("longtable",))
    _, rows = parse_all_booktabs_in_block(block)[0]
    all_decls: list[str] = []
    parsed_rows: list[dict[str, object]] = []
    for cells in rows:
        if len(cells) != 5:
            fail(f"Malformed tab:lean_crosswalk row (expected 5 cols, got {len(cells)}): {cells}")
        res_col, mod_col, decl_col, status_col, ax_col = cells
        raw_ids = re.findall(r"\\id\{([^}]+)\}", decl_col)
        row_decls: list[str] = []
        for raw in raw_ids:
            clean = raw.replace("\\_", "_")
            if clean.endswith(".py") or clean in {"0", "P", "Q", "PQ", "K", "K+T", "T+R", "R"}:
                continue
            row_decls.append(clean)
            all_decls.append(clean)
        parsed_rows.append(
            {
                "result": res_col,
                "submodule": mod_col,
                "decls": row_decls,
                "status": status_col,
                "axioms": ax_col,
            }
        )
    return all_decls, parsed_rows


def parse_expected_axcheck_decls(ax_lean_text: str) -> tuple[list[str], str]:
    stripped = re.sub(r"/-.*?-/", "", ax_lean_text, flags=re.DOTALL)
    names: list[str] = []
    seen: set[str] = set()
    seen_imports: set[str] = set()
    in_sweep_block = False
    sweep_lines: list[str] = []
    for raw in stripped.splitlines():
        line = raw.strip()
        if not in_sweep_block:
            if not line or line.startswith("--"):
                continue
            if line.startswith("import "):
                seen_imports.add(line)
                continue
            if line.startswith("open Lean") or line.startswith("run_cmd") or line.startswith("#eval"):
                in_sweep_block = True
                sweep_lines.append(raw)
                continue
            m = re.match(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)$", line)
            if not m:
                fail(f"Unexpected non-#print-axioms line in axcheck.lean: {raw!r}")
            full_name = m.group(1)
            if not full_name.startswith("SeamIsotropy."):
                fail(f"Non-SeamIsotropy namespace in axcheck.lean: {full_name!r}")
            if full_name in seen:
                fail(f"Duplicate declaration in axcheck.lean: {full_name!r}")
            seen.add(full_name)
            names.append(full_name)
        else:
            sweep_lines.append(raw)
    if "import SeamIsotropy" not in seen_imports:
        fail("axcheck.lean missing required 'import SeamIsotropy'")
    if "import Lean" not in seen_imports:
        fail("axcheck.lean missing required 'import Lean'")
    if len(names) != EXPECTED_AX_TOTAL:
        fail(f"axcheck.lean declaration count {len(names)} != {EXPECTED_AX_TOTAL}")
    sweep_body = "\n".join(sweep_lines).strip()
    for required_tok in ("Lean.collectAxioms", "missingFromList", "extraInList", "ENV_SWEEP_PASS:"):
        if required_tok not in sweep_body:
            fail(f"axcheck.lean sweep body missing required integrity token: {required_tok!r}")
    return names, sha256_text(sweep_body)


def parse_and_validate_axcheck_log(
    ax_text: str,
    ax_lean_text: str | None = None,
) -> tuple[dict[str, str], dict[str, int], str]:
    if ax_lean_text is None:
        if not AXCHECK_LEAN_PATH.exists():
            fail(f"Missing {AXCHECK_LEAN_PATH}")
        ax_lean_text = AXCHECK_LEAN_PATH.read_text(encoding="utf-8")
    expected_full_names, sweep_digest = parse_expected_axcheck_decls(ax_lean_text)

    all_lines = ax_text.splitlines()
    if len(all_lines) != EXPECTED_AX_TOTAL + 1:
        fail(f"axcheck.log line count {len(all_lines)} != {EXPECTED_AX_TOTAL + 1}")
    if all_lines[-1] != EXPECTED_ENV_SWEEP_LINE:
        fail(f"axcheck.log trailing ENV_SWEEP_PASS mismatch: {all_lines[-1]!r}")
    ax_lines = all_lines[:-1]

    seen_full: set[str] = set()
    short_to_codes: dict[str, set[str]] = {}
    counts = {"0": 0, "P": 0, "Q": 0, "PQ": 0}
    for idx, line in enumerate(ax_lines):
        m = re.match(r"^'([^']+)' (.*)$", line)
        if not m:
            fail(f"Malformed axcheck.log line {idx + 1}: {line}")
        full_name, rest = m.group(1), m.group(2)
        if not full_name.startswith("SeamIsotropy."):
            fail(f"Disallowed namespace in axcheck.log line {idx + 1}: {full_name!r}")
        if full_name in seen_full:
            fail(f"Duplicate fully qualified declaration in axcheck.log: {full_name!r}")
        seen_full.add(full_name)
        if full_name != expected_full_names[idx]:
            fail(
                f"axcheck.log order/name mismatch at line {idx + 1}: "
                f"got {full_name!r}, expected {expected_full_names[idx]!r} from axcheck.lean"
            )
        if rest == "does not depend on any axioms":
            code = "0"
        elif rest == "depends on axioms: [propext]":
            code = "P"
        elif rest == "depends on axioms: [Quot.sound]":
            code = "Q"
        elif rest in (
            "depends on axioms: [propext, Quot.sound]",
            "depends on axioms: [Quot.sound, propext]",
        ):
            code = "PQ"
        else:
            fail(f"Forbidden or unexpected axiom profile in axcheck.log: {line}")
        counts[code] += 1
        short = full_name.split(".")[-1]
        short_to_codes.setdefault(short, set()).add(code)

    if counts != EXPECTED_AX_COUNTS:
        fail(f"axcheck.log axiom counts {counts} != expected {EXPECTED_AX_COUNTS}")

    resolved: dict[str, str] = {}
    for short, cset in short_to_codes.items():
        if len(cset) == 1:
            resolved[short] = next(iter(cset))
        else:
            resolved[short] = ",".join(sorted(cset, key=lambda c: AX_ORDER[c]))
    return resolved, counts, sweep_digest


def parse_markdown_tables(md_text: str) -> list[tuple[list[str], list[list[str]]]]:
    tables: list[tuple[list[str], list[list[str]]]] = []
    lines = md_text.splitlines()
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        if line.startswith("|") and line.endswith("|"):
            block: list[str] = []
            while i < n and lines[i].startswith("|") and lines[i].endswith("|"):
                block.append(lines[i])
                i += 1
            if len(block) < 3:
                fail(f"Malformed Markdown table with < 3 rows near line {i}")
            hdr_cells = [c.strip() for c in block[0].split("|")[1:-1]]
            sep_cells = [c.strip() for c in block[1].split("|")[1:-1]]
            ncols = len(hdr_cells)
            if len(sep_cells) != ncols or not all(re.fullmatch(r":?-{3,}:?", sc) for sc in sep_cells):
                fail(f"Malformed GFM table delimiter row (expected {ncols} ASCII '---' cols): {block[1]!r}")
            body_rows: list[list[str]] = []
            for r_idx, row_line in enumerate(block[2:], 3):
                raw_cells = [c.strip() for c in row_line.split("|")[1:-1]]
                if len(raw_cells) != ncols:
                    fail(
                        f"GFM table column-count mismatch (expected {ncols}, got {len(raw_cells)}) "
                        f"in table #{len(tables) + 1} row {r_idx}: {row_line!r}"
                    )
                body_rows.append(raw_cells)
            tables.append((hdr_cells, body_rows))
        else:
            i += 1
    return tables


def validate_paper_md(
    md_text: str,
    sections: dict[str, str],
    tex_crosswalk_rows: list[dict[str, object]],
) -> dict[str, object]:
    results = re.findall(
        r"^\*\*(Theorem|Proposition|Corollary|Lemma|Definition|Remark|Fact)\s+[\dA-Z.]",
        md_text,
        re.MULTILINE,
    )
    if len(results) != EXPECTED_MD_RESULTS:
        fail(f"paper.md result count {len(results)} != {EXPECTED_MD_RESULTS}")
    proofs = re.findall(r"^\*Proof\.\*", md_text, re.MULTILINE)
    if len(proofs) != EXPECTED_MD_PROOFS:
        fail(f"paper.md proof count {len(proofs)} != {EXPECTED_MD_PROOFS}")

    md_tables = parse_markdown_tables(md_text)
    if len(md_tables) != EXPECTED_MD_TABLES:
        fail(f"paper.md GFM table count {len(md_tables)} != {EXPECTED_MD_TABLES}")

    # Cross-check Lean crosswalk table (second-to-last table in paper.md) against TeX tab:lean_crosswalk
    _, md_cw_rows = md_tables[-2]
    if len(md_cw_rows) != len(tex_crosswalk_rows):
        fail(f"paper.md crosswalk row count {len(md_cw_rows)} != TeX {len(tex_crosswalk_rows)}")
    for r_idx, (md_row, tex_row) in enumerate(zip(md_cw_rows, tex_crosswalk_rows), 1):
        md_decl_col, md_status, md_ax = md_row[2], md_row[3], md_row[4]
        if md_status != tex_row["status"]:
            fail(f"paper.md crosswalk row {r_idx} status mismatch: md={md_status!r} != tex={tex_row['status']!r}")
        if md_ax != tex_row["axioms"]:
            fail(f"paper.md crosswalk row {r_idx} axioms mismatch: md={md_ax!r} != tex={tex_row['axioms']!r}")
        md_decls = [d for d in re.findall(r"`([^`]+)`", md_decl_col) if not d.endswith(".py")]
        if md_decls != tex_row["decls"]:
            fail(f"paper.md crosswalk row {r_idx} decls mismatch: md={md_decls!r} != tex={tex_row['decls']!r}")

    bad_macros = re.findall(
        r"\\(?:qwlin|flmw|DeltaOP|Nker|Res|Cliff|Pauli|ref|eqref|cite|id|texttt|emph|label|caption)(?![A-Za-z])",
        md_text,
    )
    if bad_macros:
        fail(f"paper.md contains unexpanded LaTeX macros: {bad_macros[:8]}")

    for bad_cli in ("–verify", "–mutate", "–compile-only", "–self-test", "–lint", "—verify"):
        if bad_cli in md_text:
            fail(f"paper.md contains corrupted CLI flag dash: {bad_cli!r}")
    if "run_all.py --verify" not in md_text:
        fail("paper.md missing intact run_all.py --verify")
    if "paper/paper.pdf" in md_text:
        fail("paper.md contains forbidden relative artifact path 'paper/paper.pdf'")

    tex_verb_m = re.search(r"\\begin\{verbatim\}(.*?)\\end\{verbatim\}", sections["A_artifact_map.tex"], re.DOTALL)
    md_code_m = re.search(r"```sh\n(.*?)\n```", md_text, re.DOTALL)
    if not tex_verb_m or not md_code_m:
        fail("Missing reproduction verbatim/sh code block in A_artifact_map.tex or paper.md")
    tex_cmds = [ln.strip() for ln in tex_verb_m.group(1).strip().splitlines()]
    md_cmds = [ln.strip() for ln in md_code_m.group(1).strip().splitlines()]
    if md_cmds != tex_cmds:
        fail(f"paper.md reproduction commands {md_cmds!r} != TeX {tex_cmds!r}")

    return {
        "results": len(results),
        "proofs": len(proofs),
        "table_cols": [len(hdr) for hdr, _ in md_tables],
        "repro_cmds": md_cmds,
        "digest": sha256_text(md_text),
    }


def parse_int_tex(cell: str) -> int:
    cleaned = cell.replace("$", "").replace("{,}", "").replace(",", "").strip()
    return int(cleaned)


def normalize_witness_code_tex(cell: str) -> str:
    s = cell.replace("$", "").strip()
    codim_m = re.search(r"\(codim\s*(\d+)\)", s)
    codim_suffix = f" codim-{codim_m.group(1)}" if codim_m else ""
    base = re.sub(r"\(codim\s*\d+\)", "", s).strip()
    base = base.replace("(", "").replace(")", "").replace("{", "").replace("}", "")
    base = base.replace("c_20,3", "c20_3").replace("c_20,5", "c20_5").replace("c_20,6", "c20_6")
    base = base.replace("e_7^2^+", "e7^2+").replace("e_8", "e8").replace("d_16^+", "d16+")
    base = base.replace("d_12", "d12").replace("h_18", "h18").replace("f_16", "f16")
    return base + codim_suffix


def normalize_witness_code_json(val: str) -> str:
    return re.sub(r"\s*\[[^\]]+\]", "", val).strip()


def compute_lean_source_digests(lean_dir: Path = LEAN_DIR) -> dict[str, str]:
    digests: dict[str, str] = {}
    root_f = lean_dir / "SeamIsotropy.lean"
    if not root_f.is_file():
        fail(f"Missing Lean root file: {root_f}")
    digests["SeamIsotropy.lean"] = sha256_text(root_f.read_text(encoding="utf-8"))
    sub_files = sorted((lean_dir / "SeamIsotropy").glob("*.lean"))
    if len(sub_files) != 13:
        fail(f"Expected 13 Lean submodules, found {len(sub_files)}")
    for p in sub_files:
        digests[f"SeamIsotropy/{p.name}"] = sha256_text(p.read_text(encoding="utf-8"))
    return digests


def parse_rank_hist_tex(cell: str) -> dict[str, int]:
    inner = cell.replace("$", "").replace("\\{", "").replace("\\}", "").replace("\\;", " ").strip()
    out: dict[str, int] = {}
    for part in inner.split(","):
        p = part.strip()
        if not p:
            continue
        k_s, v_s = p.split(":", 1)
        out[k_s.strip()] = int(v_s.strip().replace("{,}", "").replace(",", ""))
    return out


def verify_griesmer_figure_coords(
    fig2_sig: dict[str, object],
    expected_mw_pts: list[tuple[int, int]] | None = None,
) -> None:
    """Recompute all (k, odd(g(k))) and (k, 6k+1) coordinates of Figure 2 directly in pure integer arithmetic."""
    coords_list = list(fig2_sig["coords"])
    if len(coords_list) != 3:
        fail(f"Figure 2 expected 3 coordinate plots, got {len(coords_list)}")

    def parse_pairs(s: str) -> list[tuple[int, int]]:
        return [(int(a), int(b)) for a, b in re.findall(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)", s)]

    griesmer_pts = parse_pairs(coords_list[0])
    floor_pts = parse_pairs(coords_list[1])
    mw_pts = parse_pairs(coords_list[2])

    expected_griesmer: list[tuple[int, int]] = []
    expected_floor: list[tuple[int, int]] = []
    for k in range(1, 17):
        d = 2 * k + 2
        g = sum((d + (1 << i) - 1) >> i for i in range(3 * k))
        g_exact = 7 * k + 1 - k.bit_count()
        if g != g_exact:
            fail(f"Internal digit-sum identity mismatch at k={k}: {g} != {g_exact}")
        odd_g = g if (g & 1) == 1 else g + 1
        expected_griesmer.append((k, odd_g))
        expected_floor.append((k, 6 * k + 1))

    if griesmer_pts != expected_griesmer:
        fail(f"Figure 2 Griesmer coords mismatch: {griesmer_pts} != {expected_griesmer}")
    if floor_pts != expected_floor:
        fail(f"Figure 2 floor coords mismatch: {floor_pts} != {expected_floor}")
    if expected_mw_pts is not None and mw_pts != expected_mw_pts:
        fail(f"Figure 2 fl_MW coords mismatch vs fact_summary: {mw_pts} != {expected_mw_pts}")


def build_snapshot(
    sections: dict[str, str],
    paper_md_text: str | None = None,
    paper_md_path: Path = PAPER_MD_PATH,
    paper_tex_text: str | None = None,
    paper_tex_path: Path = PAPER_TEX_PATH,
    bib_text: str | None = None,
    bib_path: Path = REFERENCES_BIB_PATH,
    readme_text: str | None = None,
    readme_path: Path = README_PATH,
) -> dict[str, object]:
    tables: dict[str, object] = {}
    table_specs = [
        ("tab:summary", "01_introduction.tex", ("table",)),
        ("tab:notation", "02_preliminaries.tex", ("table",)),
        ("tab:n7_atlas", "03_self_dual_op5.tex", ("table",)),
        ("tab:census_2m", "03_self_dual_op5.tex", ("table",)),
        ("tab:stratum41", "06_op4_stratum41.tex", ("table",)),
        ("tab:ancilla_witnesses", "07_op4_chromatic_ancilla.tex", ("table",)),
        ("tab:lean_crosswalk", "A_artifact_map.tex", ("longtable",)),
        ("tab:replays", "A_artifact_map.tex", ("table",)),
    ]
    for lbl, fname, envs in table_specs:
        blk = extract_env_block(sections[fname], lbl, envs)
        parsed = parse_all_booktabs_in_block(blk)
        tables[lbl] = {
            "file": fname,
            "subtables": [{"header": h, "rows": r} for h, r in parsed],
        }

    math_blocks = extract_all_math_blocks(sections)

    claims: dict[str, dict[str, object]] = {
        "sec_3_self_dual": {
            "file": "03_self_dual_op5.tex",
            "sequence": [
                "\\DeltaOP(U_f) = \\delta(U_f) - (2\\nu(U_f) + 1)",
                "34{,}359{,}738{,}367 = 2^{35} - 1",
                "|\\mathrm{Stab}| = 12{,}096",
                "w - 2 \\dim_{\\F_2} \\widetilde{\\mathcal{C}}[S]",
                "$n = 10$ qubits ($\\delta = 21$)",
                "$n = 11$ qubits ($\\delta = 23$)",
                "\\{4:77, 6:330, 8:616\\}",
                "\\{6:759, 10:1288\\}",
            ],
        },
        "sec_4_line_slice": {
            "file": "04_line_cubic_slice_rank.tex",
            "sequence": [
                "\\delta(U_{f_n}) = 2n + 1",
                "\\wt(Y a) \\ge \\rk_{\\F_2} T(a) + 2 \\ge 4",
                "A_4(\\mathcal{C}) = 10 + 5 A_{12}(\\mathcal{C}) \\ge 10",
                "A_4(\\mathcal{C}) = 3 A_{12}(\\mathcal{C}) + 14 A_{14}(\\mathcal{C}) \\ge 9",
                "\\{2:9, 4:102, 6:144\\}",
                "\\delta(W_{\\mathrm{cross,ext}}) \\ge 19",
                "7k + 1 - s_2(k)",
                "Y(W)^{\\star 2} \\subseteq \\mathcal{C}",
            ],
        },
        "sec_5_stratum31": {
            "file": "05_op4_wire_rank_stratum31.tex",
            "sequence": [
                "1 = k_1 \\le k_2 \\le \\dots \\le k_h = \\rho_G",
                "2\\nu(U) + 5",
                "\\fl(U) + 4",
                "t = 11 = 2(3) + 5",
                "|S_{\\mathrm{final}}| \\le t'_2 + t'_3",
                "\\delta(\\kappa) \\le \\Nker",
                "t \\ge \\delta(U)",
            ],
        },
        "sec_6_stratum41": {
            "file": "06_op4_stratum41.tex",
            "sequence": [
                "$56$ solutions among all $8^3 = 512$",
                "(0, 1, 0)$ ($16$ solutions)",
                "(1, 0, 1)$ ($16$ solutions)",
                "(0, 0, 0)$ ($24$ solutions)",
                "t \\ge 2\\nu(U) + 2",
                "t = 12 = 2(5) + 2",
                "k \\in \\{0, 1, 2\\}",
                "2\\nu(U) + 7",
                "2\\nu(U) + 11",
                "\\delta(\\kappa) \\le \\Nker + 2",
            ],
        },
        "sec_7_bipartite_ancilla": {
            "file": "07_op4_chromatic_ancilla.tex",
            "sequence": [
                "t = t_1 + t_2 \\ge \\delta(U)",
                "$1{,}086$ canonical $X$-first non-commuting Pauli words",
                "\\delta(U_{\\mathrm{anc}}) \\le t_{\\mathrm{anc}} - 2",
                "t_{\\mathrm{anc}} = 5$ ($5$ subspaces",
                "$23$ subspaces at $t_{\\mathrm{anc}} = 6$",
                "$223$ at $t_{\\mathrm{anc}} = 7$",
                "$0, 4, 8, 60, 128, 1{,}140$",
                "$1{,}040$ distinct $(S_2, S_3)$ kappa-tensors",
                "\\max(\\delta(\\kappa) - \\Nker) = -4",
            ],
        },
        "appendix_lean_stats": {
            "file": "A_artifact_map.tex",
            "sequence": [
                "$13$ library submodules",
                "$13{,}078$ lines",
                "$25$ lines",
                "$13{,}103$ lines",
                "$16$ Lake build targets",
                "$804$ public declarations",
                "$479$ public theorems",
                "$325$ public definitions",
                "$345$ axiom-free",
                "$118$ within \\texttt{[propext]}",
                "$16$ within \\texttt{[Quot.sound]}",
                "$325$ within \\texttt{[propext, Quot.sound]}",
                "$2{,}507$ public, private, and compiler-auxiliary",
            ],
        },
    }
    for key, spec in claims.items():
        extract_ordered_tokens(sections[str(spec["file"])], list(spec["sequence"]), key)

    fig_specs = [
        ("fig:self_dual_functor", "03_self_dual_op5.tex"),
        ("fig:griesmer_separation", "04_line_cubic_slice_rank.tex"),
        ("fig:bucket_splice", "05_op4_wire_rank_stratum31.tex"),
    ]
    figures = {}
    for lbl, fname in fig_specs:
        figures[lbl] = extract_figure_signature(sections[fname], lbl)
    verify_griesmer_figure_coords(figures["fig:griesmer_separation"])

    crosswalk_decls, crosswalk_rows = extract_lean_crosswalk_rows(sections["A_artifact_map.tex"])

    if paper_md_text is None:
        if not paper_md_path.exists():
            fail(f"Missing {paper_md_path}")
        paper_md_text = paper_md_path.read_text(encoding="utf-8")
    md_sig = validate_paper_md(paper_md_text, sections, crosswalk_rows)

    if paper_tex_text is None:
        if not paper_tex_path.exists():
            fail(f"Missing {paper_tex_path}")
        paper_tex_text = paper_tex_path.read_text(encoding="utf-8")
    if bib_text is None:
        if not bib_path.exists():
            fail(f"Missing {bib_path}")
        bib_text = bib_path.read_text(encoding="utf-8")
    if readme_text is None:
        if not readme_path.exists():
            fail(f"Missing {readme_path}")
        readme_text = readme_path.read_text(encoding="utf-8")

    return {
        "tables": tables,
        "math_blocks": math_blocks,
        "claims": claims,
        "figures": figures,
        "crosswalk_decls": crosswalk_decls,
        "crosswalk_rows": crosswalk_rows,
        "md_sig": md_sig,
        "aux_digests": {
            "paper_tex": sha256_text(paper_tex_text),
            "references_bib": sha256_text(bib_text),
            "readme_md": sha256_text(readme_text),
        },
    }


def verify_against_sources(
    snapshot: dict[str, object],
    axcheck_text: str | None = None,
    axcheck_lean_text: str | None = None,
) -> str:
    if not FACT_SUMMARY_PATH.exists():
        fail(f"Missing {FACT_SUMMARY_PATH}")
    facts = json.loads(FACT_SUMMARY_PATH.read_text(encoding="utf-8"))["facts"]

    f1 = facts["fact_1_op5_atlas"]
    if f1["n7_orbit_sum"] != 34359738367 or f1["orbit_counts_by_n"] != {"3": 1, "4": 1, "5": 2, "6": 5, "7": 11}:
        fail(f"fact_1_op5_atlas mismatch: {f1['orbit_counts_by_n']}")

    f3 = facts["fact_3_line_cubic_and_defect"]
    if f3["n6_mw_exact_count"] != 5 or f3["n7_mw_exact_count"] != 9 or f3["n7_unique_qw3_orbit"] != "O_7.10":
        fail("fact_3_line_cubic_and_defect mismatch")

    # Live check EVERY column of EVERY row of Table 3 (tab:n7_atlas) against fact_1 + fact_3
    n7_rows = snapshot["tables"]["tab:n7_atlas"]["subtables"][0]["rows"]
    f1_n7 = f1["orbits_n3_to_n7"]["7"]
    f3_n7_by_id = {r["id"]: r for r in f3["invariants_n3_to_n7"]["7"]}
    if len(n7_rows) != len(f1_n7):
        fail(f"tab:n7_atlas row count {len(n7_rows)} != {len(f1_n7)}")
    for row, rec in zip(n7_rows, f1_n7):
        rec3 = f3_n7_by_id[rec["id"]]
        exp_alpha2 = f"${rec3['alpha_2']}({rec3['cnt_opt_2']})$"
        if (
            parse_int_tex(row[2]) != rec["orbit_size"]
            or parse_int_tex(row[3]) != rec["radical_dim"]
            or parse_int_tex(row[4]) != rec["nu"]
            or parse_int_tex(row[5]) != rec["floor"]
            or parse_int_tex(row[6]) != rec3["floor_MW"]
            or parse_int_tex(row[7]) != rec["delta_exact"]
            or parse_int_tex(row[8]) != rec["Delta_OP5"]
            or parse_int_tex(row[9]) != rec["low_f"]
            or parse_int_tex(row[10]) != rec3["qw_lin"]
            or row[11] != exp_alpha2
            or normalize_witness_code_tex(row[12]) != normalize_witness_code_json(rec["witness_code"])
        ):
            fail(f"tab:n7_atlas column mismatch vs fact_summary on {rec['id']}: row={row}")

    f2 = facts["fact_2_tight_census_golay"]
    if f2["golay_g22"]["low_f"] != 0 or f2["golay_G24"]["low_f"] != 0:
        fail("fact_2_tight_census_golay Golay low_f mismatch")
    if f2["injectivity_2m_le_20"]["distinct_orbits"] != 13 or f2["injectivity_2m_le_20"]["total_indecomp_d4"] != 13:
        fail("fact_2_tight_census_golay injectivity count mismatch")
    schur_dist = f2["optimal_plane_schur_dim_distributions"]
    if schur_dist["d16+"] != {"3": 105, "6": 30} or schur_dist["d20+"] != {"4": 945, "7": 1350}:
        fail(f"fact_2 Schur-square distribution mismatch: {schur_dist}")

    # Live check EVERY row and EVERY numeric/spectrum column of Table 4 (tab:census_2m)
    census_rows = snapshot["tables"]["tab:census_2m"]["subtables"][0]["rows"]
    expected_census: list[tuple[int, int, int, int, dict[str, int]]] = []
    for n_str in ("3", "5", "6", "7"):
        for r in f1["orbits_n3_to_n7"][n_str]:
            if r["radical_dim"] == 0 and r["Delta_OP5"] == 0:
                nv = int(n_str)
                expected_census.append((nv, 2 * nv + 2, r["delta_exact"], r["low_f"], r["rank_histogram"]))
    for r in f2["n8_tight_orbits"]:
        expected_census.append((8, 18, r["delta_exact"], r["low_f"], r["rank_histogram"]))
    for r in f2["n9_tight_orbits"]:
        expected_census.append((9, 20, r["delta_exact"], r["low_f"], r["rank_histogram"]))
    expected_census.append((10, 22, f2["golay_g22"]["delta_exact"], f2["golay_g22"]["low_f"], f2["golay_g22"]["rank_histogram"]))
    expected_census.append((11, 24, f2["golay_G24"]["delta_exact"], f2["golay_G24"]["low_f"], f2["golay_G24"]["rank_histogram"]))
    if len(census_rows) != len(expected_census):
        fail(f"tab:census_2m row count {len(census_rows)} != {len(expected_census)}")
    for idx, (row, (en, e2m, edelta, elow, ehist)) in enumerate(zip(census_rows, expected_census), 1):
        got_hist = parse_rank_hist_tex(row[6])
        if (
            parse_int_tex(row[0]) != en
            or parse_int_tex(row[1]) != e2m
            or parse_int_tex(row[4]) != edelta
            or parse_int_tex(row[5]) != elow
            or got_hist != ehist
        ):
            fail(f"tab:census_2m row {idx} mismatch vs fact_summary: row={row}, expected={(en, e2m, edelta, elow, ehist)}")

    # Live check Figure 2 fl_MW coordinates against fact_3 field_trace_Ck
    exp_mw_pts = [(r["k"], r["floor_MW"]) for r in f3["field_trace_Ck"] if r["floor_MW"] is not None]
    verify_griesmer_figure_coords(snapshot["figures"]["fig:griesmer_separation"], expected_mw_pts=exp_mw_pts)

    f4 = facts["fact_4_op4_z8_transfer"]
    if f4["transfer_1q_counts"]["h3"]["total"] != 4 or f4["transfer_1q_counts"]["h4"]["total"] != 56:
        fail("fact_4_op4_z8_transfer transfer counts mismatch")
    k2w = f4["k2_sharpness_witnesses"]
    if (
        k2w["pf0_general"]["t"] != 16
        or k2w["pf0_pure"]["t"] != 19
        or k2w["pf1_general"]["t"] != 18
        or k2w["pf1_pure"]["t"] != 23
    ):
        fail(f"fact_4 k2_sharpness_witnesses mismatch: {k2w}")

    # Live check Table 6 top subtable (all 5 unitary witnesses) against fact_4
    wit_rows = snapshot["tables"]["tab:ancilla_witnesses"]["subtables"][0]["rows"]
    wit_keys = ["witness_A", "witness_B", "witness_C_commuting", "witness_C_bipartite", "witness_k2_cancel"]
    if len(wit_rows) != len(wit_keys):
        fail(f"tab:ancilla_witnesses top row count {len(wit_rows)} != {len(wit_keys)}")
    for row, wkey in zip(wit_rows, wit_keys):
        wrec = f4["unitary_witnesses"][wkey]
        if (
            parse_int_tex(row[1]) != wrec["n"]
            or parse_int_tex(row[2]) != wrec["a"]
            or parse_int_tex(row[3]) != wrec["h"]
            or parse_int_tex(row[4]) != wrec["t"]
            or parse_int_tex(row[5]) != wrec["delta"]
            or parse_int_tex(row[6]) != wrec["dim"]
        ):
            fail(f"tab:ancilla_witnesses witness {wkey} mismatch vs fact_4: row={row}, expected={wrec}")

    f5 = facts["fact_5_op4_strata_splices"]
    if f5["k3_parity_obstruction"]["hits"] != 0 or f5["k3_parity_obstruction"]["total_forms"] != 32768:
        fail("fact_5_op4_strata_splices k3 parity mismatch")
    if (
        f5["op3_h3_census"]["total_tested"] != 1040
        or f5["op3_h3_census"]["n4_tested"] != 16
        or f5["op3_h3_census"]["n5_tested"] != 1024
        or f5["op3_h3_census"]["n5_max_excess"] != -4
    ):
        fail(f"fact_5_op4_strata_splices op3 census mismatch: {f5['op3_h3_census']}")
    if f5["stratum31_general_plus4"]["sharp_witness_t"] != 8:
        fail("fact_5 stratum31_general_plus4 mismatch")

    f6 = facts["fact_6_op4_one_ancilla"]
    if f6["one_ancilla_audit"]["total_canonical_words"] != 1086:
        fail("fact_6_op4_one_ancilla word count mismatch")
    if f6["one_ancilla_z_first_audit"]["total_noncommuting_words_all_axes"] != 3258:
        fail("fact_6_op4_one_ancilla Z-first total words mismatch")
    if (
        f6["two_wire_transfer"]["h5_rho2"]["exotic_flat"] != 0
        or f6["two_wire_transfer"]["h6_rho2"]["exotic_flat"] != 0
        or not f6["two_wire_transfer"]["h6_rho2"]["normal_form_set_equal"]
    ):
        fail("fact_6_op4_one_ancilla two-wire transfer mismatch")

    # Live check EVERY column of Table 6 bottom subtable against fact_6 (X-first + Z-first + max_excess)
    anc_rows = snapshot["tables"]["tab:ancilla_witnesses"]["subtables"][1]["rows"]
    for row in anc_rows:
        t_str = row[0].strip("$")
        rec_x = f6["one_ancilla_audit"]["by_t"][t_str]
        rec_z = f6["one_ancilla_z_first_audit"]["by_t"][t_str]
        exp_ex = "---" if rec_x["max_excess"] is None else f"${rec_x['max_excess']}$"
        if (
            parse_int_tex(row[1]) != rec_x["words"]
            or parse_int_tex(row[2]) != rec_x["c3_subs"]
            or parse_int_tex(row[3]) != rec_z["all_z_stab_subs"]
            or parse_int_tex(row[4]) != rec_x["cubic_subs"]
            or parse_int_tex(row[5]) != rec_x["max_delta"]
            or parse_int_tex(row[6]) != rec_x["max_cubic_delta"]
            or row[7] != exp_ex
            or rec_z["max_excess"] != rec_x["max_excess"]
        ):
            fail(f"tab:ancilla_witnesses audit row t={t_str} mismatch vs fact_summary: {row}")

    if axcheck_text is None:
        if not AXCHECK_LOG_PATH.exists():
            fail(f"Missing {AXCHECK_LOG_PATH}")
        axcheck_text = AXCHECK_LOG_PATH.read_text(encoding="utf-8")

    decl_ax_map, _, sweep_digest = parse_and_validate_axcheck_log(axcheck_text, ax_lean_text=axcheck_lean_text)

    for decl in snapshot["crosswalk_decls"]:
        if decl not in decl_ax_map:
            fail(f"Lean crosswalk declaration not found in axcheck.log: {decl}")

    for row in snapshot["crosswalk_rows"]:
        decls = row["decls"]
        status = row["status"]
        printed_ax = row["axioms"]
        if status not in {"K", "K+T", "T+R", "R"}:
            fail(f"Invalid crosswalk status code {status!r} in row {row['result']}")
        if not decls:
            if printed_ax != "n/a":
                fail(f"Non-Lean row {row['result']} must have Ax.='n/a', got {printed_ax!r}")
        else:
            actual_codes = sorted({decl_ax_map[d] for d in decls}, key=lambda c: AX_ORDER[c])
            expected_ax = ", ".join(actual_codes)
            if printed_ax != expected_ax:
                fail(
                    f"Crosswalk axiom mismatch on {row['result']}: printed={printed_ax!r}, "
                    f"actual from axcheck.log={expected_ax!r}"
                )

    sub_lines = sum(len(p.read_text(encoding="utf-8").splitlines()) for p in (LEAN_DIR / "SeamIsotropy").glob("*.lean"))
    root_lines = len((LEAN_DIR / "SeamIsotropy.lean").read_text(encoding="utf-8").splitlines())
    if sub_lines != EXPECTED_SUB_LINES or root_lines != EXPECTED_ROOT_LINES:
        fail(f"Lean line count mismatch: sub={sub_lines} (exp {EXPECTED_SUB_LINES}), root={root_lines} (exp {EXPECTED_ROOT_LINES})")
    return sweep_digest


def verify_snapshot_against_manifest(
    sections: dict[str, str],
    manifest: dict[str, object],
    axcheck_text: str | None = None,
    axcheck_lean_text: str | None = None,
    paper_md_text: str | None = None,
    paper_md_path: Path = PAPER_MD_PATH,
    paper_tex_text: str | None = None,
    paper_tex_path: Path = PAPER_TEX_PATH,
    bib_text: str | None = None,
    bib_path: Path = REFERENCES_BIB_PATH,
    readme_text: str | None = None,
    readme_path: Path = README_PATH,
    lean_source_digests: dict[str, str] | None = None,
) -> None:
    required_keys = {
        "tables",
        "math_blocks",
        "claims",
        "figures",
        "crosswalk_decls",
        "crosswalk_rows",
        "md_sig",
        "aux_digests",
        "axcheck_sweep_digest",
        "lean_source_digests",
    }
    if set(manifest.keys()) != required_keys:
        fail(f"Manifest key mismatch: got {sorted(manifest.keys())}, expected {sorted(required_keys)}")
    snap = build_snapshot(
        sections,
        paper_md_text=paper_md_text,
        paper_md_path=paper_md_path,
        paper_tex_text=paper_tex_text,
        paper_tex_path=paper_tex_path,
        bib_text=bib_text,
        bib_path=bib_path,
        readme_text=readme_text,
        readme_path=readme_path,
    )
    sweep_digest = verify_against_sources(snap, axcheck_text=axcheck_text, axcheck_lean_text=axcheck_lean_text)
    snap["axcheck_sweep_digest"] = sweep_digest
    snap["lean_source_digests"] = (
        compute_lean_source_digests() if lean_source_digests is None else lean_source_digests
    )
    for k in required_keys:
        if snap[k] != manifest[k]:
            fail(f"Manifest mismatch on section {k!r}")


def run_mutations(
    sections: dict[str, str],
    manifest: dict[str, object],
    paper_md_path: Path = PAPER_MD_PATH,
    paper_tex_path: Path = PAPER_TEX_PATH,
    bib_path: Path = REFERENCES_BIB_PATH,
    readme_path: Path = README_PATH,
) -> None:
    ax_orig = AXCHECK_LOG_PATH.read_text(encoding="utf-8")
    ax_lean_orig = AXCHECK_LEAN_PATH.read_text(encoding="utf-8")
    md_orig = paper_md_path.read_text(encoding="utf-8")
    tex_orig = paper_tex_path.read_text(encoding="utf-8")
    bib_orig = bib_path.read_text(encoding="utf-8")
    readme_orig = readme_path.read_text(encoding="utf-8")

    text_mutations: list[tuple[str, str, str, str]] = [
        (
            "cell-swap-n7-atlas",
            "03_self_dual_op5.tex",
            "$O_{7.10}$ & $G_2(2)$ octonion & $13{,}545{,}799{,}680$ & $0$ & $7$ & $15$ & $19$ & $19$ & $4$ & $0$ & $3$ & $2(63)$ & $c_{20,5}$ (codim $2$) \\\\",
            "$O_{7.10}$ & $G_2(2)$ octonion & $13{,}545{,}799{,}680$ & $0$ & $7$ & $15$ & $19$ & $17$ & $4$ & $0$ & $3$ & $2(63)$ & $c_{20,5}$ (codim $2$) \\\\",
        ),
        (
            "cell-swap-n7-flmw",
            "03_self_dual_op5.tex",
            "$O_{7.10}$ & $G_2(2)$ octonion & $13{,}545{,}799{,}680$ & $0$ & $7$ & $15$ & $19$ & $19$ & $4$ & $0$ & $3$ & $2(63)$ & $c_{20,5}$ (codim $2$) \\\\",
            "$O_{7.10}$ & $G_2(2)$ octonion & $13{,}545{,}799{,}680$ & $0$ & $7$ & $15$ & $17$ & $19$ & $4$ & $0$ & $3$ & $2(63)$ & $c_{20,5}$ (codim $2$) \\\\",
        ),
        (
            "cell-swap-n7-witness-code",
            "03_self_dual_op5.tex",
            "$O_{7.10}$ & $G_2(2)$ octonion & $13{,}545{,}799{,}680$ & $0$ & $7$ & $15$ & $19$ & $19$ & $4$ & $0$ & $3$ & $2(63)$ & $c_{20,5}$ (codim $2$) \\\\",
            "$O_{7.10}$ & $G_2(2)$ octonion & $13{,}545{,}799{,}680$ & $0$ & $7$ & $15$ & $19$ & $19$ & $4$ & $0$ & $3$ & $2(63)$ & $c_{20,6}$ (codim $2$) \\\\",
        ),
        (
            "cell-swap-witness-top-table",
            "07_op4_chromatic_ancilla.tex",
            "Witness~A (double-CCZ) & $5$ & $1$ & $4$ & $12$ & $11$ & $64$",
            "Witness~A (double-CCZ) & $5$ & $1$ & $4$ & $13$ & $11$ & $64$",
        ),
        (
            "cell-swap-census-f7-spec",
            "03_self_dual_op5.tex",
            "$\\{2:13,\\; 4:82,\\; 6:32\\}$",
            "$\\{2:13,\\; 4:74,\\; 6:40\\}$",
        ),
        (
            "row-swap-census",
            "03_self_dual_op5.tex",
            "$10$ & $22$ & $g_{22}$ & Equal-coord.\\ subtracted Golay $\\overline{T}_{g_{22}}$ & $21$ & $0$ & $\\{4:77,\\; 6:330,\\; 8:616\\}$ \\\\\n$11$ & $24$ & $\\mathcal{G}_{24}$ & Extended Golay cubic $\\overline{T}_{\\mathcal{G}_{24}}$ & $23$ & $0$ & $\\{6:759,\\; 10:1288\\}$ \\\\",
            "$11$ & $24$ & $\\mathcal{G}_{24}$ & Extended Golay cubic $\\overline{T}_{\\mathcal{G}_{24}}$ & $23$ & $0$ & $\\{6:759,\\; 10:1288\\}$ \\\\\n$10$ & $22$ & $g_{22}$ & Equal-coord.\\ subtracted Golay $\\overline{T}_{g_{22}}$ & $21$ & $0$ & $\\{4:77,\\; 6:330,\\; 8:616\\}$ \\\\",
        ),
        (
            "header-swap-ancilla",
            "07_op4_chromatic_ancilla.tex",
            "$t_{\\mathrm{anc}}$ & $X$-first words & $X$-first $\\Cliff_3$ & $Z$-first $\\Cliff_3$ & Cubic subs. & $\\max \\delta$ & $\\max \\delta_{\\mathrm{cubic}}$ & $\\max(\\delta - t_{\\mathrm{anc}})$ \\\\",
            "$t_{\\mathrm{anc}}$ & $X$-first $\\Cliff_3$ & $X$-first words & $Z$-first $\\Cliff_3$ & Cubic subs. & $\\max \\delta$ & $\\max \\delta_{\\mathrm{cubic}}$ & $\\max(\\delta - t_{\\mathrm{anc}})$ \\\\",
        ),
        (
            "cell-swap-ancilla-zfirst",
            "07_op4_chromatic_ancilla.tex",
            "$7$ & $728$ & $706$ & $1{,}140$ & $223$ & $5$ & $3$ & $-2$ \\\\",
            "$7$ & $728$ & $706$ & $1{,}141$ & $223$ & $5$ & $3$ & $-2$ \\\\",
        ),
        (
            "cell-swap-ancilla-excess",
            "07_op4_chromatic_ancilla.tex",
            "$7$ & $728$ & $706$ & $1{,}140$ & $223$ & $5$ & $3$ & $-2$ \\\\",
            "$7$ & $728$ & $706$ & $1{,}140$ & $223$ & $5$ & $3$ & $-1$ \\\\",
        ),
        (
            "inequality-flip-slice-weight",
            "04_line_cubic_slice_rank.tex",
            "\\wt(Y a) \\ge \\rk_{\\F_2} T(a) + 2 \\ge 4",
            "\\wt(Y a) \\le \\rk_{\\F_2} T(a) + 2 \\ge 4",
        ),
        (
            "inequality-flip-h3-bound",
            "05_op4_wire_rank_stratum31.tex",
            "\\delta(\\kappa) \\le \\Nker",
            "\\delta(\\kappa) \\ge \\Nker",
        ),
        (
            "coord-mutation-fig2",
            "04_line_cubic_slice_rank.tex",
            "(8,57)",
            "(8,55)",
        ),
        (
            "label-mutation-fig1",
            "03_self_dual_op5.tex",
            "append $0$ row ($k = 0$)",
            "append $1$ row ($k = 0$)",
        ),
        (
            "label-mutation-fig3",
            "05_op4_wire_rank_stratum31.tex",
            "adds $K_v$ mod $2$",
            "adds $K_v$ mod $4$",
        ),
        (
            "bound-mutation-stratum41",
            "06_op4_stratum41.tex",
            "t \\ge 2\\nu(U) + 2",
            "t \\ge 2\\nu(U) + 3",
        ),
        (
            "bound-mutation-k2-slack",
            "06_op4_stratum41.tex",
            "\\delta(\\kappa) \\le \\Nker + 2",
            "\\delta(\\kappa) \\le \\Nker + 3",
        ),
        (
            "audit-mutation-1086",
            "07_op4_chromatic_ancilla.tex",
            "$1{,}086$ canonical $X$-first non-commuting Pauli words",
            "$1{,}085$ canonical $X$-first non-commuting Pauli words",
        ),
        (
            "theorem-body-mutation",
            "03_self_dual_op5.tex",
            "is an even nonnegative integer.",
            "is an odd nonnegative integer.",
        ),
        (
            "proof-body-mutation",
            "04_line_cubic_slice_rank.tex",
            "cancels $e_2$ and no other vector",
            "cancels $e_1$ and no other vector",
        ),
        (
            "crosswalk-status-mutation",
            "A_artifact_map.tex",
            "& K &",
            "& R &",
        ),
    ]

    passed = 0
    for name, fname, old, new in text_mutations:
        if old not in sections[fname]:
            fail(f"Mutation setup error ({name}): pattern not found in {fname}")
        mut_sec = dict(sections)
        mut_sec[fname] = mut_sec[fname].replace(old, new, 1)
        rejected = False
        try:
            verify_snapshot_against_manifest(
                mut_sec,
                manifest,
                axcheck_text=ax_orig,
                axcheck_lean_text=ax_lean_orig,
                paper_md_text=md_orig,
                paper_tex_text=tex_orig,
                bib_text=bib_orig,
                readme_text=readme_orig,
            )
        except RuntimeError:
            rejected = True
        if not rejected:
            fail(f"Mutation FAILED TO REJECT: {name}")
        passed += 1

    # Axiom log & Lean audit mutations
    ax_mutations: list[tuple[str, str, str]] = [
        ("ax-inject-choice", ax_orig.replace("does not depend on any axioms", "depends on axioms: [Classical.choice]", 1), ax_lean_orig),
        ("ax-swap-lines", "\n".join([ax_orig.splitlines()[1], ax_orig.splitlines()[0]] + ax_orig.splitlines()[2:]), ax_lean_orig),
        ("ax-truncate", "\n".join(ax_orig.splitlines()[:-1]), ax_lean_orig),
        ("ax-lean-mismatch", ax_orig, ax_lean_orig.replace("#print axioms SeamIsotropy.Mat\n", "", 1)),
        ("ax-sweep-body-tamper", ax_orig, ax_lean_orig.replace("← Lean.collectAxioms name", "← Lean.collectAxioms name -- tamper", 1)),
        ("ax-import-drop", ax_orig, ax_lean_orig.replace("import SeamIsotropy\n", "", 1)),
    ]
    for name, m_ax, m_lean in ax_mutations:
        rejected = False
        try:
            verify_snapshot_against_manifest(
                sections,
                manifest,
                axcheck_text=m_ax,
                axcheck_lean_text=m_lean,
                paper_md_text=md_orig,
                paper_tex_text=tex_orig,
                bib_text=bib_orig,
                readme_text=readme_orig,
            )
        except RuntimeError:
            rejected = True
        if not rejected:
            fail(f"Mutation FAILED TO REJECT: {name}")
        passed += 1

    # Markdown sync mutations
    md_mutations: list[tuple[str, str, str]] = [
        ("md-corrupt-cli-flag", "run_all.py --verify", "run_all.py –verify"),
        ("md-unexpanded-macro", "Fact 7.4", "Fact~\\ref{fact:ancilla_audit}"),
        ("md-corrupt-table-pipe", "| 10 | 22 | $g_{22}$ |", "| 10 | 22 | $g_{22}$ | extra |"),
        ("md-drop-proof", "*Proof.*", "Proof."),
    ]
    for name, old, new in md_mutations:
        if old not in md_orig:
            fail(f"Markdown mutation setup error ({name}): pattern not found")
        m_md = md_orig.replace(old, new, 1)
        rejected = False
        try:
            verify_snapshot_against_manifest(
                sections,
                manifest,
                axcheck_text=ax_orig,
                axcheck_lean_text=ax_lean_orig,
                paper_md_text=m_md,
                paper_tex_text=tex_orig,
                bib_text=bib_orig,
                readme_text=readme_orig,
            )
        except RuntimeError:
            rejected = True
        if not rejected:
            fail(f"Mutation FAILED TO REJECT: {name}")
        passed += 1

    # Auxiliary source (paper.tex, references.bib, README.md) tamper checks
    aux_mutations: list[tuple[str, dict[str, str]]] = [
        ("paper-tex-tamper", {"paper_tex_text": tex_orig + "\n% tamper\n"}),
        ("bib-tamper", {"bib_text": bib_orig + "\n% tamper\n"}),
        ("readme-tamper", {"readme_text": readme_orig + "\n<!-- tamper -->\n"}),
    ]
    for name, overrides in aux_mutations:
        rejected = False
        try:
            verify_snapshot_against_manifest(
                sections,
                manifest,
                axcheck_text=ax_orig,
                axcheck_lean_text=ax_lean_orig,
                paper_md_text=md_orig,
                paper_tex_text=overrides.get("paper_tex_text", tex_orig),
                bib_text=overrides.get("bib_text", bib_orig),
                readme_text=overrides.get("readme_text", readme_orig),
            )
        except RuntimeError:
            rejected = True
        if not rejected:
            fail(f"Mutation FAILED TO REJECT: {name}")
        passed += 1

    # Lean source-file digest tamper check
    lean_digs = compute_lean_source_digests()
    mut_lean_digs = dict(lean_digs)
    mut_lean_digs["SeamIsotropy/BitSpace.lean"] = "0" * 64
    rejected = False
    try:
        verify_snapshot_against_manifest(
            sections,
            manifest,
            axcheck_text=ax_orig,
            axcheck_lean_text=ax_lean_orig,
            paper_md_text=md_orig,
            paper_tex_text=tex_orig,
            bib_text=bib_orig,
            readme_text=readme_orig,
            lean_source_digests=mut_lean_digs,
        )
    except RuntimeError:
        rejected = True
    if not rejected:
        fail("Mutation FAILED TO REJECT: lean-source-tamper")
    passed += 1

    print(f"MUTATION SUITE PASS: {passed}/{passed} in-memory mutations rejected (zero disk writes)")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-manifest", action="store_true", help="Write number_manifest.json from current paper sources")
    parser.add_argument("--mutate", action="store_true", help="Run in-memory adversarial mutation suite after verifying")
    parser.add_argument("--paper-dir", type=Path, default=None, help="Override paper/ directory (for immutable staged builds)")
    args = parser.parse_args()

    pdir = args.paper_dir.resolve() if args.paper_dir is not None else PAPER_DIR
    sdir = pdir / "sections"
    mpath = pdir / "number_manifest.json"
    mdpath = pdir / "paper.md"
    texpath = pdir / "paper.tex"
    bibpath = pdir / "references.bib"
    rmpath = README_PATH

    sections = load_sections(sdir)
    if args.write_manifest:
        snap = build_snapshot(
            sections,
            paper_md_path=mdpath,
            paper_tex_path=texpath,
            bib_path=bibpath,
            readme_path=rmpath,
        )
        snap["axcheck_sweep_digest"] = verify_against_sources(snap)
        snap["lean_source_digests"] = compute_lean_source_digests()
        mpath.write_text(json.dumps(snap, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
        print(
            f"MANIFEST WRITTEN: {mpath} ({len(snap['tables'])} tables, {len(snap['math_blocks'])} math_blocks, "
            f"{len(snap['claims'])} claims, {len(snap['figures'])} figures, {len(snap['crosswalk_decls'])} Lean decls)"
        )
        return 0

    if not mpath.exists():
        fail(f"Missing manifest: {mpath}")
    manifest = json.loads(mpath.read_text(encoding="utf-8"))
    verify_snapshot_against_manifest(
        sections,
        manifest,
        paper_md_path=mdpath,
        paper_tex_path=texpath,
        bib_path=bibpath,
        readme_path=rmpath,
    )
    print(
        f"NUMBER GATE PASS: {len(manifest['tables'])} tables, {len(manifest['math_blocks'])} math_blocks, "
        f"{len(manifest['claims'])} claims, {len(manifest['figures'])} figures, {len(manifest['crosswalk_decls'])} Lean decls, "
        f"paper.md verified ({manifest['md_sig']['results']} results, {manifest['md_sig']['proofs']} proofs)"
    )
    if args.mutate:
        run_mutations(
            sections,
            manifest,
            paper_md_path=mdpath,
            paper_tex_path=texpath,
            bib_path=bibpath,
            readme_path=rmpath,
        )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except RuntimeError as exc:
        print(f"NUMBER GATE FAIL: {exc}", file=sys.stderr)
        raise SystemExit(1)
