#!/usr/bin/env python3
"""Deterministic temp-directory atomic builder and physical-xref PDF 1.7 AST verifier.

Modes:
  1. Release publish (default, requires --lint PATH or PAPER_LINT_SCRIPT):
     Creates one immutable temporary source snapshot and runs paper/verify_paper_numbers.py
     --paper-dir <stage> --mutate, compiles twice from that same snapshot in fresh temporary
     directories with pinned SOURCE_DATE_EPOCH and FORCE_SOURCE_DATE=1, verifies
     byte-identical PDF SHA-256 across both runs, verifies zero LaTeX/BibTeX warnings,
     strict pdffonts embedding, physical startxref + active xref + recursive-descent PDF
     AST validation, generic path-leak checks, and strict prose linting (default and
     --exposition-sections 1-8) against the same staged snapshot, then atomically publishes
     paper/paper.pdf via os.replace.
  2. Read-only verification (--compile-only):
     Runs the full number/mutation gate, double deterministic compile, log/font/PDF AST
     structure checks (and strict prose lint when --lint or PAPER_LINT_SCRIPT is set),
     and verifies byte-identical equality with committed paper/paper.pdf WITHOUT writing
     or replacing paper/paper.pdf.
  3. Structural & CLI guardrail self-test (--self-test):
     Runs in-memory adversarial mutations against committed paper/paper.pdf, font parser,
     text leak scanner, and CLI path guardrails (zero disk writes).
  4. Draft bootstrap (--bootstrap-out PATH outside paper/):
     Skips manifest gate and strict lint; writes only to PATH (refuses any path in paper/).

Usage:
  python -B -X utf8 paper/build_paper.py --self-test
  python -B -X utf8 paper/build_paper.py --compile-only
  python -B -X utf8 paper/build_paper.py --lint PATH_TO_LINTER [--keep-log EXT_DIR]
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import zlib
from dataclasses import dataclass
from pathlib import Path
from typing import Any

PAPER_DIR = Path(__file__).resolve().parent
TARGET_PDF = PAPER_DIR / "paper.pdf"
SOURCE_DATE_EPOCH = "1797638400"

# Exact expected PDF structural counts (pinned for the released 48-page manuscript)
EXPECTED_PAGES = 48
EXPECTED_OUTLINE_ITEMS = 31
EXPECTED_NAMED_DESTS = 239
EXPECTED_PAGE_GOTOS = 361
EXPECTED_URI_LINKS = 35
EXPECTED_NAMED_REFS = 392
EXPECTED_OUTLINE_DESTS: tuple[bytes, ...] = (
    b"section.1", b"subsection.1.1",
    b"section.2", b"subsection.2.1", b"subsection.2.2", b"subsection.2.3",
    b"section.3", b"subsection.3.1", b"subsection.3.2", b"subsection.3.3",
    b"section.4", b"subsection.4.1", b"subsection.4.2", b"subsection.4.3",
    b"section.5", b"subsection.5.1", b"subsection.5.2", b"subsection.5.3",
    b"section.6", b"subsection.6.1", b"subsection.6.2", b"subsection.6.3",
    b"section.7", b"subsection.7.1", b"subsection.7.2",
    b"section.8",
    b"appendix.A", b"subsection.A.1", b"subsection.A.2", b"subsection.A.3",
    b"section*.3",
)

# Strictly generic forbidden path / placeholder pattern (both Windows slash styles & Unix roots)
FORBIDDEN_TEXT_RE = re.compile(
    r"(?:(?<![A-Za-z0-9_])[A-Za-z]:[/\\][^\s\"'<>|]+|/(?:Users|home|tmp|var|opt|root)/|file:///|\bTBD\b|\bFIXME\b|\bTODO\b)"
)

PDFFONTS_ROW_RE = re.compile(
    r"^(?P<name>\S+)\s+"
    r"(?P<type>Type 1C \(OT\)|Type 1C|Type 1|TrueType \(OT\)|TrueType|"
    r"CID Type 0C \(OT\)|CID Type 0C|CID Type 0|CID TrueType \(OT\)|CID TrueType|Type 3)\s+"
    r"(?P<enc>\S+(?:\s+\S+)*?)\s+"
    r"(?P<emb>yes|no)\s+(?P<sub>yes|no)\s+(?P<uni>yes|no)\s+"
    r"(?P<oid>\d+)\s+(?P<gen>\d+)$"
)


def fail(msg: str) -> None:
    raise RuntimeError(msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def is_inside_dir(path: Path, parent: Path) -> bool:
    rp = path.resolve()
    rd = parent.resolve()
    return rp == rd or rd in rp.parents


def resolve_lint_path(cli_lint: Path | None) -> Path | None:
    if cli_lint is not None:
        return cli_lint
    env_lint = os.environ.get("PAPER_LINT_SCRIPT", "").strip()
    if env_lint:
        return Path(env_lint)
    return None


def validate_cli_options(
    keep_log: Path | None,
    bootstrap_out: Path | None,
    compile_only: bool,
    lint_path: Path | None,
) -> None:
    if bootstrap_out is not None and compile_only:
        fail("--bootstrap-out cannot be combined with --compile-only")
    if keep_log is not None and is_inside_dir(keep_log, PAPER_DIR):
        fail("--keep-log destination must lie strictly outside paper/")
    if bootstrap_out is not None and is_inside_dir(bootstrap_out, PAPER_DIR):
        fail("--bootstrap-out cannot target any path inside paper/")
    if bootstrap_out is None and not compile_only:
        if lint_path is None:
            fail(
                "Release publish requires --lint PATH or PAPER_LINT_SCRIPT "
                "(use --compile-only to verify paper/paper.pdf without overwriting)"
            )
        if not lint_path.is_file():
            fail(f"Prose linter script not found: {lint_path}")
    elif lint_path is not None and not lint_path.is_file():
        fail(f"Prose linter script not found: {lint_path}")


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str], label: str) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    if proc.returncode != 0:
        tail = "\n".join((proc.stdout + "\n" + proc.stderr).splitlines()[-40:])
        fail(f"{label} failed (rc={proc.returncode}):\n{tail}")
    return proc


def stage_snapshot(src_dir: Path, dst_dir: Path) -> None:
    """Copy paper sources and manifest into one immutable temporary snapshot directory."""
    shutil.copy2(src_dir / "paper.tex", dst_dir / "paper.tex")
    shutil.copy2(src_dir / "references.bib", dst_dir / "references.bib")
    shutil.copytree(src_dir / "sections", dst_dir / "sections")
    for aux_name in ("number_manifest.json", "paper.md"):
        src_f = src_dir / aux_name
        if src_f.is_file():
            shutil.copy2(src_f, dst_dir / aux_name)


def copy_staged_to_build(stage_dir: Path, work_dir: Path) -> None:
    shutil.copy2(stage_dir / "paper.tex", work_dir / "paper.tex")
    shutil.copy2(stage_dir / "references.bib", work_dir / "references.bib")
    shutil.copytree(stage_dir / "sections", work_dir / "sections")


def compile_once(stage_dir: Path, work_dir: Path, env: dict[str, str]) -> tuple[Path, str, str]:
    copy_staged_to_build(stage_dir, work_dir)
    pdflatex = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "paper.tex"]
    run_cmd(pdflatex, work_dir, env, "pdflatex pass 1")
    run_cmd(["bibtex", "paper"], work_dir, env, "bibtex")
    run_cmd(pdflatex, work_dir, env, "pdflatex pass 2")
    aux_before = (work_dir / "paper.aux").read_text(encoding="utf-8", errors="replace")
    run_cmd(pdflatex, work_dir, env, "pdflatex pass 3")
    aux_after = (work_dir / "paper.aux").read_text(encoding="utf-8", errors="replace")
    if aux_before != aux_after:
        aux_before = aux_after
        run_cmd(pdflatex, work_dir, env, "pdflatex pass 4")
        aux_after = (work_dir / "paper.aux").read_text(encoding="utf-8", errors="replace")
        if aux_before != aux_after:
            fail("paper.aux did not stabilize after 4 pdflatex passes")
    pdf_path = work_dir / "paper.pdf"
    log_text = (work_dir / "paper.log").read_text(encoding="utf-8", errors="replace")
    blg_text = (work_dir / "paper.blg").read_text(encoding="utf-8", errors="replace")
    return pdf_path, log_text, blg_text


def validate_extracted_text(text: str) -> None:
    if not text.strip():
        fail("Extracted PDF text is empty")
    if "??" in text:
        fail("Extracted PDF text contains '??' token")
    m = FORBIDDEN_TEXT_RE.search(text)
    if m:
        fail(f"Extracted PDF text contains forbidden path/placeholder token: {m.group(0)!r}")


def validate_pdffonts_output(stdout: str) -> int:
    lines = [ln for ln in stdout.splitlines() if ln.strip()]
    sep_idx = -1
    for idx, ln in enumerate(lines):
        if re.match(r"^-{4,}", ln):
            sep_idx = idx
            break
    if sep_idx < 1:
        fail("Malformed pdffonts output: missing header/separator rows")
    hdr_tokens = lines[sep_idx - 1].split()
    if hdr_tokens != ["name", "type", "encoding", "emb", "sub", "uni", "object", "ID"]:
        fail(f"Malformed pdffonts header row: {lines[sep_idx - 1]!r}")
    font_rows = lines[sep_idx + 1 :]
    if not font_rows:
        fail("Malformed pdffonts output: zero fonts listed")
    for line in font_rows:
        m = PDFFONTS_ROW_RE.match(line.strip())
        if not m:
            fail(f"Malformed or fabricated pdffonts row: {line!r}")
        if m.group("type") == "Type 3":
            fail(f"Type 3 font detected: {line}")
        if m.group("emb") != "yes":
            fail(f"Unembedded font detected (emb={m.group('emb')!r}): {line}")
    return len(font_rows)


# ---------------------------------------------------------------------------
# Physical-xref loader & recursive-descent PDF 1.7 AST parser
# ---------------------------------------------------------------------------

_PDF_WHITESPACE = frozenset(b"\x00\t\n\x0c\r ")
_PDF_DELIMITERS = frozenset(b"()<>[]{}/%")
_PDF_SEP = _PDF_WHITESPACE | _PDF_DELIMITERS


@dataclass(frozen=True)
class PdfName:
    value: str


@dataclass(frozen=True)
class PdfString:
    value: bytes


@dataclass(frozen=True)
class PdfRef:
    num: int
    gen: int


@dataclass(frozen=True)
class PdfArray:
    items: tuple[Any, ...]


@dataclass(frozen=True)
class PdfDict:
    entries: dict[str, Any]

    def get(self, key: str, default: Any = None) -> Any:
        return self.entries.get(key, default)

    def __contains__(self, key: str) -> bool:
        return key in self.entries

    def __getitem__(self, key: str) -> Any:
        return self.entries[key]


@dataclass(frozen=True)
class PdfStream:
    dictionary: PdfDict
    data: bytes


class PdfParser:
    """Recursive-descent PDF 1.7 value parser operating on raw bytes."""

    def __init__(self, data: bytes, pos: int = 0) -> None:
        self.data = data
        self.n = len(data)
        self.pos = pos

    def skip_ws_and_comments(self) -> None:
        d, n, i = self.data, self.n, self.pos
        while i < n:
            b = d[i]
            if b in _PDF_WHITESPACE:
                i += 1
            elif b == 0x25:
                i += 1
                while i < n and d[i] not in (0x0A, 0x0D):
                    i += 1
            else:
                break
        self.pos = i

    def peek_word(self) -> bytes:
        self.skip_ws_and_comments()
        d, n, i = self.data, self.n, self.pos
        j = i
        while j < n and d[j] not in _PDF_SEP:
            j += 1
        return d[i:j]

    def read_word(self) -> bytes:
        self.skip_ws_and_comments()
        d, n, i = self.data, self.n, self.pos
        j = i
        while j < n and d[j] not in _PDF_SEP:
            j += 1
        self.pos = j
        return d[i:j]

    def parse_name(self) -> PdfName:
        if self.data[self.pos] != 0x2F:
            fail(f"Expected '/' at offset {self.pos}")
        self.pos += 1
        out = bytearray()
        d, n = self.data, self.n
        while self.pos < n and d[self.pos] not in _PDF_SEP:
            b = d[self.pos]
            if b == 0x23 and self.pos + 2 < n:
                hex_part = d[self.pos + 1 : self.pos + 3]
                try:
                    out.append(int(hex_part, 16))
                    self.pos += 3
                    continue
                except ValueError:
                    pass
            out.append(b)
            self.pos += 1
        if not out:
            fail(f"Empty PDF name at byte offset {self.pos}")
        return PdfName(out.decode("latin-1"))

    def parse_literal_string(self) -> PdfString:
        if self.data[self.pos] != 0x28:
            fail(f"Expected '(' at offset {self.pos}")
        self.pos += 1
        depth = 1
        out = bytearray()
        d, n = self.data, self.n
        esc_map = {
            ord("n"): 0x0A,
            ord("r"): 0x0D,
            ord("t"): 0x09,
            ord("b"): 0x08,
            ord("f"): 0x0C,
            ord("("): 0x28,
            ord(")"): 0x29,
            ord("\\"): 0x5C,
        }
        while self.pos < n and depth > 0:
            b = d[self.pos]
            self.pos += 1
            if b == 0x5C:
                if self.pos >= n:
                    fail("Unterminated escape in PDF literal string")
                nb = d[self.pos]
                self.pos += 1
                if nb in esc_map:
                    out.append(esc_map[nb])
                elif nb == 0x0D:
                    if self.pos < n and d[self.pos] == 0x0A:
                        self.pos += 1
                elif nb == 0x0A:
                    pass
                elif 0x30 <= nb <= 0x37:
                    oct_digits = [nb - 0x30]
                    for _ in range(2):
                        if self.pos < n and 0x30 <= d[self.pos] <= 0x37:
                            oct_digits.append(d[self.pos] - 0x30)
                            self.pos += 1
                        else:
                            break
                    val = 0
                    for od in oct_digits:
                        val = (val << 3) | od
                    out.append(val & 0xFF)
                else:
                    out.append(nb)
            elif b == 0x28:
                depth += 1
                out.append(b)
            elif b == 0x29:
                depth -= 1
                if depth > 0:
                    out.append(b)
            else:
                out.append(b)
        if depth != 0:
            fail("Unterminated PDF literal string")
        return PdfString(bytes(out))

    def parse_hex_string(self) -> PdfString:
        if self.data[self.pos] != 0x3C:
            fail(f"Expected '<' at offset {self.pos}")
        self.pos += 1
        d, n = self.data, self.n
        hex_chars = bytearray()
        while self.pos < n and d[self.pos] != 0x3E:
            b = d[self.pos]
            self.pos += 1
            if b in _PDF_WHITESPACE:
                continue
            hex_chars.append(b)
        if self.pos >= n or d[self.pos] != 0x3E:
            fail("Unterminated PDF hex string")
        self.pos += 1
        if len(hex_chars) % 2 == 1:
            hex_chars.append(ord("0"))
        try:
            return PdfString(bytes.fromhex(hex_chars.decode("ascii")))
        except ValueError as exc:
            fail(f"Invalid PDF hex string: {exc}")
            raise

    def parse_array(self) -> PdfArray:
        if self.data[self.pos] != 0x5B:
            fail(f"Expected '[' at offset {self.pos}")
        self.pos += 1
        items: list[Any] = []
        while True:
            self.skip_ws_and_comments()
            if self.pos >= self.n:
                fail("Unterminated PDF array")
            if self.data[self.pos] == 0x5D:
                self.pos += 1
                return PdfArray(tuple(items))
            items.append(self.parse_value())

    def parse_dict(self) -> PdfDict:
        if self.data[self.pos : self.pos + 2] != b"<<":
            fail(f"Expected '<<' at offset {self.pos}")
        self.pos += 2
        entries: dict[str, Any] = {}
        while True:
            self.skip_ws_and_comments()
            if self.pos + 1 >= self.n:
                fail("Unterminated PDF dictionary")
            if self.data[self.pos : self.pos + 2] == b">>":
                self.pos += 2
                return PdfDict(entries)
            key = self.parse_value()
            if not isinstance(key, PdfName):
                fail(f"Non-name PDF dictionary key: {key!r}")
            if key.value in entries:
                fail(f"Duplicate key /{key.value} in PDF dictionary")
            val = self.parse_value()
            entries[key.value] = val

    def parse_value(self) -> Any:
        self.skip_ws_and_comments()
        if self.pos >= self.n:
            fail("Unexpected EOF while parsing PDF value")
        d = self.data
        b = d[self.pos]
        if b == 0x2F:
            return self.parse_name()
        if b == 0x28:
            return self.parse_literal_string()
        if b == 0x3C:
            if self.pos + 1 < self.n and d[self.pos + 1] == 0x3C:
                return self.parse_dict()
            return self.parse_hex_string()
        if b == 0x5B:
            return self.parse_array()

        w = self.read_word()
        if not w:
            fail(f"Unexpected delimiter {chr(d[self.pos])!r} at offset {self.pos}")
        if w == b"true":
            return True
        if w == b"false":
            return False
        if w == b"null":
            return None
        if re.fullmatch(rb"[+-]?\d+", w):
            ival = int(w)
            saved = self.pos
            w2 = self.read_word()
            if re.fullmatch(rb"\d+", w2):
                w3 = self.read_word()
                if w3 == b"R":
                    return PdfRef(ival, int(w2))
            self.pos = saved
            return ival
        if re.fullmatch(rb"[+-]?(?:\d+\.\d*|\.\d+)", w):
            return w.decode("ascii")
        fail(f"Unexpected PDF token {w!r} at offset {self.pos}")


def _parse_indirect_object_at(pdf_bytes: bytes, offset: int, expected_num: int, expected_gen: int) -> Any:
    if offset <= 0 or offset >= len(pdf_bytes):
        fail(f"Out-of-range xref byte offset {offset} for object {expected_num} {expected_gen}")
    p = PdfParser(pdf_bytes, offset)
    num_b = p.read_word()
    gen_b = p.read_word()
    kw = p.read_word()
    if not (re.fullmatch(rb"\d+", num_b) and re.fullmatch(rb"\d+", gen_b) and kw == b"obj"):
        fail(f"Invalid indirect object header at offset {offset} (expected {expected_num} {expected_gen} obj)")
    if int(num_b) != expected_num or int(gen_b) != expected_gen:
        fail(
            f"Indirect object header mismatch at offset {offset}: "
            f"got {int(num_b)} {int(gen_b)}, expected {expected_num} {expected_gen}"
        )
    val = p.parse_value()
    n = len(pdf_bytes)
    if p.peek_word() == b"stream":
        if not isinstance(val, PdfDict):
            fail(f"Stream object {expected_num} header is not a dictionary")
        p.read_word()
        if p.pos < n and pdf_bytes[p.pos] == 0x0D:
            p.pos += 1
        if p.pos < n and pdf_bytes[p.pos] == 0x0A:
            p.pos += 1
        stream_start = p.pos
        length_val = val.get("Length")
        if isinstance(length_val, int) and length_val >= 0 and stream_start + length_val <= n:
            stream_data = pdf_bytes[stream_start : stream_start + length_val]
            p.pos = stream_start + length_val
            if p.peek_word() == b"endstream":
                p.read_word()
            else:
                m_es = re.search(rb"\r?\n?endstream\b", pdf_bytes[stream_start:])
                if not m_es:
                    fail(f"Stream object {expected_num} missing endstream")
                stream_data = pdf_bytes[stream_start : stream_start + m_es.start()]
                p.pos = stream_start + m_es.end()
        else:
            m_es = re.search(rb"\r?\n?endstream\b", pdf_bytes[stream_start:])
            if not m_es:
                fail(f"Stream object {expected_num} missing endstream")
            stream_data = pdf_bytes[stream_start : stream_start + m_es.start()]
            p.pos = stream_start + m_es.end()
        val = PdfStream(val, stream_data)
    end_kw = p.read_word()
    if end_kw != b"endobj":
        fail(f"Object {expected_num} missing endobj (got {end_kw!r})")
    return val


def _decode_xref_stream_entries(
    xref_stream: PdfStream,
) -> tuple[dict[int, tuple[int, int]], dict[int, tuple[int, int]]]:
    d = xref_stream.dictionary
    if d.get("Type") != PdfName("XRef"):
        fail("Expected /Type /XRef stream")
    w_arr = d.get("W")
    size = d.get("Size")
    if not isinstance(w_arr, PdfArray) or len(w_arr.items) != 3 or not isinstance(size, int):
        fail("Malformed /XRef stream /W or /Size")
    w0, w1, w2 = w_arr.items
    if not (isinstance(w0, int) and isinstance(w1, int) and isinstance(w2, int) and w0 >= 0 and w1 >= 0 and w2 >= 0):
        fail("Malformed /XRef /W field widths")
    stride = w0 + w1 + w2
    if stride <= 0:
        fail("Zero /XRef entry stride")

    raw = xref_stream.data
    flt = d.get("Filter")
    if flt == PdfName("FlateDecode"):
        raw = zlib.decompress(raw)
    elif flt is not None:
        fail(f"Unsupported /XRef stream filter: {flt!r}")

    idx_val = d.get("Index")
    if idx_val is None:
        subsections = [(0, size)]
    elif isinstance(idx_val, PdfArray) and len(idx_val.items) % 2 == 0:
        subsections = []
        for i in range(0, len(idx_val.items), 2):
            a, b = idx_val.items[i], idx_val.items[i + 1]
            if not (isinstance(a, int) and isinstance(b, int) and a >= 0 and b >= 0):
                fail("Malformed /XRef /Index entry")
            subsections.append((a, b))
    else:
        fail("Malformed /XRef /Index array")

    direct: dict[int, tuple[int, int]] = {}
    compressed: dict[int, tuple[int, int]] = {}
    pos = 0
    for start_id, count in subsections:
        for k in range(count):
            if pos + stride > len(raw):
                fail("Truncated /XRef stream data")
            f0 = 1 if w0 == 0 else int.from_bytes(raw[pos : pos + w0], "big")
            f1 = 0 if w1 == 0 else int.from_bytes(raw[pos + w0 : pos + w0 + w1], "big")
            f2 = 0 if w2 == 0 else int.from_bytes(raw[pos + w0 + w1 : pos + stride], "big")
            pos += stride
            oid = start_id + k
            if f0 == 0:
                continue
            if f0 == 1:
                direct[oid] = (f1, f2)
            elif f0 == 2:
                compressed[oid] = (f1, f2)
            else:
                fail(f"Unknown /XRef entry type {f0} for object {oid}")
    return direct, compressed


def _load_objstm_slots(objstm: Any, objstm_num: int) -> list[tuple[int, bytes]]:
    if not isinstance(objstm, PdfStream) or objstm.dictionary.get("Type") != PdfName("ObjStm"):
        fail(f"Object {objstm_num} referenced as /ObjStm is not a /Type /ObjStm stream")
    d = objstm.dictionary
    cnt = d.get("N")
    first = d.get("First")
    if not isinstance(cnt, int) or not isinstance(first, int) or cnt < 0 or first < 0:
        fail(f"Malformed /ObjStm {objstm_num}: invalid /N or /First")
    raw = objstm.data
    flt = d.get("Filter")
    if flt == PdfName("FlateDecode"):
        raw = zlib.decompress(raw)
    elif flt is not None:
        fail(f"Unsupported /ObjStm filter {flt!r} on obj {objstm_num}")
    if first > len(raw):
        fail(f"Malformed /ObjStm {objstm_num}: /First exceeds stream length")
    hdr_tokens = raw[:first].decode("ascii").split()
    if len(hdr_tokens) != 2 * cnt:
        fail(f"Malformed /ObjStm {objstm_num}: header pair count != 2 * /N")
    pairs = [(int(hdr_tokens[2 * i]), int(hdr_tokens[2 * i + 1])) for i in range(cnt)]
    slots: list[tuple[int, bytes]] = []
    for idx, (sub_num, off) in enumerate(pairs):
        sub_start = first + off
        sub_end = first + pairs[idx + 1][1] if idx + 1 < cnt else len(raw)
        if sub_start < first or sub_end < sub_start or sub_end > len(raw):
            fail(f"Malformed /ObjStm {objstm_num}: out-of-range slice at slot {idx}")
        slots.append((sub_num, raw[sub_start:sub_end]))
    return slots


def parse_pdf_document(pdf_bytes: bytes) -> tuple[dict[tuple[int, int], Any], PdfDict]:
    if not pdf_bytes.startswith(b"%PDF-"):
        fail("Missing %PDF- header")

    tail_window = pdf_bytes[max(0, len(pdf_bytes) - 2048) :]
    m_all = list(re.finditer(rb"startxref\s+(\d+)\s+%%EOF", tail_window))
    if not m_all:
        fail("Missing startxref / %%EOF footer")
    xref_off = int(m_all[-1].group(1))
    if xref_off <= 0 or xref_off >= len(pdf_bytes):
        fail(f"Invalid startxref byte offset: {xref_off}")

    direct_inuse: dict[int, tuple[int, int]] = {}
    compressed_inuse: dict[int, tuple[int, int]] = {}
    seen_xref_offs: set[int] = set()
    primary_trailer: PdfDict | None = None

    cur_off: int | None = xref_off
    while cur_off is not None:
        if cur_off in seen_xref_offs:
            fail(f"Cycle in xref /Prev chain at offset {cur_off}")
        if cur_off <= 0 or cur_off >= len(pdf_bytes):
            fail(f"Out-of-range xref offset {cur_off}")
        seen_xref_offs.add(cur_off)
        p = PdfParser(pdf_bytes, cur_off)
        first_w = p.peek_word()
        if first_w == b"xref":
            p.read_word()
            while True:
                p.skip_ws_and_comments()
                if p.peek_word() == b"trailer":
                    break
                start_b = p.read_word()
                count_b = p.read_word()
                if not (re.fullmatch(rb"\d+", start_b) and re.fullmatch(rb"\d+", count_b)):
                    fail(f"Malformed classic xref subsection header at offset {p.pos}: {start_b!r} {count_b!r}")
                start_id = int(start_b)
                count = int(count_b)
                for k in range(count):
                    off_b = p.read_word()
                    gen_b = p.read_word()
                    flag_b = p.read_word()
                    if not (
                        re.fullmatch(rb"\d{10}", off_b)
                        and re.fullmatch(rb"\d{5}", gen_b)
                        and flag_b in (b"n", b"f")
                    ):
                        fail(f"Malformed classic xref entry for obj {start_id + k}: {off_b!r} {gen_b!r} {flag_b!r}")
                    oid = start_id + k
                    if flag_b == b"n" and oid not in direct_inuse and oid not in compressed_inuse:
                        direct_inuse[oid] = (int(off_b), int(gen_b))
            if p.read_word() != b"trailer":
                fail("Classic xref table missing trailer keyword")
            tr_val = p.parse_value()
            if not isinstance(tr_val, PdfDict):
                fail("Classic xref trailer is not a dictionary")
            if primary_trailer is None:
                primary_trailer = tr_val
            prev_val = tr_val.get("Prev")
            if prev_val is None:
                cur_off = None
            elif isinstance(prev_val, int):
                cur_off = prev_val
            else:
                fail(f"Invalid /Prev in trailer: {prev_val!r}")
        else:
            num_b = p.read_word()
            gen_b = p.read_word()
            kw = p.read_word()
            if not (re.fullmatch(rb"\d+", num_b) and re.fullmatch(rb"\d+", gen_b) and kw == b"obj"):
                fail(f"startxref offset {cur_off} points to neither 'xref' nor a valid XRef stream object")
            xobj = _parse_indirect_object_at(pdf_bytes, cur_off, int(num_b), int(gen_b))
            if not isinstance(xobj, PdfStream) or xobj.dictionary.get("Type") != PdfName("XRef"):
                fail(f"Object at startxref offset {cur_off} is not a /Type /XRef stream")
            d_ent, c_ent = _decode_xref_stream_entries(xobj)
            for oid, pair in d_ent.items():
                if oid not in direct_inuse and oid not in compressed_inuse:
                    direct_inuse[oid] = pair
            for oid, pair in c_ent.items():
                if oid not in direct_inuse and oid not in compressed_inuse:
                    compressed_inuse[oid] = pair
            if primary_trailer is None:
                primary_trailer = xobj.dictionary
            prev_val = xobj.dictionary.get("Prev")
            if prev_val is None:
                cur_off = None
            elif isinstance(prev_val, int):
                cur_off = prev_val
            else:
                fail(f"Invalid /Prev in /XRef stream: {prev_val!r}")

    if primary_trailer is None:
        fail("PDF trailer not found")
    if not direct_inuse and not compressed_inuse:
        fail("PDF xref table contains zero active in-use entries")

    objs: dict[tuple[int, int], Any] = {}
    for oid, (off, gen) in direct_inuse.items():
        if gen != 0:
            fail(f"Active xref object {oid} has non-zero generation {gen} (release profile requires gen 0)")
        objs[(oid, gen)] = _parse_indirect_object_at(pdf_bytes, off, oid, gen)

    objstm_cache: dict[int, list[tuple[int, bytes]]] = {}
    for oid, (stm_num, slot_idx) in compressed_inuse.items():
        if stm_num not in objstm_cache:
            if (stm_num, 0) not in objs:
                fail(f"Compressed object {oid} references missing /ObjStm {stm_num} 0")
            objstm_cache[stm_num] = _load_objstm_slots(objs[(stm_num, 0)], stm_num)
        slots = objstm_cache[stm_num]
        if slot_idx < 0 or slot_idx >= len(slots):
            fail(f"Compressed object {oid} has out-of-range /ObjStm {stm_num} slot index {slot_idx} (N={len(slots)})")
        slot_oid, slot_bytes = slots[slot_idx]
        if slot_oid != oid:
            fail(f"/ObjStm {stm_num} slot {slot_idx} declares object {slot_oid}, expected {oid}")
        objs[(oid, 0)] = PdfParser(slot_bytes, 0).parse_value()

    return objs, primary_trailer


def _deref(val: Any, objs: dict[tuple[int, int], Any], context: str) -> Any:
    if isinstance(val, PdfRef):
        if val.gen != 0:
            fail(f"Non-zero generation reference {val.num} {val.gen} R in {context} (release profile requires gen 0)")
        key = (val.num, val.gen)
        if key not in objs:
            fail(f"Dangling indirect reference {val.num} {val.gen} R in {context}")
        return objs[key]
    return val


_REAL_STR_RE = re.compile(r"^[+-]?(?:\d+\.\d*|\.\d+)$")


def _is_num(x: Any) -> bool:
    if isinstance(x, bool):
        return False
    if isinstance(x, int):
        return True
    if isinstance(x, str) and _REAL_STR_RE.match(x):
        return True
    return False


def _is_num_or_null(x: Any) -> bool:
    return x is None or _is_num(x)


def _validate_explicit_dest_array(arr: Any, page_set: set[PdfRef], context: str) -> None:
    if not isinstance(arr, PdfArray) or len(arr.items) < 2:
        fail(f"Invalid explicit destination array in {context}: {arr!r}")
    pg = arr.items[0]
    mode = arr.items[1]
    if not isinstance(pg, PdfRef) or pg.gen != 0 or pg not in page_set:
        fail(f"Destination array in {context} does not target a valid gen-0 leaf /Page: {pg!r}")
    if not isinstance(mode, PdfName):
        fail(f"Destination array in {context} has non-name fit mode: {mode!r}")

    m = mode.value
    items = arr.items
    if m in ("Fit", "FitB"):
        if len(items) != 2:
            fail(f"Destination /{m} in {context} requires 2 elements, got {len(items)}")
    elif m in ("FitH", "FitV", "FitBH", "FitBV"):
        if len(items) != 3 or not _is_num_or_null(items[2]):
            fail(f"Destination /{m} in {context} requires 3 elements with numeric/null operand, got {items!r}")
    elif m == "XYZ":
        if len(items) != 5 or not all(_is_num_or_null(x) for x in items[2:5]):
            fail(f"Destination /XYZ in {context} requires 5 elements [page /XYZ left top zoom], got {items!r}")
    elif m == "FitR":
        if len(items) != 6 or not all(_is_num(x) for x in items[2:6]):
            fail(f"Destination /FitR in {context} requires 6 elements with 4 numeric bounds, got {items!r}")
    else:
        fail(f"Unsupported PDF destination fit mode /{m} in {context}")


def _extract_named_dest_key(val: Any, context: str) -> bytes:
    if isinstance(val, PdfString):
        return val.value
    if isinstance(val, PdfName):
        return val.value.encode("latin-1")
    fail(f"Unsupported named destination representation in {context}: {val!r}")
    raise RuntimeError("unreachable")


def validate_pdf_structure(pdf_bytes: bytes, enforce_exact_counts: bool = True) -> dict[str, Any]:
    objs, trailer = parse_pdf_document(pdf_bytes)

    if b"/CreationDate" in pdf_bytes or b"/ModDate" in pdf_bytes:
        fail("Non-reproducible /CreationDate or /ModDate key present in PDF bytes")
    if re.search(rb"/ID\s*\[\s*(?:<[^>]+>|\([^)]+\))", pdf_bytes):
        fail("Non-empty /ID array present in PDF bytes")
    if "ID" in trailer:
        id_val = _deref(trailer["ID"], objs, "trailer /ID")
        if not isinstance(id_val, PdfArray) or len(id_val.items) > 0:
            fail(f"Non-empty trailer /ID present: {id_val!r}")
    if "Info" in trailer:
        info_obj = _deref(trailer["Info"], objs, "trailer /Info")
        if not isinstance(info_obj, PdfDict):
            fail("trailer /Info does not resolve to a dictionary")
        for forbidden_k in ("CreationDate", "ModDate"):
            if forbidden_k in info_obj:
                fail(f"Non-reproducible /{forbidden_k} in /Info dictionary")

    root_ref = trailer.get("Root")
    if not isinstance(root_ref, PdfRef) or root_ref.gen != 0:
        fail("PDF trailer missing gen-0 indirect /Root reference")
    catalog = _deref(root_ref, objs, "trailer /Root")
    if not isinstance(catalog, PdfDict) or catalog.get("Type") != PdfName("Catalog"):
        fail("PDF /Root is not a /Type /Catalog dictionary")

    pages_ref = catalog.get("Pages")
    if not isinstance(pages_ref, PdfRef) or pages_ref.gen != 0:
        fail("/Root missing gen-0 indirect /Pages reference")
    pages: list[PdfRef] = []
    page_set: set[PdfRef] = set()
    seen_page_nodes: set[PdfRef] = set()

    def walk_pages(node_ref: PdfRef, expected_parent: PdfRef | None) -> int:
        if node_ref.gen != 0:
            fail(f"Non-zero generation ref {node_ref!r} in /Pages tree")
        if node_ref in seen_page_nodes:
            fail(f"Cycle or duplicate node detected in /Pages tree at {node_ref!r}")
        seen_page_nodes.add(node_ref)
        node = _deref(node_ref, objs, f"/Pages node {node_ref!r}")
        if not isinstance(node, PdfDict):
            fail(f"/Pages tree node {node_ref!r} is not a dictionary")
        parent_val = node.get("Parent")
        if expected_parent is None:
            if parent_val is not None:
                fail(f"Root /Pages node {node_ref!r} must not have /Parent")
        else:
            if parent_val != expected_parent:
                fail(f"/Pages tree node {node_ref!r} /Parent mismatch: got {parent_val!r}, expected {expected_parent!r}")
        ntype = node.get("Type")
        if ntype == PdfName("Pages"):
            kids = _deref(node.get("Kids"), objs, f"/Pages {node_ref!r} /Kids")
            cnt = node.get("Count")
            if not isinstance(kids, PdfArray) or not isinstance(cnt, int):
                fail(f"/Pages node {node_ref!r} missing valid /Kids array or integer /Count")
            total = 0
            for kid in kids.items:
                if not isinstance(kid, PdfRef) or kid.gen != 0:
                    fail(f"Invalid /Kids entry in /Pages {node_ref!r}: {kid!r}")
                total += walk_pages(kid, node_ref)
            if total != cnt:
                fail(f"/Pages node {node_ref!r} /Count={cnt} != actual leaf count {total}")
            return total
        if ntype == PdfName("Page"):
            pages.append(node_ref)
            page_set.add(node_ref)
            return 1
        fail(f"Unexpected /Type {ntype!r} in /Pages tree at {node_ref!r}")
        raise RuntimeError("unreachable")

    total_pages = walk_pages(pages_ref, None)
    if total_pages == 0 or total_pages != len(page_set):
        fail(f"Invalid leaf page count: {total_pages}")

    dest_names: set[bytes] = set()

    def walk_dest_tree(node_ref: PdfRef, seen: set[PdfRef], is_root: bool) -> tuple[bytes, bytes] | None:
        if node_ref.gen != 0:
            fail(f"Non-zero generation ref {node_ref!r} in /Dests tree")
        if node_ref in seen:
            fail(f"Cycle in /Dests name tree at {node_ref!r}")
        seen.add(node_ref)
        node = _deref(node_ref, objs, f"/Dests tree {node_ref!r}")
        if not isinstance(node, PdfDict):
            fail(f"/Dests tree node {node_ref!r} is not a dictionary")

        has_names = "Names" in node
        has_kids = "Kids" in node
        if has_names and has_kids:
            fail(f"/Dests tree node {node_ref!r} has both /Names and /Kids")
        if not has_names and not has_kids:
            fail(f"/Dests tree node {node_ref!r} has neither /Names nor /Kids")

        min_k: bytes | None = None
        max_k: bytes | None = None
        if has_names:
            arr = _deref(node["Names"], objs, f"/Dests {node_ref!r} /Names")
            if not isinstance(arr, PdfArray) or len(arr.items) % 2 != 0:
                fail(f"Malformed /Names array in /Dests node {node_ref!r}")
            prev_k: bytes | None = None
            for i in range(0, len(arr.items), 2):
                k = arr.items[i]
                v = _deref(arr.items[i + 1], objs, f"/Dests value {i // 2}")
                if not isinstance(k, PdfString):
                    fail(f"Non-string key in /Dests /Names: {k!r}")
                if prev_k is not None and not (prev_k < k.value):
                    fail(f"/Dests /Names keys not strictly byte-sorted at {k.value!r} after {prev_k!r}")
                prev_k = k.value
                if min_k is None:
                    min_k = k.value
                max_k = k.value
                if isinstance(v, PdfDict):
                    _validate_explicit_dest_array(_deref(v.get("D"), objs, f"/Dests dict {k.value!r}"), page_set, f"dest {k.value!r}")
                else:
                    _validate_explicit_dest_array(v, page_set, f"dest {k.value!r}")
                if k.value in dest_names:
                    fail(f"Duplicate named destination {k.value!r} in /Dests tree")
                dest_names.add(k.value)
        else:
            kids = _deref(node["Kids"], objs, f"/Dests {node_ref!r} /Kids")
            if not isinstance(kids, PdfArray) or len(kids.items) == 0:
                fail(f"Malformed /Kids in /Dests node {node_ref!r}")
            prev_hi: bytes | None = None
            for kid in kids.items:
                if not isinstance(kid, PdfRef) or kid.gen != 0:
                    fail(f"Invalid /Kids entry in /Dests node {node_ref!r}: {kid!r}")
                bounds = walk_dest_tree(kid, seen, is_root=False)
                if bounds is None:
                    fail(f"Empty child in /Dests node {node_ref!r}")
                c_lo, c_hi = bounds
                if prev_hi is not None and not (prev_hi < c_lo):
                    fail(f"/Dests /Kids key ranges overlap or out of order: {prev_hi!r} vs {c_lo!r}")
                prev_hi = c_hi
                if min_k is None:
                    min_k = c_lo
                max_k = c_hi

        if min_k is None or max_k is None:
            return None

        if "Limits" in node or not is_root:
            lim = _deref(node.get("Limits"), objs, f"/Dests {node_ref!r} /Limits")
            if not isinstance(lim, PdfArray) or len(lim.items) != 2:
                fail(f"Malformed /Limits on /Dests node {node_ref!r}: {lim!r}")
            lo_s, hi_s = lim.items
            if not (isinstance(lo_s, PdfString) and isinstance(hi_s, PdfString)):
                fail(f"Non-string /Limits on /Dests node {node_ref!r}: {lim!r}")
            if lo_s.value != min_k or hi_s.value != max_k:
                fail(
                    f"/Dests node {node_ref!r} /Limits [{lo_s.value!r}, {hi_s.value!r}] "
                    f"!= actual bounds [{min_k!r}, {max_k!r}]"
                )
        return min_k, max_k

    if "Names" in catalog:
        names_dict = _deref(catalog["Names"], objs, "/Root /Names")
        if not isinstance(names_dict, PdfDict):
            fail("/Root /Names is not a dictionary")
        if "Dests" in names_dict:
            dref = names_dict["Dests"]
            if not isinstance(dref, PdfRef) or dref.gen != 0:
                fail("/Root /Names /Dests is not a gen-0 indirect reference")
            walk_dest_tree(dref, set(), is_root=True)

    if "Dests" in catalog:
        rdests = _deref(catalog["Dests"], objs, "/Root /Dests")
        if not isinstance(rdests, PdfDict):
            fail("/Root /Dests is not a dictionary")
        for k, v_raw in rdests.entries.items():
            v = _deref(v_raw, objs, f"/Root /Dests /{k}")
            if isinstance(v, PdfDict):
                _validate_explicit_dest_array(_deref(v.get("D"), objs, f"/Root /Dests /{k}"), page_set, f"/Root /Dests /{k}")
            else:
                _validate_explicit_dest_array(v, page_set, f"/Root /Dests /{k}")
            dest_names.add(k.encode("latin-1"))

    if not dest_names:
        fail("PDF contains zero named destinations")

    if "OpenAction" in catalog:
        oa = _deref(catalog["OpenAction"], objs, "/Root /OpenAction")
        if isinstance(oa, PdfArray):
            _validate_explicit_dest_array(oa, page_set, "/Root /OpenAction")
        elif isinstance(oa, PdfDict):
            if oa.get("Type") not in (None, PdfName("Action")) or "Subtype" in oa or "Next" in oa:
                fail(f"/Root /OpenAction invalid action dict: /Type={oa.get('Type')!r}")
            if oa.get("S") != PdfName("GoTo"):
                fail(f"/Root /OpenAction action /S must be /GoTo, got {oa.get('S')!r}")
            oa_d = _deref(oa.get("D"), objs, "/Root /OpenAction /D")
            if isinstance(oa_d, PdfArray):
                _validate_explicit_dest_array(oa_d, page_set, "/Root /OpenAction /D")
            else:
                dkey = _extract_named_dest_key(oa_d, "/Root /OpenAction /D")
                if dkey not in dest_names:
                    fail(f"/Root /OpenAction /D undefined destination {dkey!r}")
        else:
            fail(f"Unsupported /Root /OpenAction value: {oa!r}")

    outlines_ref = catalog.get("Outlines")
    if not isinstance(outlines_ref, PdfRef) or outlines_ref.gen != 0:
        fail("/Root missing gen-0 indirect /Outlines reference")
    outlines_root = _deref(outlines_ref, objs, "/Root /Outlines")
    if not isinstance(outlines_root, PdfDict) or outlines_root.get("Type") != PdfName("Outlines"):
        fail("/Root /Outlines is not a /Type /Outlines dictionary")
    if not isinstance(outlines_root.get("First"), PdfRef) or not isinstance(outlines_root.get("Last"), PdfRef):
        fail("/Outlines root missing /First or /Last reference")

    visited_outlines: set[PdfRef] = set()
    outline_items: list[PdfRef] = []
    outline_dest_refs: list[bytes] = []

    def walk_outlines(parent_ref: PdfRef) -> tuple[int, int]:
        pdict = _deref(parent_ref, objs, f"outline parent {parent_ref!r}")
        if not isinstance(pdict, PdfDict):
            fail(f"Outline parent {parent_ref!r} is not a dictionary")
        first = pdict.get("First")
        last = pdict.get("Last")
        if first is None and last is None:
            if "Count" in pdict and pdict["Count"] != 0:
                fail(f"Leaf outline item {parent_ref!r} has nonzero /Count={pdict['Count']!r}")
            return 0, 0
        if not isinstance(first, PdfRef) or not isinstance(last, PdfRef) or first.gen != 0 or last.gen != 0:
            fail(f"Inconsistent /First and /Last on outline parent {parent_ref!r}")

        cur_ref: PdfRef | None = first
        prev_ref: PdfRef | None = None
        total_desc = 0
        visible_desc = 0
        while cur_ref is not None:
            if cur_ref.gen != 0:
                fail(f"Non-zero generation outline ref {cur_ref!r}")
            if cur_ref in visited_outlines:
                fail(f"Cycle detected in /Outlines at {cur_ref!r}")
            visited_outlines.add(cur_ref)
            item = _deref(cur_ref, objs, f"outline item {cur_ref!r}")
            if not isinstance(item, PdfDict):
                fail(f"Outline item {cur_ref!r} is not a dictionary")
            if item.get("Parent") != parent_ref:
                fail(f"Outline item {cur_ref!r} /Parent mismatch: got {item.get('Parent')!r}, expected {parent_ref!r}")
            if item.get("Prev") != prev_ref:
                fail(f"Outline item {cur_ref!r} /Prev mismatch: got {item.get('Prev')!r}, expected {prev_ref!r}")

            title_val = _deref(item.get("Title"), objs, f"outline item {cur_ref!r} /Title")
            if not isinstance(title_val, PdfString) or len(title_val.value) == 0:
                fail(f"Outline item {cur_ref!r} /Title must resolve to a non-empty PdfString, got {title_val!r}")

            has_a = "A" in item
            has_dest = "Dest" in item
            if has_a and has_dest:
                fail(f"Outline item {cur_ref!r} has conflicting /A and /Dest")
            if has_a:
                act = _deref(item["A"], objs, f"outline item {cur_ref!r} /A")
                if not isinstance(act, PdfDict):
                    fail(f"Outline item {cur_ref!r} /A does not resolve to a dictionary")
                if "Subtype" in act or "Next" in act or act.get("Type") not in (None, PdfName("Action")):
                    fail(f"Outline item {cur_ref!r} /A invalid action dict (Type={act.get('Type')!r}, Subtype={act.get('Subtype')!r})")
                if act.get("S") != PdfName("GoTo"):
                    fail(f"Outline item {cur_ref!r} /A /S must be exact /GoTo, got {act.get('S')!r}")
                d_val = _deref(act.get("D"), objs, f"outline item {cur_ref!r} /A /D")
                dkey = _extract_named_dest_key(d_val, f"outline item {cur_ref!r} /A /D")
                if dkey not in dest_names:
                    fail(f"Outline item {cur_ref!r} points to undefined destination {dkey!r}")
                outline_dest_refs.append(dkey)
            elif has_dest:
                d_val = _deref(item["Dest"], objs, f"outline item {cur_ref!r} /Dest")
                dkey = _extract_named_dest_key(d_val, f"outline item {cur_ref!r} /Dest")
                if dkey not in dest_names:
                    fail(f"Outline item {cur_ref!r} /Dest undefined destination {dkey!r}")
                outline_dest_refs.append(dkey)
            else:
                fail(f"Outline item {cur_ref!r} has neither /A nor /Dest")

            outline_items.append(cur_ref)
            child_total, child_vis = walk_outlines(cur_ref)
            total_desc += 1 + child_total
            if child_total > 0:
                c_count = item.get("Count")
                if not isinstance(c_count, int):
                    fail(f"Outline parent item {cur_ref!r} missing integer /Count")
                if c_count > 0:
                    if c_count != child_vis:
                        fail(f"Open outline item {cur_ref!r} /Count={c_count} != visible children {child_vis}")
                    visible_desc += 1 + child_vis
                elif c_count < 0:
                    if -c_count != child_vis:
                        fail(f"Closed outline item {cur_ref!r} /Count={c_count} != -visible children {-child_vis}")
                    visible_desc += 1
                else:
                    fail(f"Outline parent item {cur_ref!r} has invalid zero /Count")
            else:
                visible_desc += 1

            nxt = item.get("Next")
            if nxt is None:
                if cur_ref != last:
                    fail(f"Outline sibling chain under {parent_ref!r} ended at {cur_ref!r}, expected /Last {last!r}")
                break
            if not isinstance(nxt, PdfRef) or nxt.gen != 0:
                fail(f"Outline item {cur_ref!r} has invalid /Next: {nxt!r}")
            prev_ref = cur_ref
            cur_ref = nxt

        return total_desc, visible_desc

    _, root_visible = walk_outlines(outlines_ref)
    if "Count" in outlines_root:
        rcnt = outlines_root["Count"]
        if not isinstance(rcnt, int) or rcnt != root_visible:
            fail(f"/Outlines root /Count={rcnt!r} != actual visible count {root_visible}")

    seen_annot_refs: set[PdfRef] = set()
    page_goto_refs: list[bytes] = []
    page_uri_count = 0

    for pref in pages:
        pdict = _deref(pref, objs, f"leaf page {pref!r}")
        if not isinstance(pdict, PdfDict):
            fail(f"Leaf page {pref!r} is not a dictionary")
        if "Annots" not in pdict:
            continue
        annots_arr = _deref(pdict["Annots"], objs, f"page {pref!r} /Annots")
        if not isinstance(annots_arr, PdfArray):
            fail(f"Page {pref!r} /Annots is not an array")
        for aref in annots_arr.items:
            if not isinstance(aref, PdfRef) or aref.gen != 0:
                fail(f"Invalid or non-gen-0 annotation ref in page {pref!r} /Annots: {aref!r}")
            if aref in seen_annot_refs:
                fail(f"Duplicate annotation reference {aref!r} encountered on page {pref!r}")
            seen_annot_refs.add(aref)

            annot = _deref(aref, objs, f"annot {aref!r} on page {pref!r}")
            if not isinstance(annot, PdfDict):
                fail(f"Annotation {aref!r} on page {pref!r} is not a dictionary")
            if annot.get("Type") not in (None, PdfName("Annot")):
                fail(f"Annotation {aref!r} on page {pref!r} has invalid /Type {annot.get('Type')!r}")
            if annot.get("Subtype") != PdfName("Link"):
                fail(f"Unexpected non-/Link annotation /Subtype {annot.get('Subtype')!r} on annot {aref!r}")

            has_a = "A" in annot
            has_dest = "Dest" in annot
            if has_a and has_dest:
                fail(f"Link annot {aref!r} on page {pref!r} has conflicting /A and /Dest")
            if has_a:
                act = _deref(annot["A"], objs, f"link annot {aref!r} /A")
                if not isinstance(act, PdfDict):
                    fail(f"Link annot {aref!r} /A is not a dictionary")
                if "Subtype" in act or "Next" in act or act.get("Type") not in (None, PdfName("Action")):
                    fail(f"Link annot {aref!r} /A invalid action dict")
                s_val = act.get("S")
                if s_val == PdfName("URI"):
                    uri_val = _deref(act.get("URI"), objs, f"URI annot {aref!r}")
                    if not isinstance(uri_val, PdfString) or len(uri_val.value) == 0:
                        fail(f"URI annot {aref!r} missing non-empty /URI string")
                    page_uri_count += 1
                elif s_val == PdfName("GoTo"):
                    d_val = _deref(act.get("D"), objs, f"GoTo annot {aref!r} /D")
                    dkey = _extract_named_dest_key(d_val, f"GoTo annot {aref!r} /D")
                    if dkey not in dest_names:
                        fail(f"GoTo annot {aref!r} on page {pref!r} points to undefined destination {dkey!r}")
                    page_goto_refs.append(dkey)
                else:
                    fail(f"Unsupported or malformed /S action {s_val!r} in link annot {aref!r}")
            elif has_dest:
                d_val = _deref(annot["Dest"], objs, f"link annot {aref!r} /Dest")
                dkey = _extract_named_dest_key(d_val, f"link annot {aref!r} /Dest")
                if dkey not in dest_names:
                    fail(f"Link annot {aref!r} /Dest undefined destination {dkey!r}")
                page_goto_refs.append(dkey)
            else:
                fail(f"Link annot {aref!r} on page {pref!r} has neither /A nor /Dest")

    total_named_refs = len(outline_dest_refs) + len(page_goto_refs)
    if enforce_exact_counts:
        if len(pages) != EXPECTED_PAGES:
            fail(f"Page count {len(pages)} != expected {EXPECTED_PAGES}")
        if len(outline_items) != EXPECTED_OUTLINE_ITEMS:
            fail(f"Reachable outline item count {len(outline_items)} != expected {EXPECTED_OUTLINE_ITEMS}")
        if tuple(outline_dest_refs) != EXPECTED_OUTLINE_DESTS:
            fail(f"Outline destination sequence mismatch: got {outline_dest_refs!r}")
        if len(dest_names) != EXPECTED_NAMED_DESTS:
            fail(f"Named destination count {len(dest_names)} != expected {EXPECTED_NAMED_DESTS}")
        if len(page_goto_refs) != EXPECTED_PAGE_GOTOS:
            fail(f"Distinct page GoTo link count {len(page_goto_refs)} != expected {EXPECTED_PAGE_GOTOS}")
        if page_uri_count != EXPECTED_URI_LINKS:
            fail(f"Distinct page URI link count {page_uri_count} != expected {EXPECTED_URI_LINKS}")
        if total_named_refs != EXPECTED_NAMED_REFS:
            fail(f"Total reachable named GoTo ref count {total_named_refs} != expected {EXPECTED_NAMED_REFS}")

    return {
        "pages": len(pages),
        "outlines": len(outline_items),
        "outline_dests": tuple(outline_dest_refs),
        "dests": len(dest_names),
        "page_gotos": len(page_goto_refs),
        "uris": page_uri_count,
        "named_refs": total_named_refs,
    }


def validate_compile_logs(log_text: str, blg_text: str, run_label: str = "run1") -> None:
    overfull = re.findall(r"^Overfull \\[hv]box .*$", log_text, re.MULTILINE)
    underfull = re.findall(r"^Underfull \\[hv]box .*$", log_text, re.MULTILINE)
    undef = re.findall(
        r"^LaTeX Warning: (?:Reference|Citation|There were undefined|There were multiply-defined|Label .* multiply defined|Label\(s\) may have changed).*$",
        log_text,
        re.MULTILINE,
    )
    font_warn = re.findall(r"^LaTeX Font Warning:.*$", log_text, re.MULTILINE)
    missing_char = re.findall(r"^Missing character:.*$", log_text, re.MULTILINE)
    bib_warn = re.findall(r"^(?:Warning--|I couldn't open|I found no|\(There (?:was|were) \d+ error).*$", blg_text, re.MULTILINE)
    other_warn = re.findall(r"^(?:LaTeX|Package [\w-]+|Class [\w-]+|pdfTeX) [Ww]arning.*$", log_text, re.MULTILINE)

    if overfull:
        fail(f"[{run_label}] Overfull boxes ({len(overfull)}):\n" + "\n".join(overfull[:10]))
    if underfull:
        fail(f"[{run_label}] Underfull boxes ({len(underfull)}):\n" + "\n".join(underfull[:10]))
    if undef:
        fail(f"[{run_label}] Undefined/unstable references ({len(undef)}):\n" + "\n".join(undef[:10]))
    if font_warn:
        fail(f"[{run_label}] LaTeX Font Warnings ({len(font_warn)}):\n" + "\n".join(font_warn[:10]))
    if missing_char:
        fail(f"[{run_label}] Missing character diagnostics ({len(missing_char)}):\n" + "\n".join(missing_char[:10]))
    if bib_warn:
        fail(f"[{run_label}] BibTeX warnings ({len(bib_warn)}):\n" + "\n".join(bib_warn[:10]))
    if other_warn:
        fail(f"[{run_label}] Other LaTeX warnings ({len(other_warn)}):\n" + "\n".join(other_warn[:10]))


def check_logs_and_pdf(
    pdf_path: Path,
    log_text: str,
    blg_text: str,
    env: dict[str, str],
    enforce_exact_counts: bool = True,
    log_text_2: str | None = None,
    blg_text_2: str | None = None,
) -> dict[str, Any]:
    validate_compile_logs(log_text, blg_text, "run1")
    if log_text_2 is not None and blg_text_2 is not None:
        validate_compile_logs(log_text_2, blg_text_2, "run2")

    txt_proc = run_cmd(["pdftotext", str(pdf_path), "-"], pdf_path.parent, env, "pdftotext")
    validate_extracted_text(txt_proc.stdout)

    fonts_proc = run_cmd(["pdffonts", str(pdf_path)], pdf_path.parent, env, "pdffonts")
    font_count = validate_pdffonts_output(fonts_proc.stdout)

    pdf_bytes = pdf_path.read_bytes()
    struct = validate_pdf_structure(pdf_bytes, enforce_exact_counts=enforce_exact_counts)
    struct["fonts"] = font_count

    if shutil.which("pdfinfo"):
        info_proc = run_cmd(["pdfinfo", str(pdf_path)], pdf_path.parent, env, "pdfinfo")
        for forbidden_meta in ("CreationDate:", "ModDate:"):
            if forbidden_meta in info_proc.stdout:
                fail(f"Non-reproducible PDF metadata field present: {forbidden_meta}")

    return struct


def _replace_same_len(buf: bytes, old: bytes, new: bytes, label: str) -> bytes:
    idx = buf.find(old)
    if idx < 0:
        fail(f"Self-test setup error ({label}): pattern not found: {old!r}")
    if len(new) > len(old):
        fail(f"Self-test setup error ({label}): replacement longer than target ({len(new)} > {len(old)})")
    padded = new + b" " * (len(old) - len(new))
    return buf[:idx] + padded + buf[idx + len(old) :]


def _replace_and_rebuild_classic_xref(buf: bytes, start: int, end: int, replacement: bytes, label: str) -> bytes:
    tail_off = max(0, len(buf) - 2048)
    m_all = list(re.finditer(rb"startxref\s+(\d+)\s+%%EOF", buf[tail_off:]))
    if not m_all:
        fail(f"Self-test setup error ({label}): missing startxref")
    m_sx = m_all[-1]
    xref_off = int(m_sx.group(1))
    if not (0 < start < end <= xref_off) or buf[xref_off : xref_off + 4] != b"xref":
        fail(f"Self-test setup error ({label}): unsupported xref layout for offset adjustment")
    delta = len(replacement) - (end - start)
    body = buf[:start] + replacement + buf[end:xref_off]
    tr_idx = buf.find(b"trailer", xref_off)
    if tr_idx < 0:
        fail(f"Self-test setup error ({label}): missing trailer after xref")
    xref_chunk = buf[xref_off:tr_idx]

    def _shift_entry(m: re.Match[bytes]) -> bytes:
        off = int(m.group(1))
        if off >= end:
            off += delta
        return f"{off:010d}".encode("ascii") + m.group(2)

    new_xref = re.sub(rb"(\d{10})( \d{5} n)", _shift_entry, xref_chunk)
    trailer_chunk = buf[tr_idx:]
    new_xref_off = xref_off + delta
    trailer_chunk = re.sub(
        rb"(startxref\s+)\d+(\s+%%EOF)",
        lambda m: m.group(1) + str(new_xref_off).encode("ascii") + m.group(2),
        trailer_chunk,
        count=1,
    )
    return body + new_xref + trailer_chunk


def _build_synthetic_oob_objstm_pdf() -> bytes:
    out = bytearray(b"%PDF-1.5\n")
    inner = b"2 0 << /Type /Catalog >>"
    comp = zlib.compress(inner)
    off1 = len(out)
    out.extend(
        f"1 0 obj\n<< /Type /ObjStm /N 1 /First 4 /Filter /FlateDecode /Length {len(comp)} >>\nstream\n".encode("ascii")
        + comp
        + b"\nendstream\nendobj\n"
    )
    off3 = len(out)
    entries = bytearray()
    entries.extend(bytes([0, 0, 0, 0]))
    entries.extend(bytes([1]) + off1.to_bytes(2, "big") + bytes([0]))
    entries.extend(bytes([2]) + (1).to_bytes(2, "big") + bytes([1]))
    entries.extend(bytes([1]) + off3.to_bytes(2, "big") + bytes([0]))
    xcomp = zlib.compress(bytes(entries))
    out.extend(
        f"3 0 obj\n<< /Type /XRef /Size 4 /W [1 2 1] /Root 2 0 R /Filter /FlateDecode /Length {len(xcomp)} >>\nstream\n".encode("ascii")
        + xcomp
        + b"\nendstream\nendobj\n"
        + f"startxref\n{off3}\n%%EOF\n".encode("ascii")
    )
    return bytes(out)


def run_self_test() -> None:
    if not TARGET_PDF.is_file():
        fail(f"Missing {TARGET_PDF} for --self-test")
    pdf_bytes = TARGET_PDF.read_bytes()
    stats = validate_pdf_structure(pdf_bytes, enforce_exact_counts=True)
    objs, trailer = parse_pdf_document(pdf_bytes)
    catalog = objs[(trailer["Root"].num, 0)]

    tests_passed = 0

    def expect_fail(label: str, fn, expected_substr: str | None = None) -> None:
        nonlocal tests_passed
        exc_msg: str | None = None
        try:
            fn()
        except RuntimeError as exc:
            exc_msg = str(exc)
        if exc_msg is None:
            fail(f"Self-test FAILED TO REJECT: {label}")
        if expected_substr is not None and expected_substr not in exc_msg:
            fail(f"Self-test {label} rejected for wrong reason: expected {expected_substr!r}, got {exc_msg!r}")
        tests_passed += 1

    m_next = re.search(rb"/Next\s+\d+\s+0\s+R", pdf_bytes)
    if not m_next:
        fail("Self-test setup error: no /Next outline pointer found")
    mut_next = pdf_bytes[: m_next.start()] + (b" " * (m_next.end() - m_next.start())) + pdf_bytes[m_next.end() :]
    expect_fail("pdf-disconnect-outline-next", lambda: validate_pdf_structure(mut_next, enforce_exact_counts=True))

    m_bm = re.search(rb"/Title\s+(\d+)\s+0\s+R\s+/A\s+(\d+)\s+0\s+R", pdf_bytes)
    if not m_bm:
        fail("Self-test setup error: no bookmark /Title /A pair found")
    title_num, act_num = m_bm.group(1), m_bm.group(2)
    old_bm = m_bm.group(0)
    new_bm = old_bm.replace(b"/A " + act_num + b" 0 R", b"/A " + title_num + b" 0 R", 1)
    mut_bm = _replace_same_len(pdf_bytes, old_bm, new_bm, "pdf-corrupt-bookmark-action")
    expect_fail("pdf-corrupt-bookmark-action", lambda: validate_pdf_structure(mut_bm, enforce_exact_counts=True))

    m_bm2 = re.search(rb"/Title\s+(\d+)\s+0\s+R\s+/A\s+(\d{2,})\s+0\s+R", pdf_bytes)
    link_nums = [
        str(num).encode("ascii")
        for (num, _), val in objs.items()
        if isinstance(val, PdfDict) and val.get("Subtype") == PdfName("Link")
    ]
    cand_annot = [b for b in link_nums if m_bm2 and len(b) <= len(m_bm2.group(2))]
    if not m_bm2 or not cand_annot:
        fail("Self-test setup error (pdf-bookmark-action-to-annot)")
    mut_bm_annot = _replace_same_len(
        pdf_bytes,
        m_bm2.group(0),
        m_bm2.group(0).replace(b"/A " + m_bm2.group(2) + b" 0 R", b"/A " + cand_annot[0] + b" 0 R", 1),
        "pdf-bookmark-action-to-annot",
    )
    expect_fail("pdf-bookmark-action-to-annot", lambda: validate_pdf_structure(mut_bm_annot, enforce_exact_counts=True))

    mut_title_dict = _replace_same_len(
        pdf_bytes,
        old_bm,
        old_bm.replace(b"/Title " + title_num + b" 0 R", b"/Title " + act_num + b" 0 R", 1),
        "pdf-bookmark-title-nonstring",
    )
    expect_fail("pdf-bookmark-title-nonstring", lambda: validate_pdf_structure(mut_title_dict, enforce_exact_counts=True))

    m_o1 = re.search(rb"(\d+)\s+0\s+obj\b\s*<<[^<>]*/Parent\s+\d+\s+0\s+R\s+/Next\s+(\d+)\s+0\s+R", pdf_bytes)
    if not m_o1:
        fail("Self-test setup error (pdf-outline-cycle)")
    mut_cyc = _replace_same_len(
        pdf_bytes,
        m_o1.group(0),
        m_o1.group(0).replace(b"/Next " + m_o1.group(2) + b" 0 R", b"/Next " + m_o1.group(1) + b" 0 R", 1),
        "pdf-outline-cycle",
    )
    expect_fail("pdf-outline-cycle", lambda: validate_pdf_structure(mut_cyc, enforce_exact_counts=True))

    mut_odup = _replace_same_len(pdf_bytes, b"/S /GoTo /D (section.1)", b"/S /GoTo /D (section.2)", "pdf-outline-dest-dup")
    expect_fail("pdf-outline-dest-dup", lambda: validate_pdf_structure(mut_odup, enforce_exact_counts=True))

    m_link = re.search(rb"/S\s*/GoTo\s*/D\s*\(([A-Za-z0-9._:-]{6,})\)", pdf_bytes)
    if not m_link:
        fail("Self-test setup error (pdf-broken-name-dest)")
    orig_tok = b"(" + m_link.group(1) + b")"
    bad_name = b"/" + (b"X" * (len(orig_tok) - 1))
    mut_link = pdf_bytes.replace(orig_tok, bad_name, 1)
    expect_fail("pdf-broken-name-dest", lambda: validate_pdf_structure(mut_link, enforce_exact_counts=True))

    m_act_pad = re.search(rb"<<\s+/S\s+/GoTo\s+/D\s*\(([A-Za-z0-9._:-]+)\)\s+>>", pdf_bytes)
    if not m_act_pad:
        fail("Self-test setup error (pdf-action-subtype-suffix)")
    mut_goto_x = _replace_same_len(
        pdf_bytes,
        m_act_pad.group(0),
        b"<</S /GoTo.X /D (" + m_act_pad.group(1) + b")>>",
        "pdf-action-subtype-suffix",
    )
    expect_fail("pdf-action-subtype-suffix", lambda: validate_pdf_structure(mut_goto_x, enforce_exact_counts=True))

    m_inline_a = re.search(rb"/A\s*<<\s*/S\s*/GoTo\s*/D\s*\(([^)]+)\)\s*>>", pdf_bytes)
    if not m_inline_a:
        fail("Self-test setup error (pdf-wrapped-action-subdict)")
    wrapped_a = b"/A << /X << /S /GoTo /D (a) >> >>"
    mut_wrap = _replace_and_rebuild_classic_xref(
        pdf_bytes, m_inline_a.start(), m_inline_a.end(), wrapped_a, "pdf-wrapped-action-subdict"
    )
    expect_fail(
        "pdf-wrapped-action-subdict",
        lambda: validate_pdf_structure(mut_wrap, enforce_exact_counts=True),
        expected_substr="Unsupported or malformed /S action",
    )

    m_ann_pair = re.search(rb"/Annots\s*\[\s*(\d+)\s+0\s+R\s+(\d+)\s+0\s+R", pdf_bytes)
    if not m_ann_pair:
        fail("Self-test setup error (pdf-duplicate-goto-annot)")
    a1, a2 = m_ann_pair.group(1), m_ann_pair.group(2)
    mut_dup_ann = _replace_same_len(
        pdf_bytes,
        m_ann_pair.group(0),
        m_ann_pair.group(0).replace(a2 + b" 0 R", a1 + b" 0 R", 1),
        "pdf-duplicate-goto-annot",
    )
    expect_fail("pdf-duplicate-goto-annot", lambda: validate_pdf_structure(mut_dup_ann, enforce_exact_counts=True))

    uri_nums = [
        num
        for (num, _), val in objs.items()
        if isinstance(val, PdfDict)
        and val.get("Subtype") == PdfName("Link")
        and isinstance(_deref(val.get("A"), objs, "selftest"), PdfDict)
        and _deref(val.get("A"), objs, "selftest").get("S") == PdfName("URI")
    ]
    if len(uri_nums) < 2:
        fail("Self-test setup error (pdf-duplicate-uri-annot)")
    u1_b = f"{uri_nums[0]} 0 R".encode("ascii")
    u2_b = f"{uri_nums[1]} 0 R".encode("ascii")
    if len(u1_b) <= len(u2_b):
        mut_dup_uri = _replace_same_len(pdf_bytes, u2_b, u1_b, "pdf-duplicate-uri-annot")
    else:
        mut_dup_uri = _replace_same_len(pdf_bytes, u1_b, u2_b, "pdf-duplicate-uri-annot")
    expect_fail("pdf-duplicate-uri-annot", lambda: validate_pdf_structure(mut_dup_uri, enforce_exact_counts=True))

    m_pg = re.search(rb"/Type\s*/Page\b[^<>]*?/Parent\s+(\d+)\s+0\s+R", pdf_bytes, re.DOTALL)
    if not m_pg:
        fail("Self-test setup error (pdf-page-parent-mismatch)")
    par_b = m_pg.group(1)
    wrong_par = b"1" if par_b != b"1" else b"2"
    mut_pg_par = _replace_same_len(
        pdf_bytes,
        b"/Parent " + par_b + b" 0 R",
        b"/Parent " + wrong_par + b" 0 R",
        "pdf-page-parent-mismatch",
    )
    expect_fail("pdf-page-parent-mismatch", lambda: validate_pdf_structure(mut_pg_par, enforce_exact_counts=True))

    m_pcnt = re.search(rb"/Type\s*/Pages\s*\n/Count\s+(\d+)", pdf_bytes)
    if not m_pcnt:
        fail("Self-test setup error (pdf-pages-count-mismatch)")
    orig_cnt_b = m_pcnt.group(1)
    bad_cnt_b = str(int(orig_cnt_b) - 1).encode("ascii")
    mut_pcnt = _replace_same_len(pdf_bytes, m_pcnt.group(0), m_pcnt.group(0).replace(orig_cnt_b, bad_cnt_b, 1), "pdf-pages-count-mismatch")
    expect_fail("pdf-pages-count-mismatch", lambda: validate_pdf_structure(mut_pcnt, enforce_exact_counts=True))

    mut_oa_fit = _replace_same_len(pdf_bytes, b"/Fit]", b"/Bad]", "pdf-openaction-bad-fit")
    expect_fail("pdf-openaction-bad-fit", lambda: validate_pdf_structure(mut_oa_fit, enforce_exact_counts=True))
    mut_oa_xyz = _replace_same_len(pdf_bytes, b"/Fit]", b"/XYZ]", "pdf-xyz-missing-operands")
    expect_fail("pdf-xyz-missing-operands", lambda: validate_pdf_structure(mut_oa_xyz, enforce_exact_counts=True))
    oa_ref = catalog.get("OpenAction")
    if not isinstance(oa_ref, PdfRef):
        fail("Self-test setup error (pdf-openaction-to-page)")
    oa_dict = objs[(oa_ref.num, 0)]
    pg1_num = oa_dict["D"].items[0].num
    mut_oa_pg = _replace_same_len(
        pdf_bytes,
        f"/OpenAction {oa_ref.num} 0 R".encode("ascii"),
        f"/OpenAction {pg1_num} 0 R".encode("ascii"),
        "pdf-openaction-to-page",
    )
    expect_fail("pdf-openaction-to-page", lambda: validate_pdf_structure(mut_oa_pg, enforce_exact_counts=True))

    mut_title_g1 = _replace_same_len(pdf_bytes, b"/Title " + title_num + b" 0 R", b"/Title " + title_num + b" 1 R", "pdf-title-gen1")
    expect_fail("pdf-title-gen1", lambda: validate_pdf_structure(mut_title_g1, enforce_exact_counts=True), expected_substr="Non-zero generation reference")
    mut_ann_g1 = _replace_same_len(pdf_bytes, m_ann_pair.group(0), m_ann_pair.group(0).replace(a1 + b" 0 R", a1 + b" 1 R", 1), "pdf-annot-gen1")
    expect_fail("pdf-annot-gen1", lambda: validate_pdf_structure(mut_ann_g1, enforce_exact_counts=True), expected_substr="non-gen-0 annotation ref")
    mut_oa_g1 = _replace_same_len(pdf_bytes, f"/OpenAction {oa_ref.num} 0 R".encode("ascii"), f"/OpenAction {oa_ref.num} 1 R".encode("ascii"), "pdf-openaction-gen1")
    expect_fail("pdf-openaction-gen1", lambda: validate_pdf_structure(mut_oa_g1, enforce_exact_counts=True), expected_substr="Non-zero generation reference")

    m_sx = re.search(rb"startxref\s+(\d+)\s+%%EOF", pdf_bytes[max(0, len(pdf_bytes) - 2048) :])
    if not m_sx:
        fail("Self-test setup error (pdf-startxref-corrupt)")
    sx_b = m_sx.group(1)
    mut_sx = _replace_same_len(pdf_bytes, b"startxref\n" + sx_b, b"startxref\n" + (b"0" * len(sx_b)), "pdf-startxref-corrupt")
    expect_fail("pdf-startxref-corrupt", lambda: validate_pdf_structure(mut_sx, enforce_exact_counts=True), expected_substr="Invalid startxref byte offset")

    m_lim = re.search(rb"/Limits\s*\[\(([^)]{3,})\)", pdf_bytes)
    if not m_lim:
        fail("Self-test setup error (pdf-dests-limits-corrupt)")
    lim_s = m_lim.group(1)
    bad_lim = b"Z" + lim_s[1:] if lim_s[:1] != b"Z" else b"A" + lim_s[1:]
    mut_lim = _replace_same_len(pdf_bytes, b"/Limits [(" + lim_s + b")", b"/Limits [(" + bad_lim + b")", "pdf-dests-limits-corrupt")
    expect_fail("pdf-dests-limits-corrupt", lambda: validate_pdf_structure(mut_lim, enforce_exact_counts=True), expected_substr="/Limits")

    m_full_ann = re.search(rb"/Rect\s*\[[^\]]+\]\s*/A\s*<<\s*/S\s*/GoTo\s*/D\s*\([^)]+\)\s*>>", pdf_bytes)
    if not m_full_ann:
        fail("Self-test setup error (pdf-conflict-a-and-dest)")
    mut_conf = _replace_and_rebuild_classic_xref(
        pdf_bytes, m_full_ann.start(), m_full_ann.end(), b"/Rect[0 0 1 1] /A <</S /GoTo /D (section.1)>> /Dest (section.1)", "pdf-conflict-a-and-dest"
    )
    expect_fail("pdf-conflict-a-and-dest", lambda: validate_pdf_structure(mut_conf, enforce_exact_counts=True), expected_substr="conflicting /A and /Dest")

    mut_chain = _replace_and_rebuild_classic_xref(
        pdf_bytes, m_full_ann.start(), m_full_ann.end(), b"/Rect[0 0 1 1] /A <</S /GoTo /D (section.1) /Next 4 0 R>>", "pdf-chained-next-action"
    )
    expect_fail("pdf-chained-next-action", lambda: validate_pdf_structure(mut_chain, enforce_exact_counts=True), expected_substr="invalid action dict")

    m_leaf_ol = re.search(rb"<<\s*/Title\s+\d+\s+0\s+R\s+/A\s+\d+\s+0\s+R\s+/Parent\s+\d+\s+0\s+R\s+/Next\s+\d+\s+0\s+R\s*>>", pdf_bytes)
    if not m_leaf_ol:
        fail("Self-test setup error (pdf-leaf-outline-count)")
    mut_leaf_ol_bytes = m_leaf_ol.group(0)[:-2] + b" /Count 1>>"
    mut_leaf_cnt = _replace_and_rebuild_classic_xref(pdf_bytes, m_leaf_ol.start(), m_leaf_ol.end(), mut_leaf_ol_bytes, "pdf-leaf-outline-count")
    expect_fail("pdf-leaf-outline-count", lambda: validate_pdf_structure(mut_leaf_cnt, enforce_exact_counts=True), expected_substr="Leaf outline item")

    expect_fail("pdf-objstm-oob-index", lambda: parse_pdf_document(_build_synthetic_oob_objstm_pdf()), expected_substr="out-of-range /ObjStm")

    mut_date = pdf_bytes + b"\n% /CreationDate (D:20260101000000Z)\n"
    expect_fail("pdf-inject-creationdate", lambda: validate_pdf_structure(mut_date, enforce_exact_counts=True))
    mut_id = pdf_bytes + b"\n% /ID [<01234567><01234567>]\n"
    expect_fail("pdf-inject-trailer-id", lambda: validate_pdf_structure(mut_id, enforce_exact_counts=True))

    expect_fail("text-win-backslash-path", lambda: validate_extracted_text("Sample text D:\\local\\dir\\file.txt"))
    expect_fail("text-win-forwardslash-path", lambda: validate_extracted_text("Sample text C:/local/dir/file.txt"))
    expect_fail("text-unix-home-path", lambda: validate_extracted_text("Sample text /home/example/file.txt"))
    expect_fail("text-todo-placeholder", lambda: validate_extracted_text("Sample text with TODO marker"))

    expect_fail(
        "log-latex-font-warning",
        lambda: validate_compile_logs("LaTeX Font Warning: Font shape `OT1/cmr/bx/sc' undefined\n", "", "selftest"),
        expected_substr="LaTeX Font Warnings",
    )
    expect_fail(
        "log-missing-character",
        lambda: validate_compile_logs("Missing character: There is no U+2014 in font ntx-Regular-tlf-t1!\n", "", "selftest"),
        expected_substr="Missing character",
    )

    expect_fail("pdffonts-empty", lambda: validate_pdffonts_output("name type encoding emb sub uni object ID\n------------------------------------\n"))
    expect_fail(
        "pdffonts-unembedded",
        lambda: validate_pdffonts_output(
            "name type encoding emb sub uni object ID\n------------------------------------\nHelvetica Type 1 Standard no no no 5 0\n"
        ),
    )
    expect_fail(
        "pdffonts-fabricated-row",
        lambda: validate_pdffonts_output(
            "name type encoding emb sub uni object ID\n------------------------------------\nfoo yes no no X Y\n"
        ),
    )

    expect_fail("cli-keep-log-inside-paper", lambda: validate_cli_options(PAPER_DIR, None, False, PAPER_DIR / "build_paper.py"))
    expect_fail("cli-bootstrap-inside-paper", lambda: validate_cli_options(None, TARGET_PDF, False, None))
    expect_fail("cli-release-without-lint", lambda: validate_cli_options(None, None, False, None))

    print(
        f"BUILD SELF-TEST PASS: {tests_passed}/{tests_passed} adversarial checks rejected (zero disk writes); "
        f"PDF verified ({stats['pages']} pp, {stats['outlines']} outlines, {stats['dests']} dests, "
        f"{stats['page_gotos']} page GoTos, {stats['uris']} URIs, {stats['named_refs']} total GoTo refs)"
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--keep-log", type=Path, default=None, help="External directory (outside paper/) to save paper.log and paper.blg only")
    parser.add_argument("--lint", type=Path, default=None, help="Path to lint_paper_prose.py (required for release publish unless PAPER_LINT_SCRIPT is set)")
    parser.add_argument("--compile-only", action="store_true", help="Verify deterministic rebuild against committed paper/paper.pdf without overwriting")
    parser.add_argument("--self-test", action="store_true", help="Run in-memory PDF AST, xref, font, text-leak, and CLI guardrail self-tests")
    parser.add_argument(
        "--bootstrap-out",
        type=Path,
        default=None,
        help="Draft-only build skipping manifest gate & lint; writes to this path strictly outside paper/",
    )
    args = parser.parse_args()

    if args.self_test:
        run_self_test()
        return 0

    lint_path = resolve_lint_path(args.lint)
    validate_cli_options(args.keep_log, args.bootstrap_out, args.compile_only, lint_path)

    env = dict(os.environ)
    env["SOURCE_DATE_EPOCH"] = SOURCE_DATE_EPOCH
    env["FORCE_SOURCE_DATE"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    repo_root = PAPER_DIR.parent
    bound_artifacts = [
        repo_root / "lean" / "seamisotropy" / "axcheck.lean",
        repo_root / "lean" / "seamisotropy" / "axcheck.log",
        repo_root / "verification" / "certificates" / "fact_summary.json",
        repo_root / "README.md",
    ]
    pre_hashes: dict[Path, str] = {}
    if args.bootstrap_out is None:
        for ap in bound_artifacts:
            if not ap.is_file():
                fail(f"Missing bound artifact before build: {ap}")
            pre_hashes[ap] = sha256_file(ap)

    with (
        tempfile.TemporaryDirectory(prefix="si_pdf_stage_") as d_stage,
        tempfile.TemporaryDirectory(prefix="si_pdf_run1_") as d1,
        tempfile.TemporaryDirectory(prefix="si_pdf_run2_") as d2,
    ):
        stage_dir = Path(d_stage)
        stage_snapshot(PAPER_DIR, stage_dir)

        if args.bootstrap_out is None:
            run_cmd(
                [
                    sys.executable,
                    "-B",
                    "-X",
                    "utf8",
                    str(PAPER_DIR / "verify_paper_numbers.py"),
                    "--paper-dir",
                    str(stage_dir),
                    "--mutate",
                ],
                repo_root,
                env,
                "verify_paper_numbers --mutate",
            )

        p1, log1, blg1 = compile_once(stage_dir, Path(d1), env)
        p2, log2, blg2 = compile_once(stage_dir, Path(d2), env)

        h1 = sha256_file(p1)
        h2 = sha256_file(p2)
        if h1 != h2:
            fail(f"Non-deterministic PDF build: run1={h1} != run2={h2}")

        if args.keep_log is not None:
            args.keep_log.mkdir(parents=True, exist_ok=True)
            shutil.copy2(Path(d1) / "paper.log", args.keep_log / "paper.log")
            shutil.copy2(Path(d1) / "paper.blg", args.keep_log / "paper.blg")

        struct = check_logs_and_pdf(
            p1,
            log1,
            blg1,
            env,
            enforce_exact_counts=(args.bootstrap_out is None),
            log_text_2=log2,
            blg_text_2=blg2,
        )

        if args.bootstrap_out is None:
            for ap, h_pre in pre_hashes.items():
                if not ap.is_file() or sha256_file(ap) != h_pre:
                    fail(f"Bound artifact changed mid-build: {ap}")

        if lint_path is not None:
            run_cmd(
                [
                    sys.executable,
                    "-B",
                    "-X",
                    "utf8",
                    str(lint_path),
                    str(stage_dir / "paper.tex"),
                    "--strict",
                    "--log",
                    str(Path(d1) / "paper.log"),
                    "--pdf",
                    str(p1),
                ],
                PAPER_DIR.parent,
                env,
                "lint_paper_prose --strict (default)",
            )
            run_cmd(
                [
                    sys.executable,
                    "-B",
                    "-X",
                    "utf8",
                    str(lint_path),
                    str(stage_dir / "paper.tex"),
                    "--strict",
                    "--exposition-sections",
                    "1-8",
                    "--log",
                    str(Path(d1) / "paper.log"),
                    "--pdf",
                    str(p1),
                ],
                PAPER_DIR.parent,
                env,
                "lint_paper_prose --strict (exposition 1-8)",
            )

        if args.compile_only:
            if not TARGET_PDF.is_file():
                fail(f"Missing committed PDF for --compile-only comparison: {TARGET_PDF}")
            h_committed = sha256_file(TARGET_PDF)
            if h1 != h_committed:
                fail(f"--compile-only mismatch: freshly built SHA-256={h1} != committed paper/paper.pdf SHA-256={h_committed}")
            print(
                f"COMPILE-ONLY PASS: {TARGET_PDF} matches byte-for-byte ({TARGET_PDF.stat().st_size} B, "
                f"{struct['pages']} pp, {struct['fonts']} fonts, {struct['outlines']} outlines, "
                f"{struct['dests']} dests, {struct['page_gotos']} page GoTos, {struct['uris']} URIs, "
                f"{struct['named_refs']} total GoTo refs, SHA-256={h1})"
            )
            return 0

        out_target = args.bootstrap_out if args.bootstrap_out is not None else TARGET_PDF
        out_target.parent.mkdir(parents=True, exist_ok=True)
        tmp_stage = out_target.parent / f".{out_target.name}.tmp"
        shutil.copy2(p1, tmp_stage)
        os.replace(tmp_stage, out_target)

        mode_lbl = "BOOTSTRAP" if args.bootstrap_out is not None else "PDF BUILD"
        print(
            f"{mode_lbl} PASS: {out_target} ({out_target.stat().st_size} B, {struct['pages']} pp, "
            f"{struct['fonts']} fonts, {struct['outlines']} outlines, {struct['dests']} dests, "
            f"{struct['page_gotos']} page GoTos, {struct['uris']} URIs, {struct['named_refs']} total GoTo refs, SHA-256={h1})"
        )
        if args.bootstrap_out is not None:
            print(f"OUTLINE_DESTS={struct['outline_dests']!r}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except RuntimeError as exc:
        print(f"PDF BUILD FAIL: {exc}", file=sys.stderr)
        raise SystemExit(1)
