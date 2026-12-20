"""Master deterministic replay and frozen-output verification runner.

Usage:
  PYTHONOPTIMIZE=1 python -B -X utf8 -W error verification/run_all.py --freeze
      Runs all 6 verification scripts via `PYTHONOPTIMIZE=1 python -B -X utf8 -W error`,
      performs a static AST hygiene audit (0 floats, 0 asserts, stdlib-only imports),
      writes LF-normalized outputs to verification/frozen/<stem>_RESULTS.out,
      and writes verification/certificates/fact_summary.json with SHA-256 digests
      and structured computational Facts 1-6.

  PYTHONOPTIMIZE=1 python -B -X utf8 -W error verification/run_all.py --verify
      Runs all 6 verification scripts and verifies byte-for-byte agreement with
      verification/frozen/<stem>_RESULTS.out and verification/certificates/fact_summary.json,
      plus 0 .pyc / __pycache__ artifacts.

Guardrails:
- Pure Python standard library only (int, zero floats, zero asserts, zero external deps).
- Fail-closed under PYTHONOPTIMIZE=1.
"""

from __future__ import annotations

import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time


SCRIPTS = [
    "verify_self_dual_op5.py",
    "verify_tight_census_golay.py",
    "verify_line_cubic_and_defect.py",
    "verify_op4_z8_transfer.py",
    "verify_op4_strata_splices.py",
    "verify_op4_one_ancilla.py",
]

FACT_PREFIXES = {
    "FACT1_JSON: ": "fact_1_op5_atlas",
    "FACT2_JSON: ": "fact_2_tight_census_golay",
    "FACT3_JSON: ": "fact_3_line_cubic_and_defect",
    "FACT4_JSON: ": "fact_4_op4_z8_transfer",
    "FACT5_JSON: ": "fact_5_op4_strata_splices",
    "FACT6_JSON: ": "fact_6_op4_one_ancilla",
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


EXACT_MATH_ALLOWLIST = frozenset({"comb", "factorial", "gcd", "isqrt", "lcm", "perm"})


def audit_python_hygiene(py_files: list[Path]) -> None:
    """Hardened static AST hygiene check (A3-4, P2-12):
    - 0 assert statements
    - 0 float literals, 0 float name references/calls
    - math.* (under any import alias) restricted strictly to exact integer functions
    - 0 augmented true-division (/=), 0 negative integer exponents (2**-1)
    - 0 true-division (/) outside Fraction/Path files or with any int constant operand
    - stdlib-only absolute imports
    """
    stdlib = sys.stdlib_module_names
    for path in py_files:
        src = path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(path))
        has_fraction_or_path = False
        math_aliases: set[str] = {"math"}
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name == "math":
                        math_aliases.add(alias.asname or alias.name)
            elif isinstance(node, ast.ImportFrom) and node.module in ("fractions", "pathlib"):
                has_fraction_or_path = True
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                raise RuntimeError(f"HYGIENE FAIL: assert statement in {path.name}:{node.lineno}")
            if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
                raise RuntimeError(f"HYGIENE FAIL: float literal in {path.name}:{node.lineno}")
            if isinstance(node, ast.Name) and node.id == "float":
                raise RuntimeError(f"HYGIENE FAIL: float reference in {path.name}:{node.lineno}")
            if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id in math_aliases:
                if node.attr not in EXACT_MATH_ALLOWLIST:
                    raise RuntimeError(
                        f"HYGIENE FAIL: non-exact {node.value.id}.{node.attr} in {path.name}:{node.lineno}"
                    )
            if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
                raise RuntimeError(f"HYGIENE FAIL: augmented true-division '/=' in {path.name}:{node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
                rhs = node.right
                is_neg_exp = (
                    (isinstance(rhs, ast.Constant) and isinstance(rhs.value, int) and rhs.value < 0)
                    or (
                        isinstance(rhs, ast.UnaryOp)
                        and isinstance(rhs.op, ast.USub)
                        and isinstance(rhs.operand, ast.Constant)
                        and isinstance(rhs.operand.value, int)
                        and rhs.operand.value > 0
                    )
                )
                if is_neg_exp:
                    raise RuntimeError(f"HYGIENE FAIL: negative exponent '**' in {path.name}:{node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                if not has_fraction_or_path:
                    raise RuntimeError(
                        f"HYGIENE FAIL: true-division '/' in file without Fraction/Path: {path.name}:{node.lineno}"
                    )
                if (
                    (isinstance(node.left, ast.Constant) and isinstance(node.left.value, int))
                    or (isinstance(node.right, ast.Constant) and isinstance(node.right.value, int))
                ):
                    raise RuntimeError(
                        f"HYGIENE FAIL: true-division '/' with int constant in {path.name}:{node.lineno}"
                    )
            if isinstance(node, ast.Import):
                for alias in node.names:
                    top = alias.name.split(".")[0]
                    if top not in stdlib:
                        raise RuntimeError(f"HYGIENE FAIL: non-stdlib import '{top}' in {path.name}:{node.lineno}")
            if isinstance(node, ast.ImportFrom):
                if node.level != 0 or node.module is None:
                    raise RuntimeError(f"HYGIENE FAIL: relative import in {path.name}:{node.lineno}")
                top = node.module.split(".")[0]
                if top not in stdlib:
                    raise RuntimeError(f"HYGIENE FAIL: non-stdlib import '{top}' in {path.name}:{node.lineno}")
                if node.module == "math":
                    for alias in node.names:
                        if alias.name == "*" or alias.name not in EXACT_MATH_ALLOWLIST:
                            raise RuntimeError(
                                f"HYGIENE FAIL: non-exact from math import {alias.name} in {path.name}:{node.lineno}"
                            )


def check_no_bytecode(verif_dir: Path) -> None:
    for p in verif_dir.rglob("*"):
        if p.name == "__pycache__" or p.suffix == ".pyc":
            raise RuntimeError(f"HYGIENE FAIL: bytecode artifact present: {p.relative_to(verif_dir)}")


def run_script(repo_root: Path, script_path: Path) -> tuple[bytes, int]:
    t0 = time.monotonic_ns()
    clean_env = dict(os.environ)
    clean_env["PYTHONOPTIMIZE"] = "1"
    proc = subprocess.run(
        [sys.executable, "-B", "-X", "utf8", "-W", "error", str(script_path)],
        cwd=str(repo_root),
        env=clean_env,
        capture_output=True,
        check=False,
    )
    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    if proc.returncode != 0:
        sys.stderr.write(f"[FAIL] {script_path.name} exited with code {proc.returncode}\n")
        if proc.stdout:
            sys.stderr.write(proc.stdout.decode("utf-8", errors="replace"))
        if proc.stderr:
            sys.stderr.write(proc.stderr.decode("utf-8", errors="replace"))
        sys.exit(proc.returncode or 1)
    if proc.stderr:
        sys.stderr.write(f"[FAIL] {script_path.name} emitted unexpected stderr:\n")
        sys.stderr.write(proc.stderr.decode("utf-8", errors="replace"))
        sys.exit(1)
    text = proc.stdout.decode("utf-8")
    normalized = text.replace("\r\n", "\n").replace("\r", "\n")
    return normalized.encode("utf-8"), elapsed_ms


def extract_facts(text: str, facts_out: dict) -> None:
    for line in text.splitlines():
        for prefix, key in FACT_PREFIXES.items():
            if line.startswith(prefix):
                payload = json.loads(line[len(prefix):])
                require(key not in facts_out, f"Duplicate fact key {key}")
                facts_out[key] = payload


def report_first_diff(name: str, expected: bytes, actual: bytes) -> None:
    exp_lines = expected.decode("utf-8").splitlines()
    act_lines = actual.decode("utf-8").splitlines()
    n = max(len(exp_lines), len(act_lines))
    for idx in range(n):
        e = exp_lines[idx] if idx < len(exp_lines) else "<EOF>"
        a = act_lines[idx] if idx < len(act_lines) else "<EOF>"
        if e != a:
            sys.stderr.write(
                f"[MISMATCH] {name} differs at line {idx + 1}:\n"
                f"  frozen: {e}\n"
                f"  actual: {a}\n"
            )
            return
    sys.stderr.write(
        f"[MISMATCH] {name} byte lengths differ: frozen={len(expected)}, actual={len(actual)}\n"
    )


def main() -> None:
    args = sys.argv[1:]
    if args == ["--freeze"]:
        freeze_mode = True
    elif args in ([], ["--verify"]):
        freeze_mode = False
    else:
        sys.stderr.write(
            "Usage: PYTHONOPTIMIZE=1 python -B -X utf8 -W error verification/run_all.py [--freeze|--verify]\n"
        )
        sys.exit(2)

    verif_dir = Path(__file__).resolve().parent
    repo_root = verif_dir.parent
    frozen_dir = verif_dir / "frozen"
    cert_dir = verif_dir / "certificates"
    if freeze_mode:
        frozen_dir.mkdir(parents=True, exist_ok=True)
        cert_dir.mkdir(parents=True, exist_ok=True)
    summary_path = cert_dir / "fact_summary.json"

    # Static AST hygiene audit across all Python files under verification/
    all_py = sorted(verif_dir.rglob("*.py"))
    audit_python_hygiene(all_py)

    script_entries = []
    facts: dict = {}
    total_ms = 0

    mode_label = "FREEZE" if freeze_mode else "VERIFY"
    print(f"=== Seam-Isotropy & Self-Dual Cubic Verification Suite ({mode_label}) ===")
    print(f"[HYGIENE] Static AST audit passed on {len(all_py)} scripts (0 floats, 0 asserts, stdlib-only)")

    for script_name in SCRIPTS:
        script_path = verif_dir / script_name
        if not script_path.is_file():
            sys.stderr.write(f"[FAIL] Missing verification script: {script_name}\n")
            sys.exit(1)
        out_bytes, elapsed_ms = run_script(repo_root, script_path)
        total_ms += elapsed_ms
        out_text = out_bytes.decode("utf-8")
        extract_facts(out_text, facts)

        frozen_name = f"{script_path.stem}_RESULTS.out"
        frozen_path = frozen_dir / frozen_name
        digest = hashlib.sha256(out_bytes).hexdigest()
        line_count = len(out_text.splitlines())

        if freeze_mode:
            frozen_path.write_bytes(out_bytes)
            print(f"[FROZEN] {script_name:<34s} {elapsed_ms:6d} ms  sha256={digest[:16]}  bytes={len(out_bytes)}")
        else:
            if not frozen_path.is_file():
                sys.stderr.write(f"[FAIL] Missing frozen output: frozen/{frozen_name}\n")
                sys.exit(1)
            expected_bytes = frozen_path.read_bytes()
            if out_bytes != expected_bytes:
                report_first_diff(script_name, expected_bytes, out_bytes)
                sys.exit(1)
            print(f"[MATCH ] {script_name:<34s} {elapsed_ms:6d} ms  sha256={digest[:16]}  bytes={len(out_bytes)}")

        script_entries.append(
            {
                "bytes": len(out_bytes),
                "frozen_file": f"frozen/{frozen_name}",
                "lines": line_count,
                "script": script_name,
                "sha256": digest,
            }
        )

    expected_fact_keys = sorted(FACT_PREFIXES.values())
    if sorted(facts.keys()) != expected_fact_keys:
        sys.stderr.write(f"[FAIL] Missing facts: got {sorted(facts.keys())}, expected {expected_fact_keys}\n")
        sys.exit(1)

    ledger = {
        "facts": facts,
        "scripts": script_entries,
    }
    ledger_bytes = (json.dumps(ledger, indent=2, sort_keys=True) + "\n").encode("utf-8")

    if freeze_mode:
        summary_path.write_bytes(ledger_bytes)
        print(f"Wrote deterministic ledger: certificates/fact_summary.json ({len(ledger_bytes)} bytes)")
    else:
        if not summary_path.is_file():
            sys.stderr.write("[FAIL] Missing ledger: certificates/fact_summary.json\n")
            sys.exit(1)
        stored_bytes = summary_path.read_bytes()
        if stored_bytes != ledger_bytes:
            sys.stderr.write("[FAIL] certificates/fact_summary.json does not match clean replay ledger!\n")
            sys.exit(1)
        print("Verified deterministic ledger: certificates/fact_summary.json (byte-for-byte EXACT)")

    check_no_bytecode(verif_dir)
    print(f"ALL {len(SCRIPTS)} VERIFICATION SCRIPTS PASSED ({total_ms} ms total, 0 .pyc artifacts)")


if __name__ == "__main__":
    main()
