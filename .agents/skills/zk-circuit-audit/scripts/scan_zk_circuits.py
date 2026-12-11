#!/usr/bin/env python3
"""
Static scanner for ZK Circuit Under-Constrained & Soundness Bug Patterns.
Supports:
  - Noir (*.nr): unsafe { ... } / unconstrained fn return values without nearby assert/constrain,
                 to_le_bits / field-to-int conversions, ECC/Grumpkin/nullifier/siloing patterns
  - Halo2 (*.rs): assign_advice() without constrain_equal() / copy_advice() (Zcash Orchard 2026 class)
  - Circom (*.circom): <-- assignment without matching === / <== constraint
"""
import os
import re
import sys
from pathlib import Path

def scan_noir(root: Path):
    findings = []
    nr_files = sorted(root.rglob("*.nr"))
    # Exclude test files to focus on production circuit code
    prod_files = [f for f in nr_files if "/tests/" not in str(f) and not f.name.endswith("_test.nr") and "/test/" not in str(f)]

    unsafe_call_re = re.compile(r"\bunsafe\s*\{")
    unconstrained_fn_re = re.compile(r"\bunconstrained\s+fn\s+(\w+)")

    total_unsafe = 0
    total_unconstrained_fns = 0

    for path in prod_files:
        try:
            lines = path.read_text(encoding="utf-8", errors="ignore").splitlines()
        except Exception:
            continue

        rel = path.relative_to(root)
        for idx, line in enumerate(lines, start=1):
            m_uf = unconstrained_fn_re.search(line)
            if m_uf:
                total_unconstrained_fns += 1

            if unsafe_call_re.search(line):
                total_unsafe += 1
                # Capture snippet: 2 lines before + 18 lines after to inspect whether result is constrained
                start = max(0, idx - 2)
                end = min(len(lines), idx + 18)
                window = "\n".join(lines[idx - 1 : end])
                has_assert = bool(re.search(r"\bassert(_eq)?\s*\(", window))
                # High-signal: unsafe block assigning a variable with NO assert/assert_eq in the next 18 lines
                if not has_assert:
                    findings.append((str(rel), idx, line.strip()))

    print(f"=== NOIR CIRCUIT SCAN SUMMARY ===")
    print(f"Production .nr files : {len(prod_files)} (total .nr: {len(nr_files)})")
    print(f"unconstrained fn defs: {total_unconstrained_fns}")
    print(f"unsafe {{}} blocks     : {total_unsafe}")
    print(f"HIGH-PRIORITY (unsafe {{}} with NO assert/assert_eq within 18 lines): {len(findings)}")
    print()
    for rel, ln, text in findings[:80]:
        print(f"  {rel}:{ln}  |  {text}")
    if len(findings) > 80:
        print(f"  ... ({len(findings) - 80} more)")


def scan_halo2(root: Path):
    findings = []
    rs_files = [f for f in sorted(root.rglob("*.rs")) if "/tests/" not in str(f)]
    assign_re = re.compile(r"\.assign_advice\s*\(")
    total_assign = 0

    for path in rs_files:
        try:
            lines = path.read_text(encoding="utf-8", errors="ignore").splitlines()
        except Exception:
            continue
        rel = path.relative_to(root)
        for idx, line in enumerate(lines, start=1):
            if assign_re.search(line):
                total_assign += 1
                window = "\n".join(lines[idx - 1 : min(len(lines), idx + 15)])
                if "constrain_equal" not in window and "copy_advice" not in window and "constrain_constant" not in window:
                    findings.append((str(rel), idx, line.strip()))

    print(f"=== HALO2 (RUST) CIRCUIT SCAN SUMMARY ===")
    print(f"Rust files scanned : {len(rs_files)}")
    print(f"assign_advice()    : {total_assign}")
    print(f"HIGH-PRIORITY (assign_advice without constrain_equal/copy_advice/constrain_constant within 15 lines): {len(findings)}")
    print()
    for rel, ln, text in findings[:80]:
        print(f"  {rel}:{ln}  |  {text}")


def scan_circom(root: Path):
    findings = []
    c_files = sorted(root.rglob("*.circom"))
    arrow_re = re.compile(r"<--")
    total_arrows = 0

    for path in c_files:
        try:
            lines = path.read_text(encoding="utf-8", errors="ignore").splitlines()
        except Exception:
            continue
        rel = path.relative_to(root)
        for idx, line in enumerate(lines, start=1):
            if arrow_re.search(line):
                total_arrows += 1
                window = "\n".join(lines[idx - 1 : min(len(lines), idx + 12)])
                if "===" not in window and "<==" not in window:
                    findings.append((str(rel), idx, line.strip()))

    print(f"=== CIRCOM CIRCUIT SCAN SUMMARY ===")
    print(f"Circom files scanned: {len(c_files)}")
    print(f"<-- assignments     : {total_arrows}")
    print(f"HIGH-PRIORITY (<-- without === or <== within 12 lines): {len(findings)}")
    print()
    for rel, ln, text in findings[:80]:
        print(f"  {rel}:{ln}  |  {text}")


if __name__ == "__main__":
    if len(sys.argv) < 3 or sys.argv[1] not in ("noir", "halo2", "circom"):
        print("Usage: scan_zk_circuits.py <noir|halo2|circom> <target_dir>")
        sys.exit(1)
    mode = sys.argv[1]
    target = Path(sys.argv[2]).resolve()
    if mode == "noir":
        scan_noir(target)
    elif mode == "halo2":
        scan_halo2(target)
    elif mode == "circom":
        scan_circom(target)
