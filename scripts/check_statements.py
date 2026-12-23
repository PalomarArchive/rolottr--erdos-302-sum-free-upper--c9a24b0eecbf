#!/usr/bin/env python3
"""Verify statement and definition identity across Challenge.lean, Solution.lean,
Erdos302/Defs.lean, Erdos302/Main.lean, Erdos302/Witnesses.lean, Erdos302/Upstream.lean,
comparator.json, and the vendored upstream FormalConjectures-ErdosProblems-302.lean.txt.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UPSTREAM_PATH = ROOT / "upstream/FormalConjectures-ErdosProblems-302.lean.txt"
UPSTREAM_SHA256 = "e21d9ae799c5ff8b9d4e5bb7edf91e99b9ddd3f63c0c791e41e608a40ff14c27"
UPSTREAM_BYTES = 6065

COMPARED_THEOREMS = [
    ("Erdos302.upper_0_8429742", "upper_0_8429742", "Erdos302/Main.lean", "upper_0_8429742_thm"),
    ("Erdos302.limsup_le_0_8429742", "limsup_le_0_8429742", "Erdos302/Main.lean", "limsup_le_0_8429742_thm"),
    ("Erdos302.upper_0_842975", "upper_0_842975", "Erdos302/Main.lean", "upper_0_842975_thm"),
    ("Erdos302.erdos_302.variants.upper_0_8461739827964010", "erdos_302.variants.upper_0_8461739827964010", "Erdos302/Main.lean", "erdos_302.variants.upper_0_8461739827964010_thm"),
    ("Erdos302.erdos_302.variants.upper_nine_tenths", "erdos_302.variants.upper_nine_tenths", "Erdos302/Main.lean", "erdos_302.variants.upper_nine_tenths_thm"),
    ("Erdos302.witness_exists_f", "witness_exists_f", "Erdos302/Witnesses.lean", "witness_exists_f_thm"),
    ("Erdos302.witness_noTriple_1_to_5", "witness_noTriple_1_to_5", "Erdos302/Witnesses.lean", "witness_noTriple_1_to_5_thm"),
    ("Erdos302.witness_hasTriple_2_3_6", "witness_hasTriple_2_3_6", "Erdos302/Witnesses.lean", "witness_hasTriple_2_3_6_thm"),
    ("Erdos302.witness_maxCard_6", "witness_maxCard_6", "Erdos302/Witnesses.lean", "witness_maxCard_6_thm"),
]


def norm_ws(s: str) -> str:
    return " ".join(s.split())


def extract_def(text: str, name: str) -> str:
    pat = re.compile(rf"(?ms)^def {re.escape(name)}\b.*?(?=\n\n|\nend\b|\Z)")
    m = pat.search(text)
    if not m:
        raise ValueError(f"Definition {name!r} not found")
    return norm_ws(m.group(0))


def extract_theorem_sig(text: str, name: str) -> str:
    pat = re.compile(rf"(?ms)^theorem {re.escape(name)}\b(.*?):=")
    m = pat.search(text)
    if not m:
        raise ValueError(f"Theorem {name!r} not found")
    return norm_ws(m.group(1))


def check_all(overrides: dict[str, str] | None = None) -> list[str]:
    ov = overrides or {}

    def read(rel: str) -> str:
        return ov[rel] if rel in ov else (ROOT / rel).read_text(encoding="utf-8")

    errors: list[str] = []

    up_bytes = ov["upstream_bytes"].encode("utf-8") if "upstream_bytes" in ov else UPSTREAM_PATH.read_bytes()
    actual_sha = hashlib.sha256(up_bytes).hexdigest()
    if actual_sha != UPSTREAM_SHA256 or len(up_bytes) != UPSTREAM_BYTES:
        errors.append(f"upstream digest/size mismatch: sha={actual_sha} len={len(up_bytes)}")

    up_text = read("upstream/FormalConjectures-ErdosProblems-302.lean.txt")
    defs_text = read("Erdos302/Defs.lean")
    up_lean = read("Erdos302/Upstream.lean")
    chal_text = read("Challenge.lean")
    sol_text = read("Solution.lean")
    main_text = read("Erdos302/Main.lean")
    wit_text = read("Erdos302/Witnesses.lean")
    comp = json.loads(read("comparator.json"))

    for dname in ("NoUnitFractionTriple", "IsMaxNoTripleCard"):
        try:
            d_up = extract_def(up_text, dname)
            d_def = extract_def(defs_text, dname)
            d_br = extract_def(up_lean, dname)
            d_ch = extract_def(chal_text, dname)
            if not (d_up == d_def == d_br == d_ch):
                errors.append(f"{dname} definition mismatch across upstream/Defs/Upstream/Challenge")
        except ValueError as e:
            errors.append(str(e))

    for up_thm in ("erdos_302.variants.upper_nine_tenths", "erdos_302.variants.upper_0_8461739827964010"):
        try:
            s_up = extract_theorem_sig(up_text, up_thm)
            s_ch = extract_theorem_sig(chal_text, up_thm)
            s_so = extract_theorem_sig(sol_text, up_thm)
            if not (s_up == s_ch == s_so):
                errors.append(f"Upstream signature mismatch for {up_thm}")
        except ValueError as e:
            errors.append(str(e))

    expected_names = [row[0] for row in COMPARED_THEOREMS]
    if comp.get("theorem_names") != expected_names:
        errors.append("comparator.json theorem_names mismatch")
    if comp.get("challenge_module") != "Challenge" or comp.get("solution_module") != "Solution":
        errors.append("comparator.json challenge/solution module mismatch")

    for full_name, short_name, backing_file, backing_name in COMPARED_THEOREMS:
        backing_text = main_text if backing_file == "Erdos302/Main.lean" else wit_text
        try:
            s_ch = extract_theorem_sig(chal_text, short_name)
            s_so = extract_theorem_sig(sol_text, short_name)
            s_bk = extract_theorem_sig(backing_text, backing_name)
            if not (s_ch == s_so == s_bk):
                errors.append(f"Signature mismatch for {full_name} across Challenge/Solution/{backing_file}")
        except ValueError as e:
            errors.append(str(e))

    return errors


def self_test() -> int:
    base_chal = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    base_defs = (ROOT / "Erdos302/Defs.lean").read_text(encoding="utf-8")
    base_comp = (ROOT / "comparator.json").read_text(encoding="utf-8")
    base_up_b = UPSTREAM_PATH.read_text(encoding="utf-8")

    faults = [
        ("corrupted_upstream_digest", {"upstream_bytes": base_up_b + " "}),
        ("corrupted_NoUnitFractionTriple", {"Erdos302/Defs.lean": base_defs.replace("(1 : ℚ) / b + (1 : ℚ) / c", "(1 : ℚ) / b + (2 : ℚ) / c", 1)}),
        ("corrupted_IsMaxNoTripleCard", {"Challenge.lean": base_chal.replace("Finset.Icc 1 N", "Finset.Icc 0 N", 1)}),
        ("corrupted_upper_bound_constant", {"Challenge.lean": base_chal.replace("(8429742 : ℝ)", "(8429743 : ℝ)", 1)}),
        ("corrupted_upstream_theorem_sig", {"Challenge.lean": base_chal.replace("(9 : ℝ) / 10", "(9 : ℝ) / 11", 1)}),
        ("corrupted_comparator_list", {"comparator.json": base_comp.replace("Erdos302.witness_maxCard_6", "Erdos302.witness_maxCard_7", 1)}),
    ]
    caught = 0
    for name, ov in faults:
        errs = check_all(ov)
        if errs:
            caught += 1
            print(f"VIOLATION: {name} -> {errs[0]}")
        else:
            print(f"ERROR: planted fault {name} was NOT caught!")
            return 1
    clean_errs = check_all()
    if clean_errs:
        print(f"ERROR: clean control failed: {clean_errs}")
        return 1
    print(f"CONTROL_OK: {caught}/{len(faults)} planted statement faults rejected")
    return 10


def main() -> int:
    if "--self-test" in sys.argv:
        return self_test()
    errs = check_all()
    if errs:
        for e in errs:
            print("VIOLATION:", e)
        return 1
    print("STATEMENT_CHECK_PASS: 2 verbatim definitions + 9 compared theorems + upstream SHA-256 verified")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
