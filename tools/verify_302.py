#!/usr/bin/env python3
"""
Independent exact-integer Gate-0 verifier for the Erdős #302 pure-kernel Lean 4 certificate suite.

Directly parses the Lean 4 certificate data modules (`Erdos302/Levels/Jumps.lean`,
`Erdos302/ExtData.lean`, and `Erdos302/ExtData/*.lean`) using Python 3 standard library only
(zero third-party dependencies, zero `assert` statements, exact `int`/`Fraction` arithmetic
throughout).

Verifies:
  1. All 29 prime prefixes `ps_0..ps_29`, `Q_extra`, primality, nodup, and disjointness.
  2. Jump-list monotonicity/bounds and exact 3-way `mergeCheck` priority-recurrence masses
     `mass_1 .. mass_29` for all 29 levels (matching Lean `Checker.mergeCheck` verbatim).
  3. All 1,432 exterior windows in `ExtData`: exact `IsTriple`, `c < L`, `P`-smooth/`Q_extra`-smooth
     factorization, `inactExt` global first-touch certification, pairwise label disjointness, and
     exact `extMass`.
  4. Exact rational interior + exterior omission density and combined upper bound
     `limsup f(N)/N <= 8429742 / 10000000` (printing human-readable floats and margins beside
     exact integer-scaled bounds).
  5. Direction-aware `--self-test` invoking real verification functions on planted faults
     (exiting 10 with `VIOLATION:` on each planted fault, and exiting 0 with `CONTROL_OK` on
     the restored valid data).

Scope note: This Gate-0 script independently checks prime/jump-list/merge-mass arithmetic,
all 1,432 exterior windows + 303 `inactExt` first-touch bounds, and the final rational density
bound; the per-level LP dual packing and 3-way branch certificates (`Erdos302/Levels/L00..L28`,
590,452 rows) are verified inside the Lean 4 kernel and replayed by `leanchecker`.
"""
import argparse
import hashlib
import json
import math
import os
import re
import sys
from fractions import Fraction


VIOLATION_EXIT = 10
DEFAULT_BOUND_NUM = 8429742
DEFAULT_BOUND_DEN = 10000000


class VerificationViolation(Exception):
    """Raised when an exact mathematical check fails."""


def fail_violation(msg: str) -> None:
    print(f"VIOLATION: {msg}", file=sys.stderr)
    raise SystemExit(VIOLATION_EXIT)


def is_prime_exact(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def is_smooth_exact(primes, n: int) -> bool:
    if n <= 0:
        return False
    rem = n
    for p in primes:
        while rem % p == 0:
            rem //= p
    return rem == 1


def is_active_bound_exact(primes, m: int, s: int) -> bool:
    """Exact mirror of Lean `Checker.isActiveBound`: checks whether `s` lies in any
    `primes`-smooth triple `(a, b, c)` with `c <= m` using divisor enumeration on `s^2`."""
    if s <= 1 or m < s:
        return False
    # Generate all divisors of s^2 using prime factorization of s (which is P-smooth)
    divs = [1]
    rem = s
    for p in primes:
        e = 0
        while rem % p == 0:
            rem //= p
            e += 1
        if e > 0:
            cur = list(divs)
            pe = 1
            for _ in range(2 * e):
                pe *= p
                for d in cur:
                    divs.append(d * pe)
    if rem != 1:
        raise VerificationViolation(f"is_active_bound_exact called on non-smooth s={s}")
    sq = s * s
    for k in divs:
        if 1 <= k < s:
            q = sq // k
            if (s + q <= m) or (2 * k < s and q - s <= m) or (s < 2 * k):
                return True
    return False


def parse_nat_def(text: str, name: str) -> int:
    m = re.search(rf"def\s+{re.escape(name)}\s*:\s*(?:ℕ|Nat)\s*:=\s*(\d+)", text)
    if not m:
        raise VerificationViolation(f"Missing nat definition {name}")
    return int(m.group(1))


def parse_nat_list_def(text: str, name: str):
    m = re.search(rf"def\s+{re.escape(name)}\s*:\s*List\s+(?:ℕ|Nat)\s*:=\s*\[([^\]]*)\]", text)
    if not m:
        raise VerificationViolation(f"Missing List Nat definition {name}")
    body = m.group(1).strip()
    if not body:
        return []
    return [int(x.strip()) for x in body.split(",") if x.strip()]


def parse_pair_list_def(text: str, name: str):
    m = re.search(rf"def\s+{re.escape(name)}\s*:\s*List\s+\((?:ℕ|Nat)\s*×\s*(?:ℕ|Nat)\)\s*:=\s*\[([^\]]*)\]", text)
    if not m:
        raise VerificationViolation(f"Missing pair list definition {name}")
    body = m.group(1).strip()
    if not body:
        return []
    return [(int(a), int(b)) for a, b in re.findall(r"\((\d+)\s*,\s*(\d+)\)", body)]


def parse_jumps_lean(jumps_path: str):
    with open(jumps_path, "r", encoding="utf-8") as f:
        text = f.read()
    K_SC = parse_nat_def(text, "K_SC")
    X_init = parse_nat_def(text, "X_init")
    ps_0 = parse_nat_list_def(text, "ps_0")
    jumps_0 = parse_pair_list_def(text, "jumps_0")
    levels = []
    for j in range(1, 30):
        levels.append({
            "index": j,
            "p": parse_nat_def(text, f"p_{j}"),
            "X": parse_nat_def(text, f"X_{j}"),
            "ps": parse_nat_list_def(text, f"ps_{j}"),
            "jumps": parse_pair_list_def(text, f"jumps_{j}"),
            "mass": parse_nat_def(text, f"mass_{j}"),
        })
    Q_extra = parse_nat_list_def(text, "Q_extra")
    return {
        "K_SC": K_SC,
        "X_init": X_init,
        "ps_0": ps_0,
        "jumps_0": jumps_0,
        "levels": levels,
        "Q_extra": Q_extra,
    }


def parse_extdata_lean(ext_path: str):
    parts = []
    sub_dir = os.path.join(os.path.dirname(ext_path), "ExtData")
    if os.path.isdir(sub_dir):
        base_file = os.path.join(sub_dir, "Base.lean")
        if os.path.isfile(base_file):
            with open(base_file, "r", encoding="utf-8") as f:
                parts.append(f.read())
        for fn in sorted(os.listdir(sub_dir)):
            if fn.endswith(".lean") and fn != "Base.lean":
                with open(os.path.join(sub_dir, fn), "r", encoding="utf-8") as f:
                    parts.append(f.read())
    with open(ext_path, "r", encoding="utf-8") as f:
        parts.append(f.read())
    text = "\n".join(parts)
    ext_mass = parse_nat_def(text, "extMass")
    inact_ext = parse_pair_list_def(text, "inactExt")
    wins = []
    for m in re.finditer(
        r"⟨(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)⟩",
        text,
    ):
        wins.append(tuple(int(g) for g in m.groups()))
    if not wins:
        raise VerificationViolation("Parsed 0 exterior windows from ExtData.lean")
    return {"extMass": ext_mass, "inactExt": inact_ext, "wins": wins}


def verify_jump_list_valid(X: int, jumps) -> None:
    prev_a = 0
    prev_v = 0
    for a, v in jumps:
        if not (prev_a < a <= X):
            raise VerificationViolation(f"Jump position out of strict order: prev={prev_a}, a={a}, X={X}")
        if not (prev_v <= v):
            raise VerificationViolation(f"Jump values non-monotone at a={a}: prev={prev_v}, v={v}")
        prev_a = a
        prev_v = v


def merge_check_exact(p: int, X: int, K: int, jP, jC) -> int:
    """Exact mirror of Lean `Checker.mergeCheck`."""
    jD = [(p * a, v) for a, v in jC]
    iC = iP = iD = 0
    vC = vP = vD = 0
    pos = 1
    acc = 0
    lenC, lenP, lenD = len(jC), len(jP), len(jD)
    while pos <= X:
        while iC < lenC and jC[iC][0] <= pos:
            vC = jC[iC][1]
            iC += 1
        while iP < lenP and jP[iP][0] <= pos:
            vP = jP[iP][1]
            iP += 1
        while iD < lenD and jD[iD][0] <= pos:
            vD = jD[iD][1]
            iD += 1
        if vP + vD > vC:
            raise VerificationViolation(
                f"Priority recurrence violated at p={p}, pos={pos}: vP={vP} + vD={vD} > vC={vC}"
            )
        d = vC - (vP + vD)
        nC = jC[iC][0] if iC < lenC else X + 1
        nP = jP[iP][0] if iP < lenP else X + 1
        nD = jD[iD][0] if iD < lenD else X + 1
        hi = min(X + 1, nC, nP, nD)
        if not (pos < hi):
            raise VerificationViolation(f"mergeCheck stalled at pos={pos}, hi={hi}")
        seg = (K * d * (hi - pos)) // (pos * hi)
        acc += seg
        pos = hi
    return acc


def verify_all_levels(jumps_data) -> dict:
    K_SC = jumps_data["K_SC"]
    if K_SC <= 0:
        raise VerificationViolation(f"Non-positive K_SC={K_SC}")
    ps_prev = list(jumps_data["ps_0"])
    if ps_prev:
        raise VerificationViolation(f"Expected empty ps_0, got {ps_prev}")
    X_prev = jumps_data["X_init"]
    j_prev = list(jumps_data["jumps_0"])
    verify_jump_list_valid(X_prev, j_prev)

    interior_omission = Fraction(0, 1)
    level_summaries = []
    for lv in jumps_data["levels"]:
        j = lv["index"]
        p = lv["p"]
        X = lv["X"]
        ps = lv["ps"]
        jumps = lv["jumps"]
        mass_claimed = lv["mass"]

        if not is_prime_exact(p):
            raise VerificationViolation(f"Level {j}: p={p} is not prime")
        if p in ps_prev:
            raise VerificationViolation(f"Level {j}: duplicate prime p={p}")
        expected_ps = [p] + ps_prev
        if ps != expected_ps:
            raise VerificationViolation(f"Level {j}: ps mismatch {ps} != {expected_ps}")
        if X > X_prev:
            raise VerificationViolation(f"Level {j}: X={X} > X_prev={X_prev}")
        verify_jump_list_valid(X, jumps)

        mass_recomputed = merge_check_exact(p, X, K_SC, j_prev, jumps)
        if mass_recomputed != mass_claimed:
            raise VerificationViolation(
                f"Level {j} (p={p}): mergeCheck mass mismatch {mass_recomputed} != {mass_claimed}"
            )
        cd = Fraction(1, 1)
        for q in ps_prev:
            cd *= Fraction(q - 1, q)
        contrib = cd * Fraction(mass_recomputed, K_SC)
        interior_omission += contrib
        level_summaries.append({
            "level": j,
            "p": p,
            "X": X,
            "num_jumps": len(jumps),
            "mass": mass_recomputed,
            "contrib_float": float(contrib),
        })
        ps_prev = ps
        X_prev = X
        j_prev = jumps

    return {
        "ps_29": ps_prev,
        "interior_omission": interior_omission,
        "levels": level_summaries,
    }


def verify_exterior_windows(ps_29, Q_extra, K_SC: int, ext_data) -> dict:
    for q in Q_extra:
        if not is_prime_exact(q):
            raise VerificationViolation(f"Q_extra contains non-prime {q}")
    if len(set(Q_extra)) != len(Q_extra):
        raise VerificationViolation("Q_extra contains duplicates")
    overlap = set(ps_29) & set(Q_extra)
    if overlap:
        raise VerificationViolation(f"Q_extra overlaps ps_29: {sorted(overlap)}")

    # Independently verify every inactExt entry (s, ft): s < 4^8, ft > 0, isActiveBound ps_29 (ft-1) s == False
    ft_map = {}
    for s, ft in ext_data["inactExt"]:
        if not (0 < s < 4**8 and ft > 0):
            raise VerificationViolation(f"Invalid inactExt entry {(s, ft)}")
        if not is_smooth_exact(ps_29, s):
            raise VerificationViolation(f"inactExt entry s={s} is not ps_29-smooth")
        if is_active_bound_exact(ps_29, ft - 1, s):
            raise VerificationViolation(f"inactExt entry {(s, ft)} is actually active at m={ft-1}")
        ft_map[s] = ft

    seen = set()
    acc = 0
    for idx, (a, b, c, L, sa, ra, sb, rb, sc, rc) in enumerate(ext_data["wins"]):
        if not (0 < a < b < c < L and a * (b + c) == b * c and c < 4**11):
            raise VerificationViolation(f"ExtWin[{idx}] invalid triple/cutoff: {(a, b, c, L)}")
        for lbl, sx, rx in ((a, sa, ra), (b, sb, rb), (c, sc, rc)):
            if not (sx > 0 and rx > 0 and sx * rx == lbl):
                raise VerificationViolation(f"ExtWin[{idx}] bad factorization {lbl} != {sx}*{rx}")
            if not is_smooth_exact(ps_29, sx):
                raise VerificationViolation(f"ExtWin[{idx}] sx={sx} not ps_29-smooth")
            if not is_smooth_exact(Q_extra, rx):
                raise VerificationViolation(f"ExtWin[{idx}] rx={rx} not Q_extra-smooth")
            if sx != 1:
                if sx not in ft_map:
                    raise VerificationViolation(f"ExtWin[{idx}] sx={sx} missing from inactExt")
                ft = ft_map[sx]
                if not (L <= rx * ft):
                    raise VerificationViolation(
                        f"ExtWin[{idx}] isolation fails for x={lbl}: L={L} > rx*ft={rx}*{ft}={rx*ft}"
                    )
            if lbl in seen:
                raise VerificationViolation(f"ExtWin[{idx}] duplicate exterior label {lbl}")
            seen.add(lbl)
        seg = (K_SC * (L - c)) // (c * L)
        acc += seg

    if acc != ext_data["extMass"]:
        raise VerificationViolation(f"extMass mismatch: recomputed {acc} != claimed {ext_data['extMass']}")

    Q_all = list(ps_29) + list(Q_extra)
    cd_all = Fraction(1, 1)
    for q in Q_all:
        cd_all *= Fraction(q - 1, q)
    ext_gain = cd_all * Fraction(acc, K_SC)
    return {
        "num_windows": len(ext_data["wins"]),
        "num_inact": len(ext_data["inactExt"]),
        "extMass": acc,
        "ext_gain": ext_gain,
    }


def verify_combined_bound(
    jumps_data,
    ext_data,
    bound_num: int = DEFAULT_BOUND_NUM,
    bound_den: int = DEFAULT_BOUND_DEN,
) -> dict:
    lvl_res = verify_all_levels(jumps_data)
    ext_res = verify_exterior_windows(lvl_res["ps_29"], jumps_data["Q_extra"], jumps_data["K_SC"], ext_data)

    interior_om = lvl_res["interior_omission"]
    ext_gain = ext_res["ext_gain"]
    total_om = interior_om + ext_gain
    upper_bound = Fraction(1, 1) - total_om
    target_bound = Fraction(bound_num, bound_den)

    if upper_bound > target_bound:
        raise VerificationViolation(
            f"Combined upper bound {float(upper_bound):.12f} exceeds target "
            f"{bound_num}/{bound_den} ({float(target_bound):.12f})"
        )

    margin = target_bound - upper_bound
    return {
        "K_SC": jumps_data["K_SC"],
        "num_levels": len(lvl_res["levels"]),
        "num_Q_extra": len(jumps_data["Q_extra"]),
        "num_ext_windows": ext_res["num_windows"],
        "num_inact_ext": ext_res["num_inact"],
        "extMass": ext_res["extMass"],
        "interior_omission": interior_om,
        "interior_upper": Fraction(1, 1) - interior_om,
        "exterior_gain": ext_gain,
        "total_omission": total_om,
        "combined_upper": upper_bound,
        "target_bound": target_bound,
        "margin": margin,
    }


def find_lean_root(explicit_root: str = "") -> str:
    if explicit_root:
        return explicit_root
    here = os.path.dirname(os.path.abspath(__file__))
    candidates = [
        os.path.join(here, "lean", "Erdos302"),
        os.path.join(here, "Erdos302"),
        os.path.join(here, "..", "Erdos302"),
    ]
    for c in candidates:
        if os.path.isfile(os.path.join(c, "Levels", "Jumps.lean")) and os.path.isfile(os.path.join(c, "ExtData.lean")):
            return os.path.abspath(c)
    raise VerificationViolation(f"Could not locate Erdos302 Lean directory near {here}")


def run_self_test(lean_dir: str) -> None:
    jumps_path = os.path.join(lean_dir, "Levels", "Jumps.lean")
    ext_path = os.path.join(lean_dir, "ExtData.lean")
    jumps_data = parse_jumps_lean(jumps_path)
    ext_data = parse_extdata_lean(ext_path)

    # Planted Fault 1 (direction-aware bound tightening): tighten upper bound downward below exact value
    caught_1 = False
    try:
        verify_combined_bound(jumps_data, ext_data, bound_num=8429741, bound_den=10000000)
    except VerificationViolation as exc:
        print(f"VIOLATION: planted_tightened_bound -> {exc}", file=sys.stderr)
        caught_1 = True
    if not caught_1:
        fail_violation("Self-test failed: tightened upper bound 0.8429741 was NOT rejected")

    # Planted Fault 2: corrupt exterior window triple arithmetic
    bad_ext = dict(ext_data)
    w0 = list(ext_data["wins"][0])
    w0[2] += 1  # breaks a*(b+c) == b*c
    bad_ext["wins"] = [tuple(w0)] + list(ext_data["wins"][1:])
    caught_2 = False
    try:
        verify_combined_bound(jumps_data, bad_ext)
    except VerificationViolation as exc:
        print(f"VIOLATION: planted_bad_ext_triple -> {exc}", file=sys.stderr)
        caught_2 = True
    if not caught_2:
        fail_violation("Self-test failed: corrupted exterior triple was NOT rejected")

    # Planted Fault 3: corrupt level-2 mass_2 by +1
    bad_jumps = json.loads(json.dumps(jumps_data))
    bad_jumps["levels"][1]["mass"] += 1
    caught_3 = False
    try:
        verify_combined_bound(bad_jumps, ext_data)
    except VerificationViolation as exc:
        print(f"VIOLATION: planted_bad_level_mass -> {exc}", file=sys.stderr)
        caught_3 = True
    if not caught_3:
        fail_violation("Self-test failed: corrupted level mass was NOT rejected")

    # Planted Fault 4: weaken exterior isolation cutoff L beyond rx * ft
    bad_ext2 = dict(ext_data)
    mutated = False
    wins2 = list(ext_data["wins"])
    for idx, w in enumerate(wins2):
        if w[4] != 1:  # sa != 1
            wl = list(w)
            wl[3] = 10**12  # huge L violating L <= rx * ft
            wins2[idx] = tuple(wl)
            mutated = True
            break
    if not mutated:
        fail_violation("Self-test internal error: no non-unit sa exterior window found")
    bad_ext2["wins"] = wins2
    caught_4 = False
    try:
        verify_combined_bound(jumps_data, bad_ext2)
    except VerificationViolation as exc:
        print(f"VIOLATION: planted_bad_ext_isolation -> {exc}", file=sys.stderr)
        caught_4 = True
    if not caught_4:
        fail_violation("Self-test failed: corrupted exterior isolation cutoff was NOT rejected")

    # Positive Control: restore unmodified reference data and run real verifier
    res = verify_combined_bound(jumps_data, ext_data)
    if res["combined_upper"] > res["target_bound"]:
        fail_violation("Self-test positive control unexpectedly failed")
    print(
        f"CONTROL_OK: 4/4 planted faults rejected; restored certificate passes "
        f"(combined_upper={float(res['combined_upper']):.12f} <= 0.8429742)"
    )


def build_constants_payload(res: dict, script_path: str) -> dict:
    with open(script_path, "rb") as f:
        script_sha = hashlib.sha256(f.read()).hexdigest()
    return {
        "script": os.path.basename(script_path),
        "script_sha256": script_sha,
        "constants": {
            "LEAN_UPPER_BOUND": "0.8429742",
            "LEAN_UPPER_BOUND_RAT": "8429742/10000000",
            "EXACT_COMBINED_UPPER_12DP": f"{float(res['combined_upper']):.12f}",
            "EXACT_INTERIOR_UPPER_12DP": f"{float(res['interior_upper']):.12f}",
            "EXACT_EXTERIOR_GAIN_12DP": f"{float(res['exterior_gain']):.12f}",
            "EXACT_TOTAL_OMISSION_12DP": f"{float(res['total_omission']):.12f}",
            "UPPER_BOUND_MARGIN_12DP": f"{float(res['margin']):.12f}",
            "NUM_SMOOTH_LEVELS": str(res["num_levels"]),
            "NUM_Q_EXTRA_PRIMES": str(res["num_Q_extra"]),
            "NUM_EXTERIOR_WINDOWS": str(res["num_ext_windows"]),
            "NUM_INACT_EXT_ENTRIES": str(res["num_inact_ext"]),
            "EXT_MASS_SCALED": str(res["extMass"]),
            "K_SC": str(res["K_SC"]),
            "KITAKEN1_LEAN_BOUND": "0.8461739827964010",
            "KOCH_LEAN_BOUND": "0.844641943930542",
            "KHANUKOV_NONLEAN_BOUND": "0.830783022367",
            "KOCH_NONLEAN_BOUND": "0.830311602828140",
            "ROSA_NONLEAN_BOUND": "0.830301662389078",
        },
    }


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Exact Gate-0 verifier for Erdős #302 Lean 4 certificates.")
    ap.add_argument("--lean-dir", default="", help="Path to Erdos302 Lean source directory")
    ap.add_argument("--constants-out", default="", help="Optional path to write constants.json")
    ap.add_argument("--bound-num", type=int, default=DEFAULT_BOUND_NUM)
    ap.add_argument("--bound-den", type=int, default=DEFAULT_BOUND_DEN)
    ap.add_argument("--self-test", action="store_true", help="Run direction-aware planted-fault self-test")
    args = ap.parse_args(argv)

    lean_dir = find_lean_root(args.lean_dir)
    if args.self_test:
        run_self_test(lean_dir)
        return 0

    jumps_path = os.path.join(lean_dir, "Levels", "Jumps.lean")
    ext_path = os.path.join(lean_dir, "ExtData.lean")
    try:
        jumps_data = parse_jumps_lean(jumps_path)
        ext_data = parse_extdata_lean(ext_path)
        res = verify_combined_bound(jumps_data, ext_data, args.bound_num, args.bound_den)
    except VerificationViolation as exc:
        fail_violation(str(exc))

    if args.constants_out:
        payload = build_constants_payload(res, os.path.abspath(__file__))
        with open(args.constants_out, "w", encoding="utf-8") as f:
            json.dump(payload, f, indent=2, sort_keys=True)
            f.write("\n")

    print("ERDOS_302_EXACT_CERT_VERIFY_PASS")
    print(f"  K_SC                  = {res['K_SC']}")
    print(f"  Smooth levels         = {res['num_levels']} (max prime {jumps_data['levels'][-1]['p']})")
    print(f"  Q_extra primes        = {res['num_Q_extra']} (max prime {max(jumps_data['Q_extra'])})")
    print(f"  Exterior windows      = {res['num_ext_windows']} (inactExt entries: {res['num_inact_ext']})")
    print(f"  extMass (scaled)      = {res['extMass']} (extMass / K_SC = {res['extMass'] / res['K_SC']:.12f})")
    print(f"  Interior omission     = {float(res['interior_omission']):.12f}")
    print(f"  Interior upper bound  = {float(res['interior_upper']):.12f}")
    print(f"  Exterior gain         = {float(res['exterior_gain']):.12f}")
    print(f"  Total omission        = {float(res['total_omission']):.12f}")
    print(f"  Combined upper bound  = {float(res['combined_upper']):.12f}")
    print(f"  Claimed upper bound   = {args.bound_num}/{args.bound_den} ({args.bound_num / args.bound_den:.12f})")
    print(f"  Safety margin         = {float(res['margin']):.12f}")
    print(f"  Exact rational num_bits={res['combined_upper'].numerator.bit_length()}, den_bits={res['combined_upper'].denominator.bit_length()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
