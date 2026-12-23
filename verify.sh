#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
export GIT_OPTIONAL_LOCKS=0
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

fail() {
  echo "FAIL: $*" >&2
  exit 1
}

diag() { grep -E '(^warning:|: warning:|^error:|: error:)' "$1" || true; }
nodiag() { grep -vE 'declaration uses .sorry.' || true; }

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

echo "== 1. statement and upstream definition identity (with planted negative controls)"
python3 -B scripts/check_statements.py
rc=0
python3 -B scripts/check_statements.py --self-test > "$tmp/cs_selftest.txt" 2>&1 || rc=$?
[ "$rc" -eq 10 ] || { cat "$tmp/cs_selftest.txt"; fail "check_statements.py --self-test exited $rc (expected 10)"; }
echo "PASS: scripts/check_statements.py and its 6 negative controls passed"

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching the Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== 2. Challenge.lean elaboration (must emit exactly the 9 expected sorry warnings and no others)"
rc=0
lake env lean Challenge.lean > "$tmp/challenge.log" 2>&1 || rc=$?
[ "$rc" -eq 0 ] || { cat "$tmp/challenge.log"; fail "Challenge.lean did not elaborate (exit $rc)"; }
sorry_warns="$(grep -cE 'declaration uses .sorry.' "$tmp/challenge.log" || true)"
[ "$sorry_warns" -eq 9 ] || { cat "$tmp/challenge.log"; fail "expected 9 sorry warnings in Challenge.lean, got $sorry_warns"; }
if diag "$tmp/challenge.log" | nodiag | grep -q .; then
  diag "$tmp/challenge.log" | nodiag
  fail "unexpected extra diagnostics in Challenge.lean"
fi
echo "PASS: Challenge.lean elaborated cleanly with exactly 9 deliberate sorry holes and 0 other warnings"

echo "== 3. lake build Erdos302 Solution (0 errors, 0 warnings)"
lake build Erdos302 Solution > "$tmp/build.log" 2>&1
cat "$tmp/build.log"
if diag "$tmp/build.log" | grep -q .; then
  fail "lake build produced warnings or errors"
fi
echo "PASS: lake build Erdos302 Solution succeeded with 0 errors and 0 warnings"

echo "== 4. Lean gate (source scan, leanchecker kernel replay, out-of-band axiom audit)"
python3 -B scripts/lean_gate.py --root . --timeout 3600 --module Erdos302 --module Solution \
  --theorem Erdos302.Upstream.defeq_NoUnitFractionTriple \
  --theorem Erdos302.Upstream.defeq_IsMaxNoTripleCard \
  --theorem Erdos302.upper_0_8429742 \
  --theorem Erdos302.limsup_le_0_8429742 \
  --theorem Erdos302.upper_0_842975 \
  --theorem Erdos302.erdos_302.variants.upper_0_8461739827964010 \
  --theorem Erdos302.erdos_302.variants.upper_nine_tenths \
  --theorem Erdos302.witness_exists_f \
  --theorem Erdos302.witness_noTriple_1_to_5 \
  --theorem Erdos302.witness_hasTriple_2_3_6 \
  --theorem Erdos302.witness_maxCard_6 \
  --theorem Erdos302.upper_0_8429742_thm \
  --theorem Erdos302.limsup_le_0_8429742_thm \
  --theorem Erdos302.upper_0_842975_thm \
  --theorem Erdos302.erdos_302.variants.upper_0_8461739827964010_thm \
  --theorem Erdos302.erdos_302.variants.upper_nine_tenths_thm \
  --theorem Erdos302.witness_exists_f_thm \
  --theorem Erdos302.witness_noTriple_1_to_5_thm \
  --theorem Erdos302.witness_hasTriple_2_3_6_thm \
  --theorem Erdos302.witness_maxCard_6_thm
echo "PASS: Lean gate accepted all 20 audited declarations (2 upstream rfl bridges, 9 compared public theorems, 9 backing _thm theorems)"

echo "== 5. Exact-rational certificate verifier (tools/verify_302.py) and planted self-tests"
python3 -B tools/verify_302.py --lean-dir Erdos302
python3 -B tools/verify_302.py --lean-dir Erdos302 --self-test > "$tmp/v302_selftest.txt" 2>&1
grep -q '^CONTROL_OK:' "$tmp/v302_selftest.txt" || { cat "$tmp/v302_selftest.txt"; fail "verify_302.py --self-test missing CONTROL_OK"; }
[ "$(grep -c '^VIOLATION:' "$tmp/v302_selftest.txt")" -eq 4 ] || { cat "$tmp/v302_selftest.txt"; fail "verify_302.py --self-test did not report 4 planted violations"; }
echo "PASS: verify_302.py passed baseline and caught 4/4 planted violations"

echo "== 6. SHA256SUMS completeness and digest verification"
python3 -I -B - <<'SHAPY'
import hashlib, os, sys
listed = {}
with open("SHA256SUMS", encoding="utf-8") as fh:
    for line in fh:
        line = line.strip()
        if not line:
            continue
        h, rel = line.split(None, 1)
        listed[rel.strip()] = h
on_disk = []
for dp, dns, fns in os.walk("."):
    dns[:] = [d for d in dns if d not in (".git", ".lake", "__pycache__")]
    for fn in fns:
        rel = os.path.relpath(os.path.join(dp, fn), ".")
        if rel != "SHA256SUMS" and fn != ".DS_Store":
            on_disk.append(rel)
missing = sorted(set(on_disk) - set(listed))
extra = sorted(set(listed) - set(on_disk))
bad = [rel for rel, h in listed.items() if os.path.isfile(rel) and hashlib.sha256(open(rel, "rb").read()).hexdigest() != h]
if missing or extra or bad:
    sys.exit("FAIL: SHA256SUMS: missing %s, extra %s, wrong digest %s" % (missing, extra, bad))
print("PASS: every digest in SHA256SUMS matches and it lists all %d files of the repository" % len(on_disk))
SHAPY

echo "RESULT: PASS"
