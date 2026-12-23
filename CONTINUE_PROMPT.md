# Continuation Prompt — Tightening Erdős #302 Pure-Kernel Lean 4 Upper Bound Beyond `0.8429742`

> **Copy-paste brief for a follow-up research / formalization seat.**
> Everything below is self-contained and grounded in the frozen pure-kernel Lean 4 formalization of `limsup f(N)/N ≤ 0.8429742` (`Erdos302/`, zero-Mathlib computational core + 29 sharded smooth-block levels + 10 exterior window shards, zero `sorry`, zero `native_decide`, standard axioms only).

---

## Context & Honest Positioning

Let $f(N)$ be the maximum cardinality of $A \subseteq \{1, \dots, N\}$ containing no distinct $a, b, c \in A$ with
$$\frac{1}{a} = \frac{1}{b} + \frac{1}{c}.$$
(Erdős Problem #302; `FormalConjectures/ErdosProblems/302.lean`, `Erdos302.IsMaxNoTripleCard`, OEIS `A390395`.)

Current landscape as of **2026-12-23**:
- **Lower bounds:** Stijn Cambie `≥ 5/8 = 0.625` (Lean 4: `laughingbear/erdos-302-lean`); Bennet Luis Koch `> 0.625481675466` (Zenodo `25133152`); Bitmatico `> 0.625595458015` (EPAD `ggaaqh`/`ynat8e`, Zenodo `25508374`, conditional on Koch v2.0).
- **Existence of the limit:** $\lim_{N\to\infty} f(N)/N$ exists (claimed by D. Khanukov; Lean 4 formalization `erenciracioglu-dotcom/erdos-302-limit-exists`, `PALOMAR-2026-11-29-000077`).
- **End-to-end pure-kernel Lean 4 upper bounds (no external unverified witness axioms, no `native_decide`):**
  1. Wouter van Doorn: `9/10 = 0.9` ([va25], `erdos_302.variants.upper_nine_tenths`).
  2. Kenta Kitamura (`KitaKen1`): `0.8461739827964010` (`KitaKen1/erdos-302-upper-bound`, commit `9447ceb`).
  3. Bennet Luis Koch Lean supplement: `0.844641943930542` (`bennetkoch/erdos-302`, `upper/lean/`).
  4. **Current baseline (this project):** **`0.8429742`** (exact rational certificate `0.842974193371...`, 29 smooth-block priority-recurrence levels `p ≤ 109` giving interior upper bound `0.843198372540...`, plus 1,432 disjoint exterior windows over 68 extra primes `113 ≤ q ≤ 509` contributing `0.000224179168...` omission gain).
- **Non-Lean computer-assisted upper bounds (strictly stronger numerical frontier; NOT end-to-end Lean):**
  - Dmitry Khanukov v0.3.0: `< 0.830783022367` (`khanukov/erdos302`, Zenodo `24457000`; C++17/Python checks 3,094,631 finite correction cells, Lean checks counting conditionally on finite-witness hypotheses).
  - Bennet Luis Koch v1.0/v2.0: `≤ 0.830311602828140` (`bennetkoch/erdos-302`, Zenodo `24447987`, `25133152`).
  - David Rosa: `≤ 0.830301662389078` / `≤ 0.830299531019600` (EPAD `3ka43d`, `hkw8dj`, conditional on Khanukov v0.3.0 + Koch computations).

**Goal of this continuation:** Push the **end-to-end pure-kernel Lean 4 upper bound** strictly below `0.8429742` toward the `0.83030` computational frontier while keeping **zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and clean `leanchecker` kernel replay**.

---

## Current Architecture (`Erdos302/`)

The existing pure-kernel architecture consists of:
1. **`Core.lean` (zero Mathlib, `Init`-only):** All hot-loop computational checkers using primitive `Nat.blt`/`Nat.ble`/`Nat.beq`, O(1) GMP divisibility smoothness (`smoothProd XCur psCur % v == 0`), depth-5 bit-packed GMP `QuadTrie` (`packBase = 2^40`, 1,024 buckets so `v / 1024 < 256` avoids `exponentiation.threshold` warnings up to `X = 262,143`), plus modular decomposition lemmas (`checkLevel_of_parts`, `checkExtWindows_of_chunks`) so every certificate chunk compiles in its own low-RAM (`< 4 GiB`, `< 35s`) zero-Mathlib process.
2. **`Defs.lean` & `Density.lean`:** Targeted-Mathlib imports, verbatim upstream definitions (`NoUnitFractionTriple`, `IsMaxNoTripleCard`), smooth/rough factorization (`SmoothSet`, `RoughSet`), smooth-block omission lower bound, and asymptotic rough-set density (`coprimeDensity`, telescoping `Δ`-sum limit).
3. **`Checker.lean`:** Exact 3-way merge checker `mergeCheck` certifying the priority-recurrence inequality $L_{\text{prev}}(n) + L_{\text{cur}}(\lfloor n/p \rfloor) \le L_{\text{cur}}(n)$ on $[1, X]$ and accumulating the integer-scaled omission lower bound $K_{\text{SC}} \sum_{n=1}^X \Delta(n)(\frac{1}{n} - \frac{1}{n+1})$, plus the active-vertex divisor test `isActiveBound`.
4. **`VerifyLP.lean`:** Soundness of the depth-5 bit-packed `QuadTrie` LP dual checker (`CertNode`: 5 row families `T`, `K`, `G`, `S`, `P` + 3-way `.branch`) and inductive `LevelState` transition (`levelState_step`). Each level `L00..L28` (with `L02..L28` sharded into `L{kk}/Base.lean` + `L{kk}/C{ii}.lean` sub-modules) proves `checkLevel ... = some mass_j`.
5. **`Exterior.lean` & `ExtData.lean` (`ExtData/Base.lean`, `ExtData/E00..E09.lean`):** Pure-kernel verifier `checkExtWindows` for 1,432 disjoint `Q_ext`-smooth exterior triples `(a, b, c)` with isolation cutoffs `L > c` satisfying `L ≤ rx * ftExt[sx]`, proving their scaled copies on `(N/L, N/c]` are pairwise disjoint and disjoint from every active vertex of every `P`-smooth block.
6. **`Main.lean`, `Witnesses.lean`, `Upstream.lean`, `Challenge.lean`, `Solution.lean`:** Chains all 29 levels + `ExtData` into `Erdos302.upper_0_8429742` and `Erdos302.limsup_le_0_8429742`, plus verbatim `rfl` bridge to `Erdos302.Upstream` (`FormalConjectures/ErdosProblems/302.lean`).

---

## Three Concrete Pathways to Push Below `0.8429742` Toward `0.83030`

### Pathway A — Scale the Existing Smooth-Block + Exterior Architecture (Target: `0.839 – 0.841`, low proof-engineering risk)
Zero changes to the mathematical theory in `Defs`/`Density`/`Checker`/`VerifyLP`/`Exterior`; only expand the certificate data generated by an offline LP solver and sharded Lean exporter:
1. **Raise smooth-block cutoffs `X_j` and prime count `|P|`:**
   - Currently `X_1..X_5 = 100,000`, `X_6..X_10 = 40,000`, `X_11..X_24 = 36,000`, `X_25..X_29 = 30,000` (`p ≤ 109`).
   - Raising `X_6..X_15` to `100,000`–`200,000` (needs trie depth `d = 9` since `4^9 = 262,144`) and extending `P` to `p ≤ 199` (46 levels) captures substantially more interior omission mass.
   - Keep each level file independently compilable (`L00..L45`) and sparsify LP solutions to basic simplex vertices (`highs-ds`) so each `rfl` proof stays fast in the Lean kernel.
2. **Richer LP gadget families in `RowSpec`:**
   - Add 7–10 vertex crowns / odd-hole / winged-kite gadgets of demand 3 or 4 (`RowSpec.gadget3`, `RowSpec.gadget4`), checked by a tiny finite-cover kernel oracle (just like `kite` and `g3`).
   - Tighten LP duals at small/medium `n` with depth-2/depth-3 `.branch` trees where the LP integrality gap is largest.
3. **Larger exterior window set (`ExtData.lean`):**
   - Currently `Q_extra` uses 68 primes (`113 ≤ q ≤ 509`) and 1,432 windows (`+0.000224` omission gain).
   - Expand `Q_extra` to `q ≤ 2,000` and split `ExtData` into multiple shard modules (`ExtData0..ExtDataK`) checked independently with `rfl` + disjointness merge, pushing exterior gain beyond `+0.001`.

### Pathway B — Cross-Block Coupling & Multi-Prime Charging (Target: `0.833 – 0.838`, medium proof-engineering effort)
The main reason pure `P`-smooth block bounds stall near `~0.838–0.840` is that triples straddling two different `P`-rough quotients (`q_1 ≠ q_2` with `q_1, q_2` sharing a large factor outside `P`) are discarded except via isolated 3-vertex exterior windows:
1. **Replace isolated single-triple exterior windows with small exterior clusters (kites, diamonds, 2-triple stars):**
   - Generalize `ExtWin` in `Exterior.lean` from a single triple `(a, b, c)` (demand 1) to a finite `Q_all`-smooth hypergraph `W` with certified cover number `τ(W) ≥ d` and isolation cutoff `L > max(W)`.
   - Every vertex `x ∈ W` obeys the exact same `checkExtLabel` isolation inequality `L ≤ rx * ftExt[sx]`, so the disjointness proof in `Exterior.lean` generalizes almost line-for-line while boosting each exterior window's yield per unit density!
2. **Non-uniform / weighted charging across `P`-rough quotients (coupled block LP):**
   - Instead of treating each `P`-smooth block `q * SmoothSet P (N/q)` in isolation, couple adjacent rough multipliers `{k, 2k, 3k, ...}` or prime-shifted pairs `(q, r·q)` via a local charging potential `φ` verified on a finite hypergraph template.

### Pathway C — Formalize the Khanukov / Koch LP-Dual & Cell-Correction Framework in Pure-Kernel Lean 4 (Target: `≤ 0.83078` → `≤ 0.83030`, high reward)
Khanukov (`v0.3.0`, `< 0.83078`) and Koch (`v1.0`/`v2.0`, `≤ 0.83031`) break `0.831` by combining:
1. A **global fractional packing / LP dual** on the unit-fraction hypergraph over dyadic/harmonic intervals `(α_i N, β_i N]` (continuous/piecewise-constant dual weights rather than only smooth-block integer covers), and
2. Millions of **finite cell corrections** (`3,094,631` positive cells in Khanukov v0.3.0) whose exact integer-scaled contributions sum to the claimed omission density.

**How to bring Pathway C into pure-kernel Lean 4 (zero `native_decide`, zero external witness axioms):**
- **Step 1 (Abstract dual-packing theorem in Lean 4):** Formalize the general interval/residue fractional-packing theorem (dual LP soundness + asymptotic density limit) cleanly in ~600 lines of Lean 4, parameterized by an abstract finite certificate stream.
- **Step 2 (Compact/hierarchical certificates instead of 3M raw cells):** Before exporting to Lean, apply **simplex sparsification + interval coalescing + symmetry quotienting** (matching the `QuadTrie` / shard pattern in `VerifyLP.lean` and `Levels/L00..L28.lean`). Most of Khanukov/Koch's 3M cells come from uniform grid refinement; a sparse adaptive grid + hierarchical LP duals can capture 95%+ of the gap (`0.843 → 0.831`) with `~10^4–10^5` rows that reduce cleanly inside the Lean kernel across 30–80 shard modules.
- **Step 3 (Shard-parallel kernel verification + `leanchecker`):** Partition cell verification into small shards (`CellShard00..CellShardNN.lean`), each proving `checkShard ... = some shardMass := rfl` in `< 20s` per module, and sum the exact integer masses in `Main.lean`.

---

## Verification Rails for Follow-Up Improvements

1. **Pure-kernel discipline:** Zero `sorry` outside `Challenge.lean`, zero `admit`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero compiler warnings.
2. **Verbatim upstream bridge & Comparator:** Keep `Erdos302/Upstream.lean` proving `rfl` definitional equality to verbatim `NoUnitFractionTriple` and `IsMaxNoTripleCard` from `FormalConjectures/ErdosProblems/302.lean`, and ensure `bash verify.sh`, `lake comparator --config comparator.json`, `con-ron`, and `nanoda` all pass.
3. **Second-kernel memory & speed:** Keep each certificate shard small and use bit-packed `QuadTrie` / GMP-friendly operations so independent kernels (`con-ron`, `nanoda`) replay within standard CI memory/time caps.
4. **Honest credit:** Always state clearly whether a new Lean 4 bound beats the non-Lean computational frontier (`0.83078` Khanukov / `0.83031` Koch / `0.83030` Rosa) or advances the end-to-end pure-kernel Lean 4 frontier (`0.8429742`).
