# Erdős Problem #302: End-to-End Pure-Kernel Lean 4 Upper Bound `0.8429742`

> **Preliminary formalization release (`v0.1.0`, 2026-12-23).** Mechanically verified in Lean 4 / Mathlib `v4.37.0` (module system) by `lake build`, `leanchecker`, Comparator, `con-ron`, and `nanoda`, with zero `sorry` outside `Challenge.lean`, zero `admit`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The frozen `v4.34.1` proof snapshot passed an independent cross-family proof-blind statement check (`MATCH / NON-VACUOUS`) and an independent cross-family blind adversarial review (`NO OBJECTION FOUND`, independently replaying all 590,452 LP rows). No human mathematician has peer-reviewed the proofs.

**Evidence labels:**
- **Formalization:** Pure-kernel Lean 4 (`v4.37.0`, module system, zero `sorry` outside `Challenge.lean`, zero `native_decide`, standard axioms only, replayed by `leanchecker`, Comparator, `con-ron`, and `nanoda`).
- **Statement fidelity:** Kernel-checked (`rfl`) against verbatim copies of `NoUnitFractionTriple` and `IsMaxNoTripleCard` from pinned `FormalConjectures/ErdosProblems/302.lean` (`d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`, SHA-256 `e21d9ae799c5ff8b9d4e5bb7edf91e99b9ddd3f63c0c791e41e608a40ff14c27`, `6,065` bytes), plus proof-blind statement check (`MATCH / NON-VACUOUS`).
- **Proof review:** Independent cross-family blind adversarial review (`NO OBJECTION FOUND` on frozen `v4.34.1` v2 snapshot; mechanical verification on the `v4.37.0` port; not human peer-reviewed).

---

## Theorem (in Words and Lean)

Let $f(N)$ be the maximum cardinality of a subset $A \subseteq \{1, \dots, N\}$ containing no pairwise distinct $a, b, c \in A$ satisfying
$$\frac{1}{a} = \frac{1}{b} + \frac{1}{c}$$
([Erdős Problem #302](https://www.erdosproblems.com/302), OEIS [`A390395`](https://oeis.org/A390395), `FormalConjectures/ErdosProblems/302.lean` lines 43 and 51).

In `Solution.lean` (matching `Challenge.lean` via `comparator.json`), we prove nine theorems in pure-kernel Lean 4:

```lean
theorem upper_0_8429742 (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((8429742 : ℝ) / 10000000 + ε) * N

theorem limsup_le_0_8429742 (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    Filter.limsup (fun N : ℕ => (f N : ℝ) / (N : ℝ)) atTop ≤ (8429742 : ℝ) / 10000000

theorem upper_0_842975 (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((842975 : ℝ) / 1000000 + ε) * N

theorem erdos_302.variants.upper_0_8461739827964010 (f : ℕ → ℕ)
    (hf : ∀ N, IsMaxNoTripleCard N (f N)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((8461739827964010 : ℝ) / 10000000000000000 + ε) * N

theorem erdos_302.variants.upper_nine_tenths (f : ℕ → ℕ)
    (hf : ∀ N, IsMaxNoTripleCard N (f N)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((9 : ℝ) / 10 + ε) * N
```

Plus four non-vacuity and finite-set witnesses (`witness_exists_f`, `witness_noTriple_1_to_5`, `witness_hasTriple_2_3_6`, `witness_maxCard_6` establishing $f(6) = 5$) and kernel definitional-equality bridges (`Erdos302.Upstream.defeq_NoUnitFractionTriple`, `Erdos302.Upstream.defeq_IsMaxNoTripleCard`).

---

## Honest Positioning & What Is Not Claimed

- **What this result IS:** As of **2026-12-23**, `0.8429742` is the **strongest end-to-end pure-kernel Lean 4 upper bound** found in our prior-work search, strictly improving all previously public end-to-end Lean 4 upper bounds:
  - Wouter van Doorn (2025): `9/10 = 0.9` (`erdos_302.variants.upper_nine_tenths`, upstream line 137)
  - Kenta Kitamura (`KitaKen1`, 2026-09-25): `0.8461739827964010` (`KitaKen1/erdos-302-upper-bound`, upstream lines 151–153; docstring decimal on line 146)
  - Bennet Luis Koch Lean supplement (2026-11-23): `0.844641943930542` (`bennetkoch/erdos-302`, `upper/lean/`)
- **What is NOT claimed:**
  - **`0.8429742` is NOT the strongest numerical upper bound overall.** Strictly stronger **non-Lean computer-assisted** upper bounds exist in the literature and are credited below: Dmitry Khanukov `v0.3.0` (`< 0.830783022367`), Bennet Luis Koch `v1.0`/`v2.0` (`≤ 0.830311602828140`), and David Rosa (`≤ 0.830301662389078` / `≤ 0.830299531019600`).
  - **The exact value of $\lim_{N \to \infty} f(N)/N$ (`erdos_302.parts.i`) remains open** and is not proved or claimed here.
  - **Existence of the limit** and **lower bounds** (`erdos_302.parts.ii`, `lower_five_eighths`) are not proved here.

---

## Proof Architecture & Certificate Summary

All proofs and certificates are checked end-to-end inside the Lean 4 kernel (and replayed by `leanchecker`, Comparator, `con-ron`, and `nanoda`), using a zero-Mathlib `Init`-only computational core (`Erdos302/Core.lean`) with primitive `Nat.blt`/`Nat.ble`/`Nat.beq`, $O(1)$ GMP divisibility smoothness (`smoothProd XCur psCur % v == 0`), and depth-5 bit-packed `QuadTrie` accumulators (`packBase = 2^40`, 1,024 buckets):

- **Scaling denominator:** $K_{\text{SC}} = 10^{18}$.
- **Interior smooth-block chain (`Erdos302/Levels/Jumps.lean`, `L00..L28`):** 29 prime levels ($p \le 109$) with 6,889 total jump entries (6,032 covered directly by the priority recurrence $L_{\text{prev}}(n) + L_{\text{cur}}(\lfloor n/p \rfloor) \le L_{\text{cur}}(n)$ and 857 certified by **911 LP dual nodes totaling 590,452 LP rows** plus **27 separate 3-way branch nodes**). Interior upper bound: `0.843198372540...`.
- **Exterior disjoint windows (`Erdos302/Exterior.lean`, `ExtData.lean`, `ExtData/Base.lean`, `E00..E09.lean`):** 1,432 pairwise label-disjoint exterior unit-fraction triples over 68 extra primes ($113 \le q \le 509$) with 303 global first-touch isolation bounds (`inactExt`), scaled mass `2511645777034211`, contributing exterior omission gain `0.000224179168...`.
- **Combined exact rational bound:** Total omission density `0.157025806629...`, combined upper bound `0.842974193371... ≤ 8429742 / 10000000 = 0.8429742` (safety margin `6.628686 × 10^-9`).

Additionally, the stdlib-only exact-rational verifier `tools/verify_302.py` independently parses `Erdos302/Levels/Jumps.lean` and `Erdos302/ExtData/` to re-verify all prime prefixes, `Q_extra`, jump-list validity, all 29 exact 3-way `mergeCheck` masses, all 1,432 exterior windows and 303 `inactExt` entries, pairwise label disjointness, `extMass`, and the combined rational bound (it does not replay the 590,452 per-level LP rows inside `L00..L28`, which are verified directly by the Lean 4 kernel and second kernels).

---

## Prior Work (Checked 2026-12-23)

See [`docs/prior_work_2026-12-23.md`](docs/prior_work_2026-12-23.md) for the full dated search record (checked `2026-12-23T16:51Z`, zero failed sources).

- **Lower bounds (`erdos_302.parts.ii` disproved):** Stijn Cambie `f(N) ≥ (5/8 + o(1))N` ([erdosproblems.com/302](https://www.erdosproblems.com/302), Lean 4: [`laughingbear/erdos-302-lean`](https://github.com/laughingbear/erdos-302-lean)); Bennet Luis Koch `> 0.625481675466` ([Zenodo 25133152](https://zenodo.org/records/25133152)); Bitmatico `> 0.625595458015` ([EPAD ggaaqh](https://erdosproblemaday.com/submission/ggaaqh) / [ynat8e](https://erdosproblemaday.com/submission/ynat8e), [Zenodo 25508374](https://zenodo.org/records/25508374), conditional on Koch v2.0).
- **Existence of $\lim f(N)/N$:** Claimed by D. Khanukov (2026); formalized in Lean 4 by Eren Ciracioglu ([`erenciracioglu-dotcom/erdos-302-limit-exists`](https://github.com/erenciracioglu-dotcom/erdos-302-limit-exists), `PALOMAR-2026-11-29-000077`).
- **Public end-to-end Lean 4 upper bounds (comparison class):**
  - Wouter van Doorn (2025): `9/10 = 0.9` ([va25](https://github.com/Woett/Mathematical-shorts/blob/8d7d8ec67b32c15c12ca26b393aba18ae54d22f8/Two-colouring%20and%20density%20lead%20to%20solutions%20to%20an%20equation%20in%20unit%20fractions.pdf)).
  - Kenta Kitamura (`KitaKen1`, 2026-09-25): `0.8461739827964010` ([`KitaKen1/erdos-302-upper-bound`](https://github.com/KitaKen1/erdos-302-upper-bound), commit `9447ceb`).
  - Bennet Luis Koch Lean supplement (2026-11-23): `0.844641943930542` ([`bennetkoch/erdos-302`](https://github.com/bennetkoch/erdos-302), `upper/lean/`).
  - **This repository (2026-12-23):** **`0.8429742`** (strictly tighter than all public end-to-end Lean 4 bounds found on 2026-12-23).
- **Public non-Lean computer-assisted upper bounds (strictly stronger numerical frontier):**
  - Dmitry Khanukov `v0.3.0` (2026-11-23): `< 0.830783022367` ([`khanukov/erdos302`](https://github.com/khanukov/erdos302), [Zenodo 24457000](https://doi.org/10.5281/zenodo.24457000); C++17/Python checks 3,094,631 finite correction cells, Lean checks counting conditionally on finite-witness hypotheses).
  - Bennet Luis Koch `v1.0`/`v2.0` (2026-11-23 / 2026-12-12): `≤ 0.830311602828140` ([`bennetkoch/erdos-302`](https://github.com/bennetkoch/erdos-302), [Zenodo 24447987](https://doi.org/10.5281/zenodo.24447987), [Zenodo 25133152](https://zenodo.org/records/25133152)).
  - David Rosa (2026-12-22): `≤ 0.830301662389078` / `≤ 0.830299531019600` ([EPAD 3ka43d](https://erdosproblemaday.com/submission/3ka43d), [EPAD hkw8dj](https://erdosproblemaday.com/submission/hkw8dj), and related non-formal exterior-credit notes; conditional on Khanukov/Koch computations).

See [`CONTINUE_PROMPT.md`](CONTINUE_PROMPT.md) for concrete pathways to push the pure-kernel Lean 4 upper bound further toward `0.83030`.

---

## Port from the Reviewed `v4.34.1` Snapshot to `v4.37.0`

The shipped `v4.37.0` repository differs from the blind-reviewed `v4.34.1` v2 snapshot by exactly these six mechanical edits (zero mathematical changes, zero statement weakenings):

1. Lean `module` headers, `public import` lines, `@[expose] public section ... end` wrappers, and removal of `private` modifiers on helper `abbrev`/`def` declarations in `Erdos302/Levels/L00`, `L01`, and `L02..L28` chunk shards (scoping chunk-local `T`/`K`/`G`/`S`/`P` and `cert_*` inside per-chunk `namespace Cii` blocks so sibling chunks do not collide).
2. Three Mathlib `v4.37.0` `Nat.strong_induction_on` case-alternative renames (`| h` → `| ind`): one in `Erdos302/Density.lean` and two in `Erdos302/VerifyLP.lean`.
3. Backing `*_thm` renames for the 9 compared theorems in `Erdos302/Main.lean` and `Erdos302/Witnesses.lean` and section-scoping `open Erdos302.Levels` in `Erdos302/Main.lean` so top-level headline theorems match `Challenge.lean` context cleanly.
4. Replacing `StatementCheck.lean` and vendored `Upstream/Erdos302.lean` (which carried the two upstream `sorry` stubs) with sorry-free `Erdos302/Upstream.lean`, paired with `Erdos302.lean`, `Challenge.lean`, `Solution.lean`, and `comparator.json`.
5. Updating one memory-estimate comment in `Erdos302/Core.lean` from `< 2 GiB` to `< 4 GiB` to match observed peak build RSS.
6. Adding a default `../Erdos302` Lean-directory fallback in `tools/verify_302.py` so it runs cleanly from `tools/`.

---

## How to Verify

Run the single end-to-end verification script (checks statement and upstream SHA-256 identity with 6 planted negative controls, `Challenge.lean` elaboration with exactly 9 deliberate `sorry` holes, zero-warning `lake build Erdos302 Solution`, `scripts/lean_gate.py` source scan + `leanchecker` kernel replay + out-of-band `GateAudit.lean` axiom audit on all 20 declarations, `tools/verify_302.py` exact-rational verification + 4 planted negative controls, and `SHA256SUMS` completeness):

```sh
bash verify.sh
```

---

## AI Involvement

- **Proof design, sharded Lean 4 formalization, and exact-rational verification tooling:** AI agents (Gemini model family) under the supervision of Nicolas Fernando Martini, who selected the target, oversaw verification and prior-work auditing, and authorized publication.
- **Independent cross-family reviews (on the frozen `v4.34.1` snapshot):** Proof-blind statement check (`MATCH / NON-VACUOUS`, Grok family, 2026-12-23) and blind adversarial review (`NO OBJECTION FOUND` on v2 after fixing 4 packaging/wording items, independently replaying all 590,452 LP rows, GLM 5.4 family, 2026-12-23).
- **Trust base:** All mathematical claims rest on Lean 4's kernel, `leanchecker`, Comparator, and independent second-kernel replay (`con-ron`, `nanoda`), not on AI outputs.

---

## License

Apache License 2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).
