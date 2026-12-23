module

public import Mathlib

/-!
# Challenge: Erdős Problem #302 (Unit-Fraction Triple-Free Subsets Upper Bound)

[Erdős Problem #302](https://www.erdosproblems.com/302) asks to estimate `f(N)`, the maximum
cardinality of a subset `A ⊆ {1, …, N}` containing no distinct `a, b, c ∈ A` with
`1 / a = 1 / b + 1 / c` (`NoUnitFractionTriple`, `IsMaxNoTripleCard`). In
[`FormalConjectures/ErdosProblems/302.lean`](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/302.lean)
of `google-deepmind/formal-conjectures` (commit `d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`),
`erdos_302.parts.i` (determining the exact asymptotic value of `f(N) / N`) remains open and is
**not** claimed here.

This file imports `Mathlib` only, copies `NoUnitFractionTriple` and `IsMaxNoTripleCard` word for
word from the pinned upstream file, and states nine theorems proved in `Solution.lean` (each left
as a deliberate `sorry` hole here):

* Pure-kernel asymptotic upper bounds `0.8429742` (`upper_0_8429742`, `limsup_le_0_8429742`) and
  the 6-decimal corollary `0.842975` (`upper_0_842975`).
* Verbatim upstream upper-bound corollaries `erdos_302.variants.upper_0_8461739827964010`
  (Kitamura) and `erdos_302.variants.upper_nine_tenths` (van Doorn).
* Non-vacuity and small-case witnesses (`witness_exists_f`, `witness_noTriple_1_to_5`,
  `witness_hasTriple_2_3_6`, `witness_maxCard_6`).
-/

@[expose] public section

namespace Erdos302

section
open Filter Finset
open scoped Topology

/-- A finite set `A` of natural numbers contains no pairwise distinct `a, b, c ∈ A` with
`1 / a = 1 / b + 1 / c`. Verbatim match to upstream `Erdos302.NoUnitFractionTriple`. -/
def NoUnitFractionTriple (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
    (1 : ℚ) / a ≠ (1 : ℚ) / b + (1 : ℚ) / c

/-- `m` is the maximum cardinality of a triple-free subset `A ⊆ {1, …, N}`.
Verbatim match to upstream `Erdos302.IsMaxNoTripleCard`. -/
def IsMaxNoTripleCard (N m : ℕ) : Prop :=
  IsGreatest {k | ∃ A ⊆ Finset.Icc 1 N, NoUnitFractionTriple A ∧ A.card = k} m

/-- Main quantitative upper bound: `f(N) ≤ (8429742 / 10000000 + ε) * N` eventually. -/
theorem upper_0_8429742 (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((8429742 : ℝ) / 10000000 + ε) * N := by
  sorry

/-- Main quantitative upper bound in `Filter.limsup` form: `limsup f(N)/N ≤ 8429742 / 10000000`. -/
theorem limsup_le_0_8429742 (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    Filter.limsup (fun N : ℕ => (f N : ℝ) / (N : ℝ)) atTop ≤ (8429742 : ℝ) / 10000000 := by
  sorry

/-- Six-decimal corollary: `f(N) ≤ (842975 / 1000000 + ε) * N` eventually. -/
theorem upper_0_842975 (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((842975 : ℝ) / 1000000 + ε) * N := by
  sorry

/-- Verbatim upstream statement `erdos_302.variants.upper_0_8461739827964010` as a corollary. -/
theorem erdos_302.variants.upper_0_8461739827964010 (f : ℕ → ℕ)
    (hf : ∀ N, IsMaxNoTripleCard N (f N)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((8461739827964010 : ℝ) / 10000000000000000 + ε) * N := by
  sorry

/-- Verbatim upstream statement `erdos_302.variants.upper_nine_tenths` as a corollary. -/
theorem erdos_302.variants.upper_nine_tenths (f : ℕ → ℕ)
    (hf : ∀ N, IsMaxNoTripleCard N (f N)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((9 : ℝ) / 10 + ε) * N := by
  sorry

end

section
open Finset

/-- Non-vacuity witness: there exists `f : ℕ → ℕ` realizing `IsMaxNoTripleCard N (f N)` for all `N`. -/
theorem witness_exists_f : ∃ f : ℕ → ℕ, ∀ N, IsMaxNoTripleCard N (f N) := by
  sorry

/-- Positive small-case witness: `{1, 2, 3, 4, 5}` has no unit-fraction triple. -/
theorem witness_noTriple_1_to_5 : NoUnitFractionTriple (Finset.Icc 1 5) := by
  sorry

/-- Negative small-case witness: `{2, 3, 6}` contains a unit-fraction triple (`1/2 = 1/3 + 1/6`). -/
theorem witness_hasTriple_2_3_6 : ¬ NoUnitFractionTriple ({2, 3, 6} : Finset ℕ) := by
  sorry

/-- Exact small-case witness: `f(6) = 5` (`IsMaxNoTripleCard 6 5`). -/
theorem witness_maxCard_6 : IsMaxNoTripleCard 6 5 := by
  sorry

end

end Erdos302

end
