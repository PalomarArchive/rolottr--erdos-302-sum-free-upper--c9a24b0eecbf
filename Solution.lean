module

public import Erdos302

/-!
# Solution: Erdős Problem #302 (Unit-Fraction Triple-Free Subsets Upper Bound)

Proves all nine theorems stated in `Challenge.lean` by delegating to their `_thm` backing
theorems in `Erdos302/Main.lean` and `Erdos302/Witnesses.lean`, over `Erdos302.NoUnitFractionTriple`
and `Erdos302.IsMaxNoTripleCard` (`Erdos302/Defs.lean`).

There is no `sorry`, `admit`, or `native_decide` in this file or in any module it imports, and
every theorem depends at most on the three standard axioms `propext`, `Classical.choice`, and
`Quot.sound`. `Erdos302/Upstream.lean` proves by `rfl` that `Erdos302.NoUnitFractionTriple` and
`Erdos302.IsMaxNoTripleCard` coincide definitionally with the pinned upstream definitions from
`FormalConjectures/ErdosProblems/302.lean`. The exact limit (`erdos_302.parts.i`) remains open
and is not claimed here.
-/

@[expose] public section

namespace Erdos302

section
open Filter Finset
open scoped Topology

/-- Proved from `upper_0_8429742_thm` (`Erdos302/Main.lean`). -/
theorem upper_0_8429742 (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((8429742 : ℝ) / 10000000 + ε) * N :=
  upper_0_8429742_thm f hf ε hε

/-- Proved from `limsup_le_0_8429742_thm` (`Erdos302/Main.lean`). -/
theorem limsup_le_0_8429742 (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    Filter.limsup (fun N : ℕ => (f N : ℝ) / (N : ℝ)) atTop ≤ (8429742 : ℝ) / 10000000 :=
  limsup_le_0_8429742_thm f hf

/-- Proved from `upper_0_842975_thm` (`Erdos302/Main.lean`). -/
theorem upper_0_842975 (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((842975 : ℝ) / 1000000 + ε) * N :=
  upper_0_842975_thm f hf ε hε

/-- Proved from `erdos_302.variants.upper_0_8461739827964010_thm` (`Erdos302/Main.lean`). -/
theorem erdos_302.variants.upper_0_8461739827964010 (f : ℕ → ℕ)
    (hf : ∀ N, IsMaxNoTripleCard N (f N)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((8461739827964010 : ℝ) / 10000000000000000 + ε) * N :=
  erdos_302.variants.upper_0_8461739827964010_thm f hf ε hε

/-- Proved from `erdos_302.variants.upper_nine_tenths_thm` (`Erdos302/Main.lean`). -/
theorem erdos_302.variants.upper_nine_tenths (f : ℕ → ℕ)
    (hf : ∀ N, IsMaxNoTripleCard N (f N)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((9 : ℝ) / 10 + ε) * N :=
  erdos_302.variants.upper_nine_tenths_thm f hf ε hε

end

section
open Finset

/-- Proved from `witness_exists_f_thm` (`Erdos302/Witnesses.lean`). -/
theorem witness_exists_f : ∃ f : ℕ → ℕ, ∀ N, IsMaxNoTripleCard N (f N) :=
  witness_exists_f_thm

/-- Proved from `witness_noTriple_1_to_5_thm` (`Erdos302/Witnesses.lean`). -/
theorem witness_noTriple_1_to_5 : NoUnitFractionTriple (Finset.Icc 1 5) :=
  witness_noTriple_1_to_5_thm

/-- Proved from `witness_hasTriple_2_3_6_thm` (`Erdos302/Witnesses.lean`). -/
theorem witness_hasTriple_2_3_6 : ¬ NoUnitFractionTriple ({2, 3, 6} : Finset ℕ) :=
  witness_hasTriple_2_3_6_thm

/-- Proved from `witness_maxCard_6_thm` (`Erdos302/Witnesses.lean`). -/
theorem witness_maxCard_6 : IsMaxNoTripleCard 6 5 :=
  witness_maxCard_6_thm

end

end Erdos302

end
