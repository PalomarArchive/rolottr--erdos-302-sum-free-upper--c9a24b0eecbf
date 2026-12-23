module

public import Erdos302.Defs

@[expose] public section

open Finset

namespace Erdos302

/-- Non-vacuity witness: there exists a function `f : ℕ → ℕ` realizing `IsMaxNoTripleCard N (f N)` for all `N`. -/
theorem witness_exists_f_thm : ∃ f : ℕ → ℕ, ∀ N, IsMaxNoTripleCard N (f N) :=
  ⟨fun N => Classical.choose (exists_maxNoTripleCard N),
   fun N => Classical.choose_spec (exists_maxNoTripleCard N)⟩

/-- Small-case check: `{1, 2, 3, 4, 5}` has no unit-fraction triple. -/
theorem witness_noTriple_1_to_5_thm : NoUnitFractionTriple (Finset.Icc 1 5) := by
  intro a ha b hb c hc hab hac hbc
  fin_cases ha <;> fin_cases hb <;> fin_cases hc <;> simp_all <;> norm_num

/-- Small-case check: `{2, 3, 6}` does contain a unit-fraction triple (`1/2 = 1/3 + 1/6`). -/
theorem witness_hasTriple_2_3_6_thm : ¬ NoUnitFractionTriple ({2, 3, 6} : Finset ℕ) := by
  intro h
  have := h 2 (by decide) 3 (by decide) 6 (by decide) (by decide) (by decide) (by decide)
  norm_num at this

/-- Small-case check: `f(6) = 5` (`IsMaxNoTripleCard 6 5`). -/
theorem witness_maxCard_6_thm : IsMaxNoTripleCard 6 5 := by
  refine ⟨⟨Finset.Icc 1 5, ?_, witness_noTriple_1_to_5_thm, by decide⟩, ?_⟩
  · intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    omega
  · rintro k ⟨A, hA, hno, rfl⟩
    by_contra hgt
    push Not at hgt
    have hcard : (Finset.Icc 1 6).card = 6 := by decide
    have hle : A.card ≤ 6 := hcard ▸ Finset.card_le_card hA
    have heq : A.card = (Finset.Icc 1 6).card := by omega
    have hAeq : A = Finset.Icc 1 6 := Finset.eq_of_subset_of_card_le hA heq.ge
    subst hAeq
    have h2 : (2 : ℕ) ∈ Finset.Icc 1 6 := by decide
    have h3 : (3 : ℕ) ∈ Finset.Icc 1 6 := by decide
    have h6 : (6 : ℕ) ∈ Finset.Icc 1 6 := by decide
    have := hno 2 h2 3 h3 6 h6 (by decide) (by decide) (by decide)
    norm_num at this

end Erdos302

end
