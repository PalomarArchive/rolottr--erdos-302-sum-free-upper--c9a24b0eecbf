module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.Push

@[expose] public section

open Filter Finset
open scoped Topology

namespace Erdos302

/--
A finite set `A` of positive integers admits no solution to
`1 / a = 1 / b + 1 / c` with `a, b, c` distinct elements of `A`.
Verbatim match to `FormalConjectures.ErdosProblems.302.Erdos302.NoUnitFractionTriple`.
-/
def NoUnitFractionTriple (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
    (1 : ℚ) / a ≠ (1 : ℚ) / b + (1 : ℚ) / c

/--
`f N` is the size of the largest `A ⊆ {1, …, N}` containing no solution to
`1 / a = 1 / b + 1 / c` with distinct `a, b, c ∈ A`.
Verbatim match to `FormalConjectures.ErdosProblems.302.Erdos302.IsMaxNoTripleCard`.
-/
def IsMaxNoTripleCard (N m : ℕ) : Prop :=
  IsGreatest {k | ∃ A ⊆ Finset.Icc 1 N, NoUnitFractionTriple A ∧ A.card = k} m

/-- Ordered integer form of a unit-fraction triple `1 / a = 1 / b + 1 / c` with `0 < a < b < c`. -/
def IsTriple (a b c : ℕ) : Prop :=
  0 < a ∧ a < b ∧ b < c ∧ a * (b + c) = b * c

lemma isTriple_rat_eq {a b c : ℕ} (h : IsTriple a b c) :
    (1 : ℚ) / a = (1 : ℚ) / b + (1 : ℚ) / c := by
  rcases h with ⟨ha, hab, hbc, heq⟩
  have hb : 0 < b := lt_trans ha hab
  have hc : 0 < c := lt_trans hb hbc
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have heqQ : (a : ℚ) * ((b : ℚ) + (c : ℚ)) = (b : ℚ) * (c : ℚ) := by
    exact_mod_cast heq
  field_simp
  linarith

lemma isTriple_mul {g a b c : ℕ} (hg : 0 < g) (h : IsTriple a b c) :
    IsTriple (g * a) (g * b) (g * c) := by
  rcases h with ⟨ha, hab, hbc, heq⟩
  refine ⟨Nat.mul_pos hg ha, Nat.mul_lt_mul_of_pos_left hab hg,
    Nat.mul_lt_mul_of_pos_left hbc hg, ?_⟩
  have : g * a * (g * b + g * c) = g * g * (a * (b + c)) := by ring
  rw [this, heq]
  ring

/-- `n` is `P`-smooth: positive and all prime factors belong to `P`. -/
def IsSmooth (P : Finset ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ n.primeFactors, p ∈ P

instance (P : Finset ℕ) (n : ℕ) : Decidable (IsSmooth P n) := by
  unfold IsSmooth
  infer_instance

/-- The finite set of `P`-smooth positive integers at most `x`. -/
def SmoothSet (P : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ P)

lemma mem_smoothSet {P : Finset ℕ} {x n : ℕ} :
    n ∈ SmoothSet P x ↔ 1 ≤ n ∧ n ≤ x ∧ ∀ p ∈ n.primeFactors, p ∈ P := by
  simp [SmoothSet, Finset.mem_Icc, and_assoc]

/-- `n` is `P`-rough: positive and not divisible by any `p ∈ P`. -/
def IsRough (P : Finset ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ P, ¬ p ∣ n

instance (P : Finset ℕ) (n : ℕ) : Decidable (IsRough P n) := by
  unfold IsRough
  infer_instance

/-- The finite set of `P`-rough positive integers at most `x`. -/
def RoughSet (P : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)

lemma mem_roughSet {P : Finset ℕ} {x n : ℕ} :
    n ∈ RoughSet P x ↔ 1 ≤ n ∧ n ≤ x ∧ ∀ p ∈ P, ¬ p ∣ n := by
  simp [RoughSet, Finset.mem_Icc, and_assoc]

/-- A finset `C` is a hitting set (cover) of all unit-fraction triples inside `S`. -/
def IsCoverOn (S C : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, IsTriple a b c → a ∈ C ∨ b ∈ C ∨ c ∈ C

/-- Complement of a triple-free set `A ⊆ Icc 1 N` hits every triple in any scaled block `q * S ⊆ Icc 1 N`. -/
lemma cover_of_noTriple_scale {N q : ℕ} {A S : Finset ℕ}
    (hq : 0 < q) (hno : NoUnitFractionTriple A)
    (hS : ∀ s ∈ S, q * s ∈ Finset.Icc 1 N) :
    IsCoverOn S (S.filter (fun s => q * s ∈ Finset.Icc 1 N \ A)) := by
  intro a ha b hb c hc ht
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨ha', hb', hc'⟩
  have hqa : q * a ∈ A := by
    by_contra hnot
    exact ha' (Finset.mem_filter.2 ⟨ha, Finset.mem_sdiff.2 ⟨hS a ha, hnot⟩⟩)
  have hqb : q * b ∈ A := by
    by_contra hnot
    exact hb' (Finset.mem_filter.2 ⟨hb, Finset.mem_sdiff.2 ⟨hS b hb, hnot⟩⟩)
  have hqc : q * c ∈ A := by
    by_contra hnot
    exact hc' (Finset.mem_filter.2 ⟨hc, Finset.mem_sdiff.2 ⟨hS c hc, hnot⟩⟩)
  have hmt := isTriple_mul hq ht
  have hab : q * a ≠ q * b := Nat.ne_of_lt hmt.2.1
  have hac : q * a ≠ q * c := Nat.ne_of_lt (hmt.2.1.trans hmt.2.2.1)
  have hbc : q * b ≠ q * c := Nat.ne_of_lt hmt.2.2.1
  exact hno (q * a) hqa (q * b) hqb (q * c) hqc hab hac hbc (isTriple_rat_eq hmt)

/-- Unique `P`-rough / `P`-smooth factorization implies pairwise disjointness of smooth blocks. -/
lemma smooth_rough_unique {P : Finset ℕ} (_hP : ∀ p ∈ P, p.Prime)
    {q₁ q₂ s₁ s₂ : ℕ}
    (hq₁ : IsRough P q₁) (hq₂ : IsRough P q₂)
    (hs₁ : IsSmooth P s₁) (hs₂ : IsSmooth P s₂)
    (heq : q₁ * s₁ = q₂ * s₂) :
    q₁ = q₂ ∧ s₁ = s₂ := by
  have hcop : ∀ q s, IsRough P q → IsSmooth P s → Nat.Coprime q s := by
    intro q s hq hs
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpq : p ∣ q := hpdvd.trans (Nat.gcd_dvd_left q s)
    have hps : p ∣ s := hpdvd.trans (Nat.gcd_dvd_right q s)
    have hpP : p ∈ P := hs.2 p (Nat.mem_primeFactors.2 ⟨hp, hps, hs.1.ne'⟩)
    exact hq.2 p hpP hpq
  have h12 : q₁ ∣ q₂ := by
    have hd : q₁ ∣ q₂ * s₂ := ⟨s₁, heq.symm⟩
    exact (hcop q₁ s₂ hq₁ hs₂).dvd_of_dvd_mul_right hd
  have h21 : q₂ ∣ q₁ := by
    have hd : q₂ ∣ q₁ * s₁ := ⟨s₂, heq⟩
    exact (hcop q₂ s₁ hq₂ hs₁).dvd_of_dvd_mul_right hd
  have hqq : q₁ = q₂ := Nat.dvd_antisymm h12 h21
  subst hqq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hq₁.1 heq⟩

/-- Fundamental smooth-block omission lower bound: if every cover of `SmoothSet P x` has
    cardinality at least `L x`, then `|Icc 1 N \ A| ≥ ∑_{q ∈ RoughSet P N} L (N / q)`. -/
theorem smooth_block_omission_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (L : ℕ → ℕ)
    (hL : ∀ x C, IsCoverOn (SmoothSet P x) C → L x ≤ C.card)
    {N : ℕ} {A : Finset ℕ} (_hA : A ⊆ Finset.Icc 1 N) (hno : NoUnitFractionTriple A) :
    ∑ q ∈ RoughSet P N, L (N / q) ≤ (Finset.Icc 1 N \ A).card := by
  set C := Finset.Icc 1 N \ A
  let block : ℕ → Finset ℕ := fun q =>
    ((SmoothSet P (N / q)).filter (fun s => q * s ∈ C)).image (fun s => q * s)
  have hsub : (RoughSet P N).biUnion block ⊆ C := by
    intro n hn
    rcases Finset.mem_biUnion.1 hn with ⟨q, _, hnq⟩
    rcases Finset.mem_image.1 hnq with ⟨s, hs, rfl⟩
    exact (Finset.mem_filter.1 hs).2
  have hdisj : Set.PairwiseDisjoint (RoughSet P N : Set ℕ) block := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn₁ hn₂
    rcases Finset.mem_image.1 hn₁ with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.1 hn₂ with ⟨s₂, hs₂, heq⟩
    have hq₁' : IsRough P q₁ := by
      have := mem_roughSet.1 hq₁
      exact ⟨by omega, this.2.2⟩
    have hq₂' : IsRough P q₂ := by
      have := mem_roughSet.1 hq₂
      exact ⟨by omega, this.2.2⟩
    have hs₁' : IsSmooth P s₁ := by
      have := mem_smoothSet.1 (Finset.mem_filter.1 hs₁).1
      exact ⟨by omega, this.2.2⟩
    have hs₂' : IsSmooth P s₂ := by
      have := mem_smoothSet.1 (Finset.mem_filter.1 hs₂).1
      exact ⟨by omega, this.2.2⟩
    exact hne (smooth_rough_unique hP hq₁' hq₂' hs₁' hs₂' heq.symm).1
  calc
    ∑ q ∈ RoughSet P N, L (N / q)
      ≤ ∑ q ∈ RoughSet P N, (block q).card := by
          apply Finset.sum_le_sum
          intro q hq
          have hqpos : 0 < q := by have := (mem_roughSet.1 hq).1; omega
          have hscale : ∀ s ∈ SmoothSet P (N / q), q * s ∈ Finset.Icc 1 N := by
            intro s hs
            have hs' := mem_smoothSet.1 hs
            rw [Finset.mem_Icc]
            exact ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_pos hqpos (by omega)).ne',
              (Nat.mul_le_mul_left q hs'.2.1).trans (Nat.mul_div_le N q)⟩
          have hcov := cover_of_noTriple_scale hqpos hno hscale
          have hcard : (block q).card =
              ((SmoothSet P (N / q)).filter (fun s => q * s ∈ C)).card :=
            Finset.card_image_of_injective _ (fun x y hxy => Nat.eq_of_mul_eq_mul_left hqpos hxy)
          rw [hcard]
          exact hL (N / q) _ hcov
    _ = ((RoughSet P N).biUnion block).card := (Finset.card_biUnion hdisj).symm
    _ ≤ C.card := Finset.card_le_card hsub

/-- Existence of an extremal function `f` satisfying `∀ N, IsMaxNoTripleCard N (f N)` (non-vacuity). -/
lemma exists_maxNoTripleCard (N : ℕ) : ∃ m, IsMaxNoTripleCard N m := by
  let S : Set ℕ := {k | ∃ A ⊆ Finset.Icc 1 N, NoUnitFractionTriple A ∧ A.card = k}
  have hne : S.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro a ha; simp at ha
  have hbdd : BddAbove S := by
    refine ⟨N, ?_⟩
    rintro k ⟨A, hA, -, rfl⟩
    have := Finset.card_le_card hA
    simpa using this
  have hfin : S.Finite := Set.Finite.subset (Set.finite_Iic N) (fun k hk => by
    rcases hk with ⟨A, hA, -, rfl⟩
    have := Finset.card_le_card hA
    simpa using this)
  have hne_fin : hfin.toFinset.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨x, hfin.mem_toFinset.2 hx⟩
  obtain ⟨m, hm, hmax⟩ := hfin.toFinset.exists_max_image id hne_fin
  exact ⟨m, hfin.mem_toFinset.1 hm, fun k hk => hmax k (hfin.mem_toFinset.2 hk)⟩

end Erdos302

end
