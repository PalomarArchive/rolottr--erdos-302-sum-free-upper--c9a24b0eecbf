module

public import Erdos302.Defs

/-!
# Verbatim Upstream Definitions and Definitional-Equality Bridge

Copies `NoUnitFractionTriple` and `IsMaxNoTripleCard` character-for-character from pinned
`FormalConjectures/ErdosProblems/302.lean` (`google-deepmind/formal-conjectures` commit
`d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`, stored in
`upstream/FormalConjectures-ErdosProblems-302.lean.txt`) into `Erdos302.Upstream` and
proves kernel definitional equality (`rfl`) with `Erdos302.NoUnitFractionTriple` and
`Erdos302.IsMaxNoTripleCard`. Zero `sorry`.
-/

@[expose] public section

namespace Erdos302.Upstream

def NoUnitFractionTriple (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
    (1 : ℚ) / a ≠ (1 : ℚ) / b + (1 : ℚ) / c

def IsMaxNoTripleCard (N m : ℕ) : Prop :=
  IsGreatest {k | ∃ A ⊆ Finset.Icc 1 N, NoUnitFractionTriple A ∧ A.card = k} m

theorem defeq_NoUnitFractionTriple :
    Erdos302.NoUnitFractionTriple = Erdos302.Upstream.NoUnitFractionTriple := rfl

theorem defeq_IsMaxNoTripleCard :
    Erdos302.IsMaxNoTripleCard = Erdos302.Upstream.IsMaxNoTripleCard := rfl

end Erdos302.Upstream

end
