module

public import Erdos302.VerifyLP
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open Filter Finset
open scoped Topology

namespace Erdos302

/-!
# Pure-Kernel Disjoint Exterior Window Verifier and Combined Omission Bound

Certifies a finite family of `Q_ext`-smooth unit-fraction triples `(a_i, b_i, c_i)` with
isolation cutoffs `L_i > c_i` whose scaled copies `k * {a_i, b_i, c_i}` for
`k ∈ RoughSet Q_ext (N / c_i) \ RoughSet Q_ext (N / L_i)` are:
1. Pairwise disjoint across all `(i, k)`, and
2. Completely disjoint from every active vertex of every `P`-smooth block `q * ActiveSmooth P (N / q)`.

Hence their omissions add directly on top of `∑_{q ∈ RoughSet P N} L (N / q)`.
-/

/-! ## Elementary Primality Checker Soundness -/
section PrimeAndSmoothCheck

lemma isPrimeAux_sound (n : ℕ) :
    ∀ (f d : ℕ), 2 ≤ d →
      (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) →
      isPrimeAux n f d = true →
      ∀ k, 2 ≤ k → k * k ≤ n → ¬ k ∣ n
  | 0, _, _, _, h => by simp [isPrimeAux] at h
  | f + 1, d, hd2, hprev, h => by
    unfold isPrimeAux at h
    split_ifs at h with hgt hmod
    · rw [Nat.blt_eq] at hgt
      intro k hk2 hksq
      have hkd : k < d := by nlinarith
      exact hprev k hk2 hkd
    · simp only [Nat.beq_eq] at hmod
      refine isPrimeAux_sound n f (d + 1) (by omega) ?_ h
      intro k hk2 hkd
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hkd) with hlt | rfl
      · exact hprev k hk2 hlt
      · intro hdvd; exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

theorem isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  split_ifs at h with hlt
  simp only [Nat.blt_eq] at hlt
  have hnodvd := isPrimeAux_sound n n 2 le_rfl (fun k hk1 hk2 => by omega) h
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun m hm2 hmn hdvd => ?_⟩
  rcases hdvd with ⟨q, hq⟩
  have hq2 : 2 ≤ q := by
    by_contra hqlt
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> omega
  by_cases hmq : m ≤ q
  · exact hnodvd m hm2 (by nlinarith) ⟨q, hq⟩
  · exact hnodvd q hq2 (by nlinarith) ⟨m, by linarith⟩

lemma all_prime_of_isPrimeBool {ps : List ℕ} (h : ps.all isPrimeBool = true) :
    ∀ p ∈ ps, p.Prime := fun p hp => isPrimeBool_sound (List.all_eq_true.1 h p hp)

end PrimeAndSmoothCheck

/-! ## Exterior Window Soundness -/
section ExteriorChecker

open scoped Classical

/-! ### Active Smooth Vertices -/

/-- Active vertices of `SmoothSet P m`: those appearing in at least one triple inside `SmoothSet P m`. -/
noncomputable def ActiveSmooth (P : Finset ℕ) (m : ℕ) : Finset ℕ :=
  (SmoothSet P m).filter fun s =>
    ∃ a b c, a ∈ SmoothSet P m ∧ b ∈ SmoothSet P m ∧ c ∈ SmoothSet P m ∧
      IsTriple a b c ∧ (s = a ∨ s = b ∨ s = c)

lemma activeSmooth_subset (P : Finset ℕ) (m : ℕ) : ActiveSmooth P m ⊆ SmoothSet P m :=
  Finset.filter_subset _ _

lemma activeSmooth_cover_restrict {P : Finset ℕ} {m : ℕ} {C : Finset ℕ}
    (hcov : IsCoverOn (SmoothSet P m) C) :
    IsCoverOn (SmoothSet P m) (C ∩ ActiveSmooth P m) := by
  intro a ha b hb c hc ht
  have haA : a ∈ ActiveSmooth P m :=
    Finset.mem_filter.2 ⟨ha, a, b, c, ha, hb, hc, ht, Or.inl rfl⟩
  have hbA : b ∈ ActiveSmooth P m :=
    Finset.mem_filter.2 ⟨hb, a, b, c, ha, hb, hc, ht, Or.inr (Or.inl rfl)⟩
  have hcA : c ∈ ActiveSmooth P m :=
    Finset.mem_filter.2 ⟨hc, a, b, c, ha, hb, hc, ht, Or.inr (Or.inr rfl)⟩
  rcases hcov a ha b hb c hc ht with h | h | h
  · exact Or.inl (Finset.mem_inter.2 ⟨h, haA⟩)
  · exact Or.inr (Or.inl (Finset.mem_inter.2 ⟨h, hbA⟩))
  · exact Or.inr (Or.inr (Finset.mem_inter.2 ⟨h, hcA⟩))

lemma isRough_of_smooth_disjoint {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hDisj : Disjoint P Q) {r : ℕ} (hr : IsSmooth Q r) : IsRough P r := by
  refine ⟨hr.1, fun p hp hdvd => ?_⟩
  have hpQ : p ∈ Q := hr.2 p (Nat.mem_primeFactors.2 ⟨hP p hp, hdvd, hr.1.ne'⟩)
  exact Finset.disjoint_left.1 hDisj hp hpQ

lemma isRough_mul {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {a b : ℕ}
    (ha : IsRough P a) (hb : IsRough P b) : IsRough P (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp hdvd => ?_⟩
  rcases (hP p hp).dvd_mul.1 hdvd with hpa | hpb
  · exact ha.2 p hp hpa
  · exact hb.2 p hp hpb

lemma isRough_mono {P Q : Finset ℕ} (hPQ : P ⊆ Q) {n : ℕ} (hn : IsRough Q n) :
    IsRough P n :=
  ⟨hn.1, fun p hp => hn.2 p (hPQ hp)⟩

/-- Semantic validity of an exterior window: valid triple, `c < L`, `Q`-smooth labels,
    and every scaled copy in the active window `(N/L, N/c]` avoids all active `P`-smooth blocks. -/
def ExtWinValid (P_ps Q_extra : List ℕ) (w : ExtWin) : Prop :=
  IsTriple w.a w.b w.c ∧ w.c < w.L ∧
  (∀ x ∈ ({w.a, w.b, w.c} : Finset ℕ),
    IsSmooth (P_ps.toFinset ∪ Q_extra.toFinset) x ∧
    ∀ (N k q s : ℕ),
      IsRough (P_ps.toFinset ∪ Q_extra.toFinset) k →
      N / w.L < k →
      IsRough P_ps.toFinset q →
      s ∈ ActiveSmooth P_ps.toFinset (N / q) →
      k * x ≠ q * s)

lemma checkExtLabel_sound {P_ps Q_extra : List ℕ}
    (hP_prime : ∀ p ∈ P_ps, p.Prime) (hQ_prime : ∀ q ∈ Q_extra, q.Prime)
    (hDisj : Disjoint P_ps.toFinset Q_extra.toFinset)
    {dFt : ℕ} {ftExt : QuadTrie}
    (hft : ∀ s < 4 ^ dFt, ftExt.get dFt s = 0 ∨
      (0 < ftExt.get dFt s ∧ isActiveBound P_ps (ftExt.get dFt s - 1) s = false))
    {L x sx rx : ℕ} (hLpos : 0 < L)
    (hchk : checkExtLabel P_ps Q_extra dFt ftExt L x sx rx = true) :
    IsSmooth (P_ps.toFinset ∪ Q_extra.toFinset) x ∧
    ∀ (N k q s : ℕ),
      IsRough (P_ps.toFinset ∪ Q_extra.toFinset) k →
      N / L < k →
      IsRough P_ps.toFinset q →
      s ∈ ActiveSmooth P_ps.toFinset (N / q) →
      k * x ≠ q * s := by
  unfold checkExtLabel at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hsx_pos, hrx_pos⟩, hmul⟩, hsx_smB⟩, hrx_smB⟩, hiso⟩
  have hP_f : ∀ p ∈ P_ps.toFinset, p.Prime := fun p hp => hP_prime p (List.mem_toFinset.1 hp)
  have hQ_f : ∀ q ∈ Q_extra.toFinset, q.Prime := fun q hq => hQ_prime q (List.mem_toFinset.1 hq)
  have hsx_sm : IsSmooth P_ps.toFinset sx :=
    isSmoothBool_sound P_ps P_ps.toFinset (fun p hp => List.mem_toFinset.2 hp) hP_f sx hsx_smB
  have hrx_sm : IsSmooth Q_extra.toFinset rx :=
    isSmoothBool_sound Q_extra Q_extra.toFinset (fun q hq => List.mem_toFinset.2 hq) hQ_f rx hrx_smB
  have hx_sm : IsSmooth (P_ps.toFinset ∪ Q_extra.toFinset) x := by
    rw [← hmul]
    exact isSmooth_mul (isSmooth_mono Finset.subset_union_left hsx_sm)
      (isSmooth_mono Finset.subset_union_right hrx_sm)
  refine ⟨hx_sm, fun N k q s hk hNk hq hsAct heq => ?_⟩
  have hrx_rough : IsRough P_ps.toFinset rx := isRough_of_smooth_disjoint hP_f hDisj hrx_sm
  have hk_roughP : IsRough P_ps.toFinset k := isRough_mono Finset.subset_union_left hk
  have hkr_rough : IsRough P_ps.toFinset (k * rx) := isRough_mul hP_f hk_roughP hrx_rough
  rcases Finset.mem_filter.1 hsAct with ⟨hsSm, a', b', c', ha', hb', hc', ht', hpart⟩
  have hs_sm : IsSmooth P_ps.toFinset s := by
    have := mem_smoothSet.1 hsSm
    exact ⟨by omega, this.2.2⟩
  have heq' : (k * rx) * sx = q * s := by
    calc
      (k * rx) * sx = k * (sx * rx) := by ring
      _ = k * x := by rw [hmul]
      _ = q * s := heq
  rcases smooth_rough_unique hP_f hkr_rough hq hsx_sm hs_sm heq' with ⟨hq_eq, hs_eq⟩
  have h1s : 1 < s := (triple_witness_div ht' (mem_smoothSet.1 hc').2.1 hpart).1
  rcases hiso with hsx1 | ⟨⟨hsx4, hsx20⟩, hft_pos, hL_le⟩
  · omega
  · set ft := ftExt.get dFt sx
    rcases hft sx hsx4 with hft0 | ⟨_, hinact⟩
    · omega
    · have hN_lt_kL : N < k * L := by
        have h1 : N < (N / L + 1) * L := by
          have := Nat.div_add_mod N L
          have := Nat.mod_lt N hLpos
          nlinarith
        have h2 : (N / L + 1) * L ≤ k * L := Nat.mul_le_mul_right L hNk
        omega
      have hN_lt_qft : N < q * ft := by
        have h1 : k * L ≤ k * (rx * ft) := Nat.mul_le_mul_left k hL_le
        have h2 : k * (rx * ft) = q * ft := by rw [← mul_assoc, hq_eq]
        omega
      have hNq_lt : N / q < ft := by
        rw [Nat.div_lt_iff_lt_mul hq.1]
        simpa [mul_comm] using hN_lt_qft
      have hc'_le : c' ≤ ft - 1 := by
        have := (mem_smoothSet.1 hc').2.1
        omega
      have hact := isActiveBound_complete hP_prime hsx_sm hsx20 ht' hc'_le (hs_eq.symm ▸ hpart)
      rw [hinact] at hact
      simp at hact

lemma checkExtWinsAux_mono (P_ps Q_extra : List ℕ) (dFt dLbl K : ℕ) (ftExt : QuadTrie) :
    ∀ (wins : List ExtWin) (seen : BoolTrie) (acc out : ℕ),
      checkExtWinsAux P_ps Q_extra dFt dLbl K ftExt wins seen acc = some out → acc ≤ out
  | [], _, acc, out, h => by simp only [checkExtWinsAux, Option.some.injEq] at h; omega
  | w :: rest, seen, acc, out, h => by
    unfold checkExtWinsAux at h
    dsimp only at h
    split_ifs at h
    exact (Nat.le_add_right acc _).trans (checkExtWinsAux_mono _ _ _ _ _ _ rest _ _ out h)

lemma checkExtWinsAux_sound {P_ps Q_extra : List ℕ}
    (hP_prime : ∀ p ∈ P_ps, p.Prime) (hQ_prime : ∀ q ∈ Q_extra, q.Prime)
    (hDisj : Disjoint P_ps.toFinset Q_extra.toFinset)
    {dFt dLbl K : ℕ} (hK : 0 < K) {ftExt : QuadTrie}
    (hft : ∀ s < 4 ^ dFt, ftExt.get dFt s = 0 ∨
      (0 < ftExt.get dFt s ∧ isActiveBound P_ps (ftExt.get dFt s - 1) s = false)) :
    ∀ (wins : List ExtWin) (seen : BoolTrie) (acc out : ℕ),
      seen.WF dLbl →
      checkExtWinsAux P_ps Q_extra dFt dLbl K ftExt wins seen acc = some out →
      (∀ w ∈ wins, ExtWinValid P_ps Q_extra w ∧
        w.a < 4 ^ dLbl ∧ w.b < 4 ^ dLbl ∧ w.c < 4 ^ dLbl ∧
        seen.mem dLbl w.a = false ∧ seen.mem dLbl w.b = false ∧ seen.mem dLbl w.c = false) ∧
      (∀ i j : Fin wins.length, i ≠ j →
        Disjoint ({(wins[i]).a, (wins[i]).b, (wins[i]).c} : Finset ℕ)
                 ({(wins[j]).a, (wins[j]).b, (wins[j]).c} : Finset ℕ)) ∧
      ((out - acc : ℕ) : ℝ) / (K : ℝ) ≤
        ∑ i : Fin wins.length, ((1 : ℝ) / ((wins[i]).c : ℝ) - (1 : ℝ) / ((wins[i]).L : ℝ))
  | [], seen, acc, out, _, h => by
    simp only [checkExtWinsAux, Option.some.injEq] at h
    subst h
    refine ⟨fun _ hw => by simp at hw, fun i _ => Fin.elim0 i, by simp⟩
  | w :: rest, seen, acc, out, hwf, h => by
    unfold checkExtWinsAux at h
    dsimp only at h
    cases hcond :
        ((Nat.blt 0 w.a && Nat.blt w.a w.b && Nat.blt w.b w.c &&
          Nat.beq (w.a * (w.b + w.c)) (w.b * w.c) && Nat.blt w.c w.L && Nat.blt w.c (4 ^ dLbl)) &&
        (checkExtLabel P_ps Q_extra dFt ftExt w.L w.a w.sa w.ra &&
         checkExtLabel P_ps Q_extra dFt ftExt w.L w.b w.sb w.rb &&
         checkExtLabel P_ps Q_extra dFt ftExt w.L w.c w.sc w.rc) &&
        (!(seen.mem dLbl w.a) && !(seen.mem dLbl w.b) && !(seen.mem dLbl w.c))) with
    | false => rw [hcond] at h; simp at h
    | true =>
      simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨ha, hab⟩, hbc⟩, heq⟩, hcL⟩, hc4⟩, ⟨⟨hLa, hLb⟩, hLc⟩⟩, ⟨⟨hfa, hfb⟩, hfc⟩⟩
      have hLpos : 0 < w.L := by omega
      have ha4 : w.a < 4 ^ dLbl := by omega
      have hb4 : w.b < 4 ^ dLbl := by omega
      set seen1 := seen.insert dLbl w.a
      set seen2 := seen1.insert dLbl w.b
      set seen3 := seen2.insert dLbl w.c
      have hwf1 : seen1.WF dLbl := BoolTrie.insert_wf hwf w.a
      have hwf2 : seen2.WF dLbl := BoolTrie.insert_wf hwf1 w.b
      have hwf3 : seen3.WF dLbl := BoolTrie.insert_wf hwf2 w.c
      set seg := (K * (w.L - w.c)) / (w.c * w.L)
      have hih := checkExtWinsAux_sound hP_prime hQ_prime hDisj hK hft rest seen3 (acc + seg) out hwf3 h
      have hw_valid : ExtWinValid P_ps Q_extra w := by
        have hA := checkExtLabel_sound hP_prime hQ_prime hDisj hft hLpos hLa
        have hB := checkExtLabel_sound hP_prime hQ_prime hDisj hft hLpos hLb
        have hC := checkExtLabel_sound hP_prime hQ_prime hDisj hft hLpos hLc
        refine ⟨⟨ha, hab, hbc, heq⟩, hcL, fun x hx => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hA
        · exact hB
        · exact hC
      have hseen3_false : ∀ x < 4 ^ dLbl, seen3.mem dLbl x = false →
          seen.mem dLbl x = false ∧ x ≠ w.a ∧ x ≠ w.b ∧ x ≠ w.c := by
        intro x hx4 hfalse
        rw [BoolTrie.mem_insert hwf2 hc4 hx4, BoolTrie.mem_insert hwf1 hb4 hx4,
            BoolTrie.mem_insert hwf ha4 hx4] at hfalse
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hfalse
        rcases hfalse with ⟨hxc, hxb, hxa, hsx⟩
        exact ⟨hsx, hxa, hxb, hxc⟩
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hrest
        · exact ⟨hw_valid, ha4, hb4, hc4, hfa, hfb, hfc⟩
        · rcases hih.1 u hrest with ⟨huv, hua, hub, huc, h3a, h3b, h3c⟩
          exact ⟨huv, hua, hub, huc,
            (hseen3_false u.a hua h3a).1,
            (hseen3_false u.b hub h3b).1,
            (hseen3_false u.c huc h3c).1⟩
      · intro i j hij
        refine Fin.cases ?_ (fun i' => ?_) i hij
        · intro hij0
          refine Fin.cases ?_ (fun j' _ => ?_) j hij0
          · intro h; exact absurd rfl h
          · simp only [Fin.getElem_fin]
            set u := rest[j']
            have hu_mem : u ∈ rest := List.getElem_mem j'.isLt
            rcases hih.1 u hu_mem with ⟨_, hua, hub, huc, h3a, h3b, h3c⟩
            have ha_disj := hseen3_false u.a hua h3a
            have hb_disj := hseen3_false u.b hub h3b
            have hc_disj := hseen3_false u.c huc h3c
            rw [Finset.disjoint_left]
            intro x hxw hxu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxw hxu
            rcases hxu with rfl | rfl | rfl <;> rcases hxw with h1 | h1 | h1
            · exact ha_disj.2.1 h1
            · exact ha_disj.2.2.1 h1
            · exact ha_disj.2.2.2 h1
            · exact hb_disj.2.1 h1
            · exact hb_disj.2.2.1 h1
            · exact hb_disj.2.2.2 h1
            · exact hc_disj.2.1 h1
            · exact hc_disj.2.2.1 h1
            · exact hc_disj.2.2.2 h1
        · intro hij1
          refine Fin.cases ?_ (fun j' hij' => ?_) j hij1
          · intro _
            simp only [Fin.getElem_fin]
            set u := rest[i']
            have hu_mem : u ∈ rest := List.getElem_mem i'.isLt
            rcases hih.1 u hu_mem with ⟨_, hua, hub, huc, h3a, h3b, h3c⟩
            have ha_disj := hseen3_false u.a hua h3a
            have hb_disj := hseen3_false u.b hub h3b
            have hc_disj := hseen3_false u.c huc h3c
            rw [Finset.disjoint_left]
            intro x hxu hxw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxw hxu
            rcases hxu with rfl | rfl | rfl <;> rcases hxw with h1 | h1 | h1
            · exact ha_disj.2.1 h1
            · exact ha_disj.2.2.1 h1
            · exact ha_disj.2.2.2 h1
            · exact hb_disj.2.1 h1
            · exact hb_disj.2.2.1 h1
            · exact hb_disj.2.2.2 h1
            · exact hc_disj.2.1 h1
            · exact hc_disj.2.2.1 h1
            · exact hc_disj.2.2.2 h1
          · have hne' : i' ≠ j' := fun heq' => hij' (congrArg Fin.succ heq')
            simpa using hih.2.1 i' j' hne'
      · have hout_ge : acc + seg ≤ out := checkExtWinsAux_mono _ _ _ _ _ _ rest seen3 (acc + seg) out h
        have hsub_eq : ((out - acc : ℕ) : ℝ) / (K : ℝ) =
            (seg : ℝ) / (K : ℝ) + ((out - (acc + seg) : ℕ) : ℝ) / (K : ℝ) := by
          have hsum : acc + (seg + (out - (acc + seg))) = out := by
            rw [← add_assoc, Nat.add_sub_of_le hout_ge]
          have hnat : out - acc = seg + (out - (acc + seg)) := by
            conv_lhs => rw [← hsum]
            exact Nat.add_sub_cancel_left acc _
          rw [hnat, Nat.cast_add, add_div]
        have hseg_le : (seg : ℝ) / (K : ℝ) ≤ (1 : ℝ) / (w.c : ℝ) - (1 : ℝ) / (w.L : ℝ) := by
          have hKR : (0 : ℝ) < K := by exact_mod_cast hK
          have hcR : (0 : ℝ) < w.c := by exact_mod_cast (by omega : 0 < w.c)
          have hLR : (0 : ℝ) < w.L := by exact_mod_cast hLpos
          have hden : (0 : ℝ) < (w.c : ℝ) * (w.L : ℝ) := by positivity
          have hnat : seg * (w.c * w.L) ≤ K * (w.L - w.c) := Nat.div_mul_le_self _ _
          have hcast : (seg : ℝ) * ((w.c : ℝ) * (w.L : ℝ)) ≤ (K : ℝ) * ((w.L - w.c : ℕ) : ℝ) := by
            exact_mod_cast hnat
          rw [Nat.cast_sub (le_of_lt hcL)] at hcast
          rw [div_le_iff₀ hKR]
          have h1 := (le_div_iff₀ hden).2 hcast
          calc
            (seg : ℝ) ≤ (K : ℝ) * ((w.L : ℝ) - (w.c : ℝ)) / ((w.c : ℝ) * (w.L : ℝ)) := h1
            _ = ((1 : ℝ) / (w.c : ℝ) - (1 : ℝ) / (w.L : ℝ)) * (K : ℝ) := by field_simp
        rw [hsub_eq]
        change (seg : ℝ) / (K : ℝ) + ((out - (acc + seg) : ℕ) : ℝ) / (K : ℝ) ≤
          ∑ i : Fin (rest.length + 1), ((1 : ℝ) / (((w :: rest)[i]).c : ℝ) - (1 : ℝ) / (((w :: rest)[i]).L : ℝ))
        rw [Fin.sum_univ_succ]
        exact add_le_add hseg_le hih.2.2

/-- Master Combined Interior + Exterior Omission Bound Theorem!
    Adds the verified exterior window omissions directly on top of the smooth-block bound. -/
theorem combined_interior_exterior_bound
    {P_ps Q_extra : List ℕ}
    (hP_prime : ∀ p ∈ P_ps, p.Prime)
    (hQ_prime : ∀ q ∈ Q_extra, q.Prime)
    (hDisjPQ : Disjoint P_ps.toFinset Q_extra.toFinset)
    (L : ℕ → ℕ)
    (hL : ∀ x C, IsCoverOn (SmoothSet P_ps.toFinset x) C → L x ≤ C.card)
    {dFt dLbl K extMass : ℕ} (hK : 0 < K)
    {inactExt : List (ℕ × ℕ)} {wins : List ExtWin}
    (hchk : checkExtWindows P_ps Q_extra dFt dLbl K inactExt wins = some extMass) :
    ∃ (extF : ℕ → ℕ) (extLim : ℝ),
      (∀ N, ∀ A ⊆ Finset.Icc 1 N, NoUnitFractionTriple A →
        (∑ q ∈ RoughSet P_ps.toFinset N, L (N / q)) + extF N ≤ (Finset.Icc 1 N \ A).card) ∧
      Tendsto (fun N : ℕ => (extF N : ℝ) / (N : ℝ)) atTop (𝓝 extLim) ∧
      coprimeDensity (P_ps.toFinset ∪ Q_extra.toFinset) * ((extMass : ℝ) / (K : ℝ)) ≤ extLim := by
  unfold checkExtWindows at hchk
  cases hFT : buildFtTrie P_ps dFt inactExt with
  | none => simp [hFT] at hchk
  | some ftExt =>
    simp only [hFT] at hchk
    have hft_s := (buildFtTrie_sound hFT).2
    have hW := checkExtWinsAux_sound hP_prime hQ_prime hDisjPQ hK hft_s wins .empty 0 extMass (.empty dLbl) hchk
    set P := P_ps.toFinset
    set Q := P_ps.toFinset ∪ Q_extra.toFinset
    have hP_f : ∀ p ∈ P, p.Prime := fun p hp => hP_prime p (List.mem_toFinset.1 hp)
    have hQ_f : ∀ q ∈ Q, q.Prime := by
      intro q hq
      rcases Finset.mem_union.1 hq with h1 | h2
      · exact hP_f q h1
      · exact hQ_prime q (List.mem_toFinset.1 h2)
    let extF : ℕ → ℕ := fun N =>
      ∑ i : Fin wins.length, (RoughSet Q (N / (wins[i]).c) \ RoughSet Q (N / (wins[i]).L)).card
    set extLim : ℝ :=
      coprimeDensity Q * ∑ i : Fin wins.length, ((1 : ℝ) / ((wins[i]).c : ℝ) - (1 : ℝ) / ((wins[i]).L : ℝ))
    refine ⟨extF, extLim, ?_, ?_, ?_⟩
    · intro N A _ hno
      set C := Finset.Icc 1 N \ A
      let intBlock : ℕ → Finset ℕ := fun q =>
        ((ActiveSmooth P (N / q)).filter (fun s => q * s ∈ C)).image (fun s => q * s)
      set intSet := (RoughSet P N).biUnion intBlock
      have hint_sub : intSet ⊆ C := by
        intro n hn
        rcases Finset.mem_biUnion.1 hn with ⟨q, _, hnq⟩
        rcases Finset.mem_image.1 hnq with ⟨s, hs, rfl⟩
        exact (Finset.mem_filter.1 hs).2
      have hint_disj : Set.PairwiseDisjoint (RoughSet P N : Set ℕ) intBlock := by
        intro q₁ hq₁ q₂ hq₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro n hn₁ hn₂
        rcases Finset.mem_image.1 hn₁ with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.1 hn₂ with ⟨s₂, hs₂, heq⟩
        have hq₁' : IsRough P q₁ := by have := mem_roughSet.1 hq₁; exact ⟨by omega, this.2.2⟩
        have hq₂' : IsRough P q₂ := by have := mem_roughSet.1 hq₂; exact ⟨by omega, this.2.2⟩
        have hs₁' : IsSmooth P s₁ := by
          have := mem_smoothSet.1 (activeSmooth_subset P _ (Finset.mem_filter.1 hs₁).1)
          exact ⟨by omega, this.2.2⟩
        have hs₂' : IsSmooth P s₂ := by
          have := mem_smoothSet.1 (activeSmooth_subset P _ (Finset.mem_filter.1 hs₂).1)
          exact ⟨by omega, this.2.2⟩
        exact hne (smooth_rough_unique hP_f hq₁' hq₂' hs₁' hs₂' heq.symm).1
      have hint_card : ∑ q ∈ RoughSet P N, L (N / q) ≤ intSet.card := by
        calc
          ∑ q ∈ RoughSet P N, L (N / q)
            ≤ ∑ q ∈ RoughSet P N, (intBlock q).card := by
                refine Finset.sum_le_sum fun q hq => ?_
                have hqpos : 0 < q := by have := (mem_roughSet.1 hq).1; omega
                have hscale : ∀ s ∈ SmoothSet P (N / q), q * s ∈ Finset.Icc 1 N := by
                  intro s hs
                  have hs' := mem_smoothSet.1 hs
                  rw [Finset.mem_Icc]
                  exact ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_pos hqpos (by omega)).ne',
                    (Nat.mul_le_mul_left q hs'.2.1).trans (Nat.mul_div_le N q)⟩
                have hcov := activeSmooth_cover_restrict (cover_of_noTriple_scale hqpos hno hscale)
                have hfilt_eq :
                    (SmoothSet P (N / q)).filter (fun s => q * s ∈ C) ∩ ActiveSmooth P (N / q) =
                      (ActiveSmooth P (N / q)).filter (fun s => q * s ∈ C) := by
                  ext s
                  simp only [Finset.mem_inter, Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨_, hC⟩, hAct⟩; exact ⟨hAct, hC⟩
                  · rintro ⟨hAct, hC⟩; exact ⟨⟨activeSmooth_subset P _ hAct, hC⟩, hAct⟩
                rw [hfilt_eq] at hcov
                have hcard : (intBlock q).card =
                    ((ActiveSmooth P (N / q)).filter (fun s => q * s ∈ C)).card :=
                  Finset.card_image_of_injective _ (fun x y hxy => Nat.eq_of_mul_eq_mul_left hqpos hxy)
                rw [hcard]
                exact hL (N / q) _ hcov
          _ = intSet.card := (Finset.card_biUnion hint_disj).symm
      -- Exterior blocks indexed by `(i, k)` via Sigma type or nested biUnion
      let winK : Fin wins.length → Finset ℕ := fun i =>
        RoughSet Q (N / (wins[i]).c) \ RoughSet Q (N / (wins[i]).L)
      let extCell : Fin wins.length → ℕ → Finset ℕ := fun i k =>
        ({k * (wins[i]).a, k * (wins[i]).b, k * (wins[i]).c} : Finset ℕ) ∩ C
      let extWinBlock : Fin wins.length → Finset ℕ := fun i =>
        (winK i).biUnion (extCell i)
      set extSet := (Finset.univ : Finset (Fin wins.length)).biUnion extWinBlock
      have hext_sub : extSet ⊆ C := by
        intro n hn
        rcases Finset.mem_biUnion.1 hn with ⟨i, _, hi⟩
        rcases Finset.mem_biUnion.1 hi with ⟨k, _, hk⟩
        exact (Finset.mem_inter.1 hk).2
      have hcell_disj : ∀ i₁ k₁ i₂ k₂, k₁ ∈ winK i₁ → k₂ ∈ winK i₂ →
          (i₁ ≠ i₂ ∨ k₁ ≠ k₂) → Disjoint (extCell i₁ k₁) (extCell i₂ k₂) := by
        intro i₁ k₁ i₂ k₂ hk₁ hk₂ hne
        rw [Finset.disjoint_left]
        intro n hn₁ hn₂
        have h1 := (Finset.mem_inter.1 hn₁).1
        have h2 := (Finset.mem_inter.1 hn₂).1
        have hk₁R : IsRough Q k₁ := by
          have := mem_roughSet.1 (Finset.mem_sdiff.1 hk₁).1
          exact ⟨by omega, this.2.2⟩
        have hk₂R : IsRough Q k₂ := by
          have := mem_roughSet.1 (Finset.mem_sdiff.1 hk₂).1
          exact ⟨by omega, this.2.2⟩
        have hw₁ := (hW.1 (wins[i₁]) (List.getElem_mem i₁.isLt)).1
        have hw₂ := (hW.1 (wins[i₂]) (List.getElem_mem i₂.isLt)).1
        -- Extract x₁ ∈ {a₁, b₁, c₁}, x₂ ∈ {a₂, b₂, c₂} with k₁ * x₁ = k₂ * x₂
        have hx₁ : ∃ x₁ ∈ ({(wins[i₁]).a, (wins[i₁]).b, (wins[i₁]).c} : Finset ℕ), k₁ * x₁ = n := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
          rcases h1 with rfl | rfl | rfl
          · exact ⟨_, Or.inl rfl, rfl⟩
          · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩
        have hx₂ : ∃ x₂ ∈ ({(wins[i₂]).a, (wins[i₂]).b, (wins[i₂]).c} : Finset ℕ), k₂ * x₂ = n := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
          rcases h2 with rfl | rfl | rfl
          · exact ⟨_, Or.inl rfl, rfl⟩
          · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩
        rcases hx₁ with ⟨x₁, hx₁m, heq₁⟩
        rcases hx₂ with ⟨x₂, hx₂m, heq₂⟩
        have hsm₁ := (hw₁.2.2 x₁ hx₁m).1
        have hsm₂ := (hw₂.2.2 x₂ hx₂m).1
        rcases smooth_rough_unique hQ_f hk₁R hk₂R hsm₁ hsm₂ (heq₁.trans heq₂.symm) with ⟨hk_eq, hx_eq⟩
        rcases hne with hi_ne | hk_ne
        · exact Finset.disjoint_left.1 (hW.2.1 i₁ i₂ hi_ne) hx₁m (hx_eq ▸ hx₂m)
        · exact hk_ne hk_eq
      have hext_card : extF N ≤ extSet.card := by
        have hdisj_outer : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin wins.length)) : Set (Fin wins.length)) extWinBlock := by
          intro i₁ _ i₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro n hn₁ hn₂
          rcases Finset.mem_biUnion.1 hn₁ with ⟨k₁, hk₁, h1⟩
          rcases Finset.mem_biUnion.1 hn₂ with ⟨k₂, hk₂, h2⟩
          exact Finset.disjoint_left.1 (hcell_disj i₁ k₁ i₂ k₂ hk₁ hk₂ (Or.inl hne)) h1 h2
        rw [Finset.card_biUnion hdisj_outer]
        refine Finset.sum_le_sum fun i _ => ?_
        have hdisj_inner : Set.PairwiseDisjoint (winK i : Set ℕ) (extCell i) := by
          intro k₁ hk₁ k₂ hk₂ hne
          exact hcell_disj i k₁ i k₂ hk₁ hk₂ (Or.inr hne)
        rw [Finset.card_biUnion hdisj_inner]
        have hge1 : ∀ k ∈ winK i, 1 ≤ (extCell i k).card := by
          intro k hk
          have hk' := mem_roughSet.1 (Finset.mem_sdiff.1 hk).1
          have hkpos : 0 < k := by omega
          have hw := (hW.1 (wins[i]) (List.getElem_mem i.isLt)).1
          have hmt := isTriple_mul hkpos hw.1
          have hkc : k * (wins[i]).c ≤ N := (Nat.mul_le_mul_left k (le_rfl)).trans <|
            by have := (Nat.mul_le_mul_right (wins[i]).c hk'.2.1).trans (by simpa [mul_comm] using Nat.mul_div_le N (wins[i]).c); simpa [mul_comm] using this
          have hin_Icc : ∀ x, 0 < x → x ≤ k * (wins[i]).c → x ∈ Finset.Icc 1 N := fun x hx1 hx2 =>
            Finset.mem_Icc.2 ⟨hx1, hx2.trans hkc⟩
          have hka := hin_Icc (k * (wins[i]).a) hmt.1 (le_of_lt (lt_trans hmt.2.1 hmt.2.2.1))
          have hkb := hin_Icc (k * (wins[i]).b) (lt_trans hmt.1 hmt.2.1) (le_of_lt hmt.2.2.1)
          have hkc_in := hin_Icc (k * (wins[i]).c) (lt_trans (lt_trans hmt.1 hmt.2.1) hmt.2.2.1) le_rfl
          by_contra hlt1
          have h0 : (extCell i k).card = 0 := by omega
          have hempty := Finset.card_eq_zero.1 h0
          have hnotC : ∀ x ∈ ({k * (wins[i]).a, k * (wins[i]).b, k * (wins[i]).c} : Finset ℕ), x ∉ C := by
            intro x hx hxC
            have : x ∈ extCell i k := Finset.mem_inter.2 ⟨hx, hxC⟩
            rw [hempty] at this
            simp at this
          have hA_a : k * (wins[i]).a ∈ A := by
            by_contra hna; exact hnotC _ (by simp) (Finset.mem_sdiff.2 ⟨hka, hna⟩)
          have hA_b : k * (wins[i]).b ∈ A := by
            by_contra hnb; exact hnotC _ (by simp) (Finset.mem_sdiff.2 ⟨hkb, hnb⟩)
          have hA_c : k * (wins[i]).c ∈ A := by
            by_contra hnc; exact hnotC _ (by simp) (Finset.mem_sdiff.2 ⟨hkc_in, hnc⟩)
          exact hno _ hA_a _ hA_b _ hA_c
            (Nat.ne_of_lt hmt.2.1) (Nat.ne_of_lt (lt_trans hmt.2.1 hmt.2.2.1))
            (Nat.ne_of_lt hmt.2.2.1) (isTriple_rat_eq hmt)
        calc
          (winK i).card = ∑ _k ∈ winK i, 1 := by simp
          _ ≤ ∑ k ∈ winK i, (extCell i k).card := Finset.sum_le_sum hge1
      have hdisj_IE : Disjoint intSet extSet := by
        rw [Finset.disjoint_left]
        intro n hnI hnE
        rcases Finset.mem_biUnion.1 hnI with ⟨q, hq, hnq⟩
        rcases Finset.mem_image.1 hnq with ⟨s, hs, rfl⟩
        rcases Finset.mem_biUnion.1 hnE with ⟨i, _, hni⟩
        rcases Finset.mem_biUnion.1 hni with ⟨k, hk, hnk⟩
        have hqR : IsRough P q := by have := mem_roughSet.1 hq; exact ⟨by omega, this.2.2⟩
        have hsAct : s ∈ ActiveSmooth P (N / q) := (Finset.mem_filter.1 hs).1
        rcases Finset.mem_sdiff.1 hk with ⟨hk1, hk2⟩
        have hk1' := mem_roughSet.1 hk1
        have hkR : IsRough Q k := ⟨by omega, hk1'.2.2⟩
        have hNk : N / (wins[i]).L < k := by
          by_contra hle
          exact hk2 (mem_roughSet.2 ⟨hk1'.1, Nat.le_of_not_gt hle, hk1'.2.2⟩)
        have hw := (hW.1 (wins[i]) (List.getElem_mem i.isLt)).1
        have hmem := (Finset.mem_inter.1 hnk).1
        have hx : ∃ x ∈ ({(wins[i]).a, (wins[i]).b, (wins[i]).c} : Finset ℕ), k * x = q * s := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with h1 | h1 | h1
          · exact ⟨_, Or.inl rfl, h1.symm⟩
          · exact ⟨_, Or.inr (Or.inl rfl), h1.symm⟩
          · exact ⟨_, Or.inr (Or.inr rfl), h1.symm⟩
        rcases hx with ⟨x, hxm, heqx⟩
        exact (hw.2.2 x hxm).2 N k q s hkR hNk hqR hsAct heqx
      calc
        (∑ q ∈ RoughSet P N, L (N / q)) + extF N
          ≤ intSet.card + extSet.card := Nat.add_le_add hint_card hext_card
        _ = (intSet ∪ extSet).card := (Finset.card_union_of_disjoint hdisj_IE).symm
        _ ≤ C.card := Finset.card_le_card (Finset.union_subset hint_sub hext_sub)
    · -- Limit of `(extF N : ℝ) / N`
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin wins.length)),
          Tendsto (fun N : ℕ =>
            (((RoughSet Q (N / (wins[i]).c) \ RoughSet Q (N / (wins[i]).L)).card : ℕ) : ℝ) / (N : ℝ))
            atTop (𝓝 (coprimeDensity Q * ((1 : ℝ) / ((wins[i]).c : ℝ) - (1 : ℝ) / ((wins[i]).L : ℝ)))) := by
        intro i _
        have hw := (hW.1 (wins[i]) (List.getElem_mem i.isLt)).1
        have hcpos : 0 < (wins[i]).c := by have := hw.1.1; have := hw.1.2.1; have := hw.1.2.2.1; omega
        have hLpos : 0 < (wins[i]).L := lt_trans hcpos hw.2.1
        have h1 := tendsto_roughCount_div_scale Q hQ_f hcpos
        have h2 := tendsto_roughCount_div_scale Q hQ_f hLpos
        have hsub := h1.sub h2
        have hlim : coprimeDensity Q * ((1 : ℝ) / ((wins[i]).c : ℝ)) -
            coprimeDensity Q * ((1 : ℝ) / ((wins[i]).L : ℝ)) =
            coprimeDensity Q * ((1 : ℝ) / ((wins[i]).c : ℝ) - (1 : ℝ) / ((wins[i]).L : ℝ)) := by ring
        rw [hlim] at hsub
        refine hsub.congr fun N => ?_
        have hsubR : RoughSet Q (N / (wins[i]).L) ⊆ RoughSet Q (N / (wins[i]).c) :=
          roughSet_subset_mono (Nat.div_le_div_left (le_of_lt hw.2.1) hcpos)
        have hcard : (RoughSet Q (N / (wins[i]).c) \ RoughSet Q (N / (wins[i]).L)).card =
            (RoughSet Q (N / (wins[i]).c)).card - (RoughSet Q (N / (wins[i]).L)).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsubR]
        rw [hcard, Nat.cast_sub (Finset.card_le_card hsubR), sub_div]
      have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin wins.length)) hterm
      have hlim_eq :
          ∑ i : Fin wins.length,
            coprimeDensity Q * ((1 : ℝ) / ((wins[i]).c : ℝ) - (1 : ℝ) / ((wins[i]).L : ℝ)) =
          extLim := (Finset.mul_sum _ _ _).symm
      rw [hlim_eq] at hsum
      refine hsum.congr fun N => ?_
      simp only [extF, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    · -- Lower bound on `extLim`
      have hrho_nn : 0 ≤ coprimeDensity Q := by
        unfold coprimeDensity
        refine Finset.prod_nonneg fun q hq => ?_
        have hqp : q.Prime := hQ_f q hq
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
        have hinv : (1 : ℝ) / q ≤ 1 := (div_le_one (by positivity)).2 hq1
        linarith
      refine mul_le_mul_of_nonneg_left ?_ hrho_nn
      simpa using hW.2.2

end ExteriorChecker

end Erdos302

end
