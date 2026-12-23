module

public import Erdos302.Density
public import Erdos302.Core

@[expose] public section

open Filter Finset
open scoped Topology

namespace Erdos302

/-!
# Soundness of Pure-Kernel Step-Function 3-Way Merge and Active Support Checkers

Computational definitions live in `Erdos302.Core` (zero Mathlib imports).
-/

section StepMerge

lemma evalStepAux_mono_acc {acc₁ acc₂ : ℕ} (hacc : acc₁ ≤ acc₂) :
    ∀ (J : List (ℕ × ℕ)) (n : ℕ), evalStepAux acc₁ J n ≤ evalStepAux acc₂ J n
  | [], _ => hacc
  | (a, v) :: rest, n => by
    unfold evalStepAux
    split_ifs
    · exact hacc
    · exact le_rfl

lemma evalStepAux_ge_acc {prevA prevV X : ℕ} :
    ∀ (J : List (ℕ × ℕ)), jumpListValidAux prevA prevV X J = true →
      ∀ n, prevV ≤ evalStepAux prevV J n
  | [], _, _ => le_rfl
  | (a, v) :: rest, hval, n => by
    simp only [jumpListValidAux, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hval
    unfold evalStepAux
    split_ifs
    · exact le_rfl
    · exact hval.1.2.trans (evalStepAux_ge_acc rest hval.2 n)

lemma evalStepAux_mono {prevA prevV X : ℕ} :
    ∀ (J : List (ℕ × ℕ)), jumpListValidAux prevA prevV X J = true →
      ∀ {m n}, m ≤ n → evalStepAux prevV J m ≤ evalStepAux prevV J n
  | [], _, _, _, _ => le_rfl
  | (a, v) :: rest, hval, m, n, hmn => by
    simp only [jumpListValidAux, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hval
    unfold evalStepAux
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hval.1.2.trans (evalStepAux_ge_acc rest hval.2 n)
    · rw [Nat.blt_eq] at h1; simp only [Nat.blt_eq] at h2; omega
    · exact evalStepAux_mono rest hval.2 hmn

lemma evalStep_mono {X : ℕ} {J : List (ℕ × ℕ)} (hJ : jumpListValid X J = true)
    {m n : ℕ} (hmn : m ≤ n) : evalStep J m ≤ evalStep J n :=
  evalStepAux_mono J hJ hmn

lemma evalStep_zero {X : ℕ} {J : List (ℕ × ℕ)} (hJ : jumpListValid X J = true) :
    evalStep J 0 = 0 := by
  cases J with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨a, v⟩
    simp only [jumpListValid, jumpListValidAux, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hJ
    have hlt : Nat.blt 0 a = true := Nat.blt_eq.mpr hJ.1.1.1
    simp [evalStep, evalStepAux, hlt]

/-- Key invariance lemma: if `J` is valid with `prevA < head.1`, then for `n < head.1`,
    `evalStepAux prevV J n = prevV`. -/
lemma evalStepAux_of_lt_head {prevV a v : ℕ} {rest : List (ℕ × ℕ)} {n : ℕ} (hn : n < a) :
    evalStepAux prevV ((a, v) :: rest) n = prevV := by
  have hlt : Nat.blt n a = true := Nat.blt_eq.mpr hn
  simp [evalStepAux, hlt]

/-- Scaling a jump list by `p ≥ 1` represents `n ↦ evalStep J (n / p)`. -/
lemma evalStepAux_scale {p : ℕ} (hp : 0 < p) (acc : ℕ) :
    ∀ (J : List (ℕ × ℕ)) (n : ℕ),
      evalStepAux acc (J.map (fun av => (p * av.1, av.2))) n = evalStepAux acc J (n / p)
  | [], _ => rfl
  | (a, v) :: rest, n => by
    simp only [List.map_cons, evalStepAux]
    have hiff : n < p * a ↔ n / p < a := by
      rw [Nat.div_lt_iff_lt_mul hp, mul_comm]
    by_cases h : n / p < a
    · have h1 : Nat.blt (n / p) a = true := Nat.blt_eq.mpr h
      have h2 : Nat.blt n (p * a) = true := Nat.blt_eq.mpr (hiff.2 h)
      simp [h1, h2]
    · have h1 : Nat.blt (n / p) a = false := by
        cases hc : Nat.blt (n / p) a with
        | false => rfl
        | true => exact absurd (Nat.blt_eq.mp hc) h
      have h2 : Nat.blt n (p * a) = false := by
        cases hc : Nat.blt n (p * a) with
        | false => rfl
        | true => exact absurd (hiff.1 (Nat.blt_eq.mp hc)) h
      simp [h1, h2, evalStepAux_scale hp v rest n]

lemma evalStep_scale {p : ℕ} (hp : 0 < p) (J : List (ℕ × ℕ)) (n : ℕ) :
    evalStep (J.map (fun av => (p * av.1, av.2))) n = evalStep J (n / p) :=
  evalStepAux_scale hp 0 J n

lemma advanceJumps_eval (pos v : ℕ) :
    ∀ (J : List (ℕ × ℕ)) (n : ℕ), pos ≤ n →
      let res := advanceJumps pos v J
      evalStepAux res.1 res.2 n = evalStepAux v J n
  | [], _, _ => rfl
  | (a, v') :: rest, n, hpn => by
    unfold advanceJumps
    split_ifs with ha
    · rw [Nat.ble_eq] at ha
      have hna : Nat.blt n a = false := by
        cases hc : Nat.blt n a with
        | false => rfl
        | true => rw [Nat.blt_eq] at hc; omega
      simp only [evalStepAux, hna, Bool.false_eq_true, ↓reduceIte]
      exact advanceJumps_eval pos v' rest n hpn
    · rfl

lemma advanceJumps_head_gt (pos v : ℕ) :
    ∀ (J : List (ℕ × ℕ)),
      ∀ a v' rest, (advanceJumps pos v J).2 = (a, v') :: rest → pos < a
  | [], _, _, _, h => by simp [advanceJumps] at h
  | (a₀, v₀) :: rest₀, a, v', rest, h => by
    unfold advanceJumps at h
    split_ifs at h with ha
    · exact advanceJumps_head_gt pos v₀ rest₀ a v' rest h
    · simp only [Nat.ble_eq] at ha
      injection h with h1 _; injection h1 with h2 _; omega

lemma evalStepAux_const_on_lt {v cap : ℕ} {J : List (ℕ × ℕ)} {n : ℕ}
    (hn : n < nextBreak cap J) :
    evalStepAux v J n = v := by
  cases J with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨a, v'⟩
    simp only [nextBreak, lt_min_iff] at hn
    have hlt : Nat.blt n a = true := Nat.blt_eq.mpr hn.2
    simp [evalStepAux, hlt]

/-- Telescoping real sum identity: `∑_{n ∈ Ico lo hi} (1/n - 1/(n+1)) = (hi - lo) / (lo * hi)`. -/
lemma sum_Ico_recip_diff {lo hi : ℕ} (hlo : 0 < lo) (hle : lo ≤ hi) :
    ∑ n ∈ Finset.Ico lo hi, ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) + 1)) =
      ((hi - lo : ℕ) : ℝ) / ((lo : ℝ) * (hi : ℝ)) := by
  induction hi with
  | zero =>
    omega
  | succ m ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hlem : lo ≤ m := Nat.le_of_lt_succ hlt
      rw [Finset.sum_Ico_succ_top hlem, ih hlem]
      have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
      have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hlo hlem)
      have hm1R : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hsub1 : ((m - lo : ℕ) : ℝ) = (m : ℝ) - (lo : ℝ) := Nat.cast_sub hlem
      have hsub2 : ((m + 1 - lo : ℕ) : ℝ) = (m : ℝ) + 1 - (lo : ℝ) := by
        rw [Nat.cast_sub hle, Nat.cast_succ]
      rw [hsub1, hsub2, Nat.cast_succ]
      field_simp
      ring

/-- Soundness of `mergeCheckAux`: proves BOTH `vP + vD ≤ vC` on `[pos, X]` AND the scaled
    density lower bound! -/
lemma mergeCheckAux_sound (X K : ℕ) (hK : 0 < K) :
    ∀ (fuel pos vC vP vD : ℕ) (jC jP jD : List (ℕ × ℕ)) (acc out : ℕ),
      0 < pos →
      mergeCheckAux X K fuel pos vC vP vD jC jP jD acc = some out →
      (∀ n, pos ≤ n → n ≤ X →
        evalStepAux vP jP n + evalStepAux vD jD n ≤ evalStepAux vC jC n) ∧
      ((out - acc : ℕ) : ℝ) / (K : ℝ) ≤
        ∑ n ∈ Finset.Ico pos (X + 1),
          ((evalStepAux vC jC n - evalStepAux vP jP n - evalStepAux vD jD n : ℕ) : ℝ) *
            ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) + 1))
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [mergeCheckAux] at h
  | fuel + 1, pos, vC, vP, vD, jC, jP, jD, acc, out, hpos, h => by
    unfold mergeCheckAux at h
    split_ifs at h with hgt
    · rw [Nat.blt_eq] at hgt
      injection h with hout
      subst hout
      have hempty : Finset.Ico pos (X + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      refine ⟨fun n hn1 hn2 => by omega, ?_⟩
      simp [hempty]
    · set rC := advanceJumps pos vC jC
      set rP := advanceJumps pos vP jP
      set rD := advanceJumps pos vD jD
      dsimp only at h
      split_ifs at h with hle hhi
      · rw [Nat.ble_eq] at hle
        rw [Nat.blt_eq] at hhi
        set d := rC.1 - (rP.1 + rD.1)
        set hi := min (nextBreak (X + 1) rC.2) (min (nextBreak (X + 1) rP.2) (nextBreak (X + 1) rD.2))
        set seg := (K * d * (hi - pos)) / (pos * hi)
        have hhi_le : hi ≤ X + 1 := by
          have h1 : nextBreak (X + 1) rC.2 ≤ X + 1 := by
            cases rC.2 with
            | nil => exact le_rfl
            | cons _ _ => exact min_le_left _ _
          exact (min_le_left _ _).trans h1
        have hih := mergeCheckAux_sound X K hK fuel hi rC.1 rP.1 rD.1 rC.2 rP.2 rD.2
          (acc + seg) out (lt_trans hpos hhi) h
        have hseg_eq : ∀ n, pos ≤ n → n < hi →
            evalStepAux vC jC n = rC.1 ∧
            evalStepAux vP jP n = rP.1 ∧
            evalStepAux vD jD n = rD.1 := by
          intro n hn1 hn2
          have hC : evalStepAux vC jC n = evalStepAux rC.1 rC.2 n :=
            (advanceJumps_eval pos vC jC n hn1).symm
          have hP : evalStepAux vP jP n = evalStepAux rP.1 rP.2 n :=
            (advanceJumps_eval pos vP jP n hn1).symm
          have hD : evalStepAux vD jD n = evalStepAux rD.1 rD.2 n :=
            (advanceJumps_eval pos vD jD n hn1).symm
          rw [hC, hP, hD]
          refine ⟨evalStepAux_const_on_lt (lt_of_lt_of_le hn2 (min_le_left _ _)),
                  evalStepAux_const_on_lt (lt_of_lt_of_le hn2 ((min_le_right _ _).trans (min_le_left _ _))),
                  evalStepAux_const_on_lt (lt_of_lt_of_le hn2 ((min_le_right _ _).trans (min_le_right _ _)))⟩
        have htail_eq : ∀ n, hi ≤ n →
            evalStepAux vC jC n = evalStepAux rC.1 rC.2 n ∧
            evalStepAux vP jP n = evalStepAux rP.1 rP.2 n ∧
            evalStepAux vD jD n = evalStepAux rD.1 rD.2 n := by
          intro n hn
          have hpn : pos ≤ n := le_trans (le_of_lt hhi) hn
          exact ⟨(advanceJumps_eval pos vC jC n hpn).symm,
                 (advanceJumps_eval pos vP jP n hpn).symm,
                 (advanceJumps_eval pos vD jD n hpn).symm⟩
        constructor
        · intro n hn1 hn2
          by_cases hlt : n < hi
          · rcases hseg_eq n hn1 hlt with ⟨eC, eP, eD⟩
            rw [eC, eP, eD]; exact hle
          · rcases htail_eq n (Nat.le_of_not_lt hlt) with ⟨eC, eP, eD⟩
            rw [eC, eP, eD]
            exact hih.1 n (Nat.le_of_not_lt hlt) hn2
        · have hsplit :
              ∑ n ∈ Finset.Ico pos (X + 1),
                ((evalStepAux vC jC n - evalStepAux vP jP n - evalStepAux vD jD n : ℕ) : ℝ) *
                  ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) + 1)) =
              (∑ n ∈ Finset.Ico pos hi,
                ((evalStepAux vC jC n - evalStepAux vP jP n - evalStepAux vD jD n : ℕ) : ℝ) *
                  ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) + 1))) +
              (∑ n ∈ Finset.Ico hi (X + 1),
                ((evalStepAux vC jC n - evalStepAux vP jP n - evalStepAux vD jD n : ℕ) : ℝ) *
                  ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) + 1))) :=
            (Finset.sum_Ico_consecutive _ (le_of_lt hhi) hhi_le).symm
          rw [hsplit]
          have h1 :
              ∑ n ∈ Finset.Ico pos hi,
                ((evalStepAux vC jC n - evalStepAux vP jP n - evalStepAux vD jD n : ℕ) : ℝ) *
                  ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) + 1)) =
              (d : ℝ) * (((hi - pos : ℕ) : ℝ) / ((pos : ℝ) * (hi : ℝ))) := by
            have hcongr :
                ∑ n ∈ Finset.Ico pos hi,
                  ((evalStepAux vC jC n - evalStepAux vP jP n - evalStepAux vD jD n : ℕ) : ℝ) *
                    ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) + 1)) =
                ∑ n ∈ Finset.Ico pos hi,
                  (d : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) + 1)) := by
              refine Finset.sum_congr rfl fun n hn => ?_
              rcases Finset.mem_Ico.1 hn with ⟨hn1, hn2⟩
              rcases hseg_eq n hn1 hn2 with ⟨eC, eP, eD⟩
              rw [eC, eP, eD]
              have hd_eq : rC.1 - rP.1 - rD.1 = d := by omega
              rw [hd_eq]
            rw [hcongr, ← Finset.mul_sum, sum_Ico_recip_diff hpos (le_of_lt hhi)]
          have h2 :
              ∑ n ∈ Finset.Ico hi (X + 1),
                ((evalStepAux vC jC n - evalStepAux vP jP n - evalStepAux vD jD n : ℕ) : ℝ) *
                  ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) + 1)) =
              ∑ n ∈ Finset.Ico hi (X + 1),
                ((evalStepAux rC.1 rC.2 n - evalStepAux rP.1 rP.2 n - evalStepAux rD.1 rD.2 n : ℕ) : ℝ) *
                  ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) + 1)) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rcases htail_eq n (Finset.mem_Ico.1 hn).1 with ⟨eC, eP, eD⟩
            rw [eC, eP, eD]
          rw [h1, h2]
          have hseg_le : (seg : ℝ) / (K : ℝ) ≤ (d : ℝ) * (((hi - pos : ℕ) : ℝ) / ((pos : ℝ) * (hi : ℝ))) := by
            have hKR : (0 : ℝ) < K := by exact_mod_cast hK
            have hden : (0 : ℝ) < (pos : ℝ) * (hi : ℝ) := by
              have h1 : (0 : ℝ) < pos := by exact_mod_cast hpos
              have h2 : (0 : ℝ) < hi := by exact_mod_cast (lt_trans hpos hhi)
              positivity
            have hdiv : ((seg : ℕ) : ℝ) * ((pos : ℝ) * (hi : ℝ)) ≤ (K : ℝ) * (d : ℝ) * ((hi - pos : ℕ) : ℝ) := by
              have hnat : seg * (pos * hi) ≤ K * d * (hi - pos) := Nat.div_mul_le_self _ _
              exact_mod_cast hnat
            rw [div_le_iff₀ hKR]
            have hle' := (le_div_iff₀ hden).2 hdiv
            calc
              (seg : ℝ) ≤ (K : ℝ) * (d : ℝ) * ((hi - pos : ℕ) : ℝ) / ((pos : ℝ) * (hi : ℝ)) := hle'
              _ = (d : ℝ) * (((hi - pos : ℕ) : ℝ) / ((pos : ℝ) * (hi : ℝ))) * (K : ℝ) := by ring
          have hout_ge : acc + seg ≤ out := by
            -- Prove monotonicity of `acc` in `mergeCheckAux`:
            clear hih h1 h2 hseg_le hsplit hseg_eq htail_eq
            have hmono : ∀ f p0 a1 a2 a3 l1 l2 l3 ac o,
                mergeCheckAux X K f p0 a1 a2 a3 l1 l2 l3 ac = some o → ac ≤ o := by
              intro f
              induction f with
              | zero => intro _ _ _ _ _ _ _ _ _ h0; simp [mergeCheckAux] at h0
              | succ f ihf =>
                intro p0 a1 a2 a3 l1 l2 l3 ac o h0
                unfold mergeCheckAux at h0
                split_ifs at h0 with hgt0
                · injection h0 with h1; omega
                · dsimp only at h0
                  split_ifs at h0
                  exact (Nat.le_add_right ac _).trans (ihf _ _ _ _ _ _ _ _ _ h0)
            exact hmono fuel hi rC.1 rP.1 rD.1 rC.2 rP.2 rD.2 (acc + seg) out h
          have hsub_eq : ((out - acc : ℕ) : ℝ) / (K : ℝ) =
              (seg : ℝ) / (K : ℝ) + ((out - (acc + seg) : ℕ) : ℝ) / (K : ℝ) := by
            have hsum : acc + (seg + (out - (acc + seg))) = out := by
              rw [← add_assoc, Nat.add_sub_of_le hout_ge]
            have hnat : out - acc = seg + (out - (acc + seg)) := by
              conv_lhs => rw [← hsum]
              exact Nat.add_sub_cancel_left acc _
            rw [hnat, Nat.cast_add, add_div]
          rw [hsub_eq]
          exact add_le_add hseg_le hih.2

/-- Top-level soundness of `mergeCheck`: certifies `L_prev n + L_cur (n/p) ≤ L_cur n` on `[1, X]`
    and the scaled omission mass lower bound! -/
theorem mergeCheck_sound {p X K out : ℕ} (hp : 0 < p) (hK : 0 < K)
    {jP jC : List (ℕ × ℕ)} (h : mergeCheck p X K jP jC = some out) :
    (∀ n, 1 ≤ n → n ≤ X → evalStep jP n + evalStep jC (n / p) ≤ evalStep jC n) ∧
    (out : ℝ) / (K : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 X,
        ((evalStep jC n - evalStep jP n - evalStep jC (n / p) : ℕ) : ℝ) *
          ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) + 1)) := by
  unfold mergeCheck at h
  have hs := mergeCheckAux_sound X K hK _ 1 0 0 0 jC jP (jC.map (fun av => (p * av.1, av.2))) 0 out
    Nat.one_pos h
  have hIco : Finset.Ico 1 (X + 1) = Finset.Icc 1 X := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco] at hs
  refine ⟨?_, ?_⟩
  · intro n hn1 hn2
    have h1 := hs.1 n hn1 hn2
    rw [evalStepAux_scale hp 0 jC n] at h1
    exact h1
  · have h2 := hs.2
    rw [Nat.sub_zero] at h2
    refine h2.trans_eq ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [evalStepAux_scale hp 0 jC n]
    rfl

end StepMerge

/-!
## Exact Active-Support Criterion via Divisors of `s²`

If `(a, b, c)` is a triple with `c ≤ m` and `s ∈ {a, b, c}`, then `s²` has a divisor `k ∈ [1, s)`
satisfying one of three elementary bounds. Hence any `s` with no such divisor is never touched
by any triple in `[1, m]`, and may be omitted from the support of any cover lower bound on `[1, m]`.
-/
section ActiveSupport

lemma mem_mulPrimePows_of_mem (p : ℕ) :
    ∀ (f cur n : ℕ) (acc : List ℕ) (y : ℕ),
      y ∈ acc → y ∈ mulPrimePows p f cur n acc
  | 0, _, _, _, _, hy => hy
  | f + 1, cur, n, acc, y, hy => by
    unfold mulPrimePows
    split_ifs
    · exact mem_mulPrimePows_of_mem p f (cur * p) (n / p) ((cur * p) :: acc) y (List.mem_cons_of_mem _ hy)
    · exact hy

lemma mem_mulPrimePows_pow (p : ℕ) :
    ∀ (e f cur n : ℕ) (acc : List ℕ),
      e ≤ f → 2 ≤ p → p ^ e ∣ n → cur ∈ acc →
      cur * p ^ e ∈ mulPrimePows p f cur n acc
  | 0, _, cur, _, acc, _, _, _, hcur => by
    simpa [pow_zero, mul_one] using mem_mulPrimePows_of_mem p _ cur _ acc cur hcur
  | e + 1, 0, _, _, _, hef, _, _, _ => by omega
  | e + 1, f + 1, cur, n, acc, hef, hp, hdvd, _ => by
    have hpdvd : p ∣ n := (dvd_pow_self p (Nat.succ_ne_zero e)).trans hdvd
    have hmod : Nat.beq (n % p) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hpdvd)
    unfold mulPrimePows
    simp only [hmod, ↓reduceIte]
    have hdvd' : p ^ e ∣ n / p := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [hq, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < p)]
    have hmul : cur * p ^ (e + 1) = (cur * p) * p ^ e := by rw [pow_succ', mul_assoc]
    rw [hmul]
    exact mem_mulPrimePows_pow p e f (cur * p) (n / p) ((cur * p) :: acc)
      (by omega) hp hdvd' (by simp)

lemma mem_foldl_mul_append :
    ∀ (pows acc init : List ℕ) (pk a : ℕ),
      pk ∈ pows → a ∈ acc → pk * a ∈ pows.foldl (fun l x => l ++ acc.map (x * ·)) init
  | [], _, _, _, _, hpk, _ => by simp at hpk
  | x :: xs, acc, init, pk, a, hpk, ha => by
    simp only [List.foldl_cons]
    have hpres : ∀ (l cur : List ℕ) (y : ℕ), y ∈ cur →
        y ∈ l.foldl (fun u z => u ++ acc.map (z * ·)) cur := by
      intro l
      induction l with
      | nil => intro cur y hy; exact hy
      | cons z zs ih =>
        intro cur y hy
        exact ih _ y (List.mem_append_left _ hy)
    rcases List.mem_cons.1 hpk with rfl | htail
    · exact hpres xs _ (pk * a) (List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩))
    · exact mem_foldl_mul_append xs acc _ pk a htail ha

lemma smoothSqDivisorsAux_complete :
    ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime) →
      ∀ {s d a : ℕ} {acc : List ℕ},
        0 < s → d ∣ s * s → IsSmooth ps.toFinset d → d < 2 ^ 40 → a ∈ acc →
        d * a ∈ smoothSqDivisorsAux ps s acc
  | [], _, s, d, a, acc, _, _, hd_sm, _, ha => by
    have hd1 : d = 1 := by
      by_contra hne
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
      have := hd_sm.2 q (Nat.mem_primeFactors.2 ⟨hq, hqdvd, hd_sm.1.ne'⟩)
      simp at this
    subst hd1
    simpa [smoothSqDivisorsAux] using ha
  | p :: ps, hps, s, d, a, acc, hspos, hds, hd_sm, hd40, ha => by
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    set e := d.factorization p
    set d' := d / p ^ e
    have hpe_dvd : p ^ e ∣ d := Nat.ordProj_dvd d p
    have hd_eq : d' * p ^ e = d := Nat.div_mul_cancel hpe_dvd
    have hd'_pos : 0 < d' := by
      by_contra h0
      have hd'0 : d' = 0 := Nat.eq_zero_of_not_pos h0
      rw [hd'0, zero_mul] at hd_eq
      exact hd_sm.1.ne' hd_eq.symm
    have hnp_d' : ¬ p ∣ d' := by
      intro hdvd
      have hsucc : p ^ (e + 1) ∣ d := by
        rw [pow_succ, ← hd_eq, mul_comm d' (p ^ e)]
        exact mul_dvd_mul_left (p ^ e) hdvd
      have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization hd_sm.1.ne').1 hsucc
      omega
    have hd'_sm : IsSmooth ps.toFinset d' := by
      refine ⟨hd'_pos, ?_⟩
      intro q hq
      rw [Nat.mem_primeFactors] at hq
      have hqd : q ∣ d := hq.2.1.trans (by rw [← hd_eq]; exact dvd_mul_right d' (p ^ e))
      have hqmem := hd_sm.2 q (Nat.mem_primeFactors.2 ⟨hq.1, hqd, hd_sm.1.ne'⟩)
      simp only [List.toFinset_cons, Finset.mem_insert] at hqmem
      rcases hqmem with rfl | hqps
      · exact absurd hq.2.1 hnp_d'
      · exact hqps
    have hd'_dvd : d' ∣ s * s := (by rw [← hd_eq]; exact dvd_mul_right d' (p ^ e) : d' ∣ d).trans hds
    have hd'_40 : d' < 2 ^ 40 := lt_of_le_of_lt (Nat.le_of_dvd hd_sm.1 (by rw [← hd_eq]; exact dvd_mul_right _ _)) hd40
    unfold smoothSqDivisorsAux
    by_cases hskip : (Nat.ble p 1 || !(Nat.beq (s % p) 0)) = true
    · simp only [hskip, ↓reduceIte]
      have he0 : e = 0 := by
        by_contra hne0
        have hp_le1 : ¬ (p ≤ 1) := by have := hp.two_le; omega
        have hpe_ss : p ^ e ∣ s * s := hpe_dvd.trans hds
        have hp_ss : p ∣ s * s := (dvd_pow_self p hne0).trans hpe_ss
        have hp_s : p ∣ s := (hp.dvd_mul.1 hp_ss).elim id id
        have hmod : s % p = 0 := Nat.mod_eq_zero_of_dvd hp_s
        simp [Nat.ble_eq, hp_le1, hmod] at hskip
      have hd_eq' : d = d' := by rw [← hd_eq, he0, pow_zero, mul_one]
      rw [hd_eq']
      exact smoothSqDivisorsAux_complete ps hps' hspos hd'_dvd hd'_sm hd'_40 ha
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      have he_le : e ≤ 40 := by
        have h2e : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        have hpe_le : p ^ e ≤ d := Nat.le_of_dvd hd_sm.1 hpe_dvd
        have h2lt : 2 ^ e < 2 ^ 40 := lt_of_le_of_lt (h2e.trans hpe_le) hd40
        exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2lt)
      have hpe_in : p ^ e ∈ mulPrimePows p 40 1 (s * s) [1] := by
        simpa [one_mul] using mem_mulPrimePows_pow p e 40 1 (s * s) [1]
          he_le hp.two_le (hpe_dvd.trans hds) (by simp)
      have hpa_in : p ^ e * a ∈ (mulPrimePows p 40 1 (s * s) [1]).foldl
          (fun l pk => l ++ acc.map (pk * ·)) [] :=
        mem_foldl_mul_append _ acc [] (p ^ e) a hpe_in ha
      have hmul : d * a = d' * (p ^ e * a) := by rw [← hd_eq, mul_assoc]
      rw [hmul]
      exact smoothSqDivisorsAux_complete ps hps' hspos hd'_dvd hd'_sm hd'_40 hpa_in

/-- Core polynomial identities showing any triple vertex has a witnessing divisor `k ∣ s²`. -/
lemma triple_witness_div {a b c m s : ℕ} (ht : IsTriple a b c) (hcm : c ≤ m)
    (hs : s = a ∨ s = b ∨ s = c) :
    1 < s ∧ s ≤ m ∧
    ∃ k, k ∣ s * s ∧ 1 ≤ k ∧ k < s ∧
      (s + (s * s) / k ≤ m ∨ (2 * k < s ∧ (s * s) / k - s ≤ m) ∨ s < 2 * k) := by
  rcases ht with ⟨ha, hab, hbc, heq⟩
  have h1a : 1 < a := by
    by_contra hle
    have ha1 : a = 1 := by omega
    subst ha1
    nlinarith
  rcases hs with rfl | rfl | rfl
  · refine ⟨h1a, by omega, b - s, ?_, by omega, ?_, Or.inl ?_⟩
    · refine ⟨c - s, ?_⟩
      have : (b - s) * (c - s) + s * (b + c) = s * s + b * c := by
        zify [le_of_lt hab, le_of_lt (lt_trans hab hbc)]; ring
      nlinarith
    · have hprod : (b - s) * (c - s) = s * s := by
        zify [le_of_lt hab, le_of_lt (lt_trans hab hbc)]
        linarith [show (s : ℤ) * (b + c) = b * c by exact_mod_cast heq]
      have hlt : b - s < c - s := by omega
      nlinarith
    · have hprod : (b - s) * (c - s) = s * s := by
        zify [le_of_lt hab, le_of_lt (lt_trans hab hbc)]
        linarith [show (s : ℤ) * (b + c) = b * c by exact_mod_cast heq]
      have hdiv : (s * s) / (b - s) = c - s := by
        rw [← hprod, Nat.mul_div_cancel_left _ (by omega)]
      omega
  · refine ⟨by omega, by omega, s - a, ?_, by omega, by omega, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
    · refine ⟨s + c, ?_⟩
      have : (s - a) * (s + c) + a * (s + c) = s * s + s * c := by
        zify [le_of_lt hab]; ring
      nlinarith
    · have hprod : (s - a) * (s + c) = s * s := by
        zify [le_of_lt hab]
        linarith [show (a : ℤ) * (s + c) = s * c by exact_mod_cast heq]
      nlinarith
    · have hprod : (s - a) * (s + c) = s * s := by
        zify [le_of_lt hab]
        linarith [show (a : ℤ) * (s + c) = s * c by exact_mod_cast heq]
      have hdiv : (s * s) / (s - a) = s + c := by
        rw [← hprod, Nat.mul_div_cancel_left _ (by omega)]
      omega
  · refine ⟨by omega, hcm, s - a, ?_, by omega, by omega, Or.inr (Or.inr ?_)⟩
    · refine ⟨b + s, ?_⟩
      have : (s - a) * (b + s) + a * (b + s) = s * s + b * s := by
        zify [le_of_lt (lt_trans hab hbc)]; ring
      nlinarith
    · have hprod : (s - a) * (b + s) = s * s := by
        zify [le_of_lt (lt_trans hab hbc)]
        linarith [show (a : ℤ) * (b + s) = b * s by exact_mod_cast heq]
      nlinarith

/-- Completeness of `isActiveBound`: if `s < 2^20` is `ps`-smooth and appears in any triple
    `(a, b, c)` with `c ≤ m`, then `isActiveBound ps m s = true`. -/
theorem isActiveBound_complete {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime)
    {a b c m s : ℕ} (hs_sm : IsSmooth ps.toFinset s) (hs20 : s < 2 ^ 20)
    (ht : IsTriple a b c) (hcm : c ≤ m) (hmem : s = a ∨ s = b ∨ s = c) :
    isActiveBound ps m s = true := by
  obtain ⟨h1s, hsm, k, hk_dvd, hk1, hks, hcond⟩ := triple_witness_div ht hcm hmem
  have hnot_skip : ¬ ((Nat.ble s 1 || Nat.blt m s) = true) := by
    simp only [Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, not_or]
    omega
  unfold isActiveBound
  simp only [hnot_skip]
  refine List.any_eq_true.2 ⟨k, ?_, by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq]
    refine ⟨⟨hk1, hks⟩, ?_⟩
    rcases hcond with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3⟩
  have hk_sm : IsSmooth ps.toFinset k := by
    refine ⟨by omega, ?_⟩
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    have hqs2 : q ∣ s * s := hq.2.1.trans hk_dvd
    have hqs : q ∣ s := (hq.1.dvd_mul.1 hqs2).elim id id
    exact hs_sm.2 q (Nat.mem_primeFactors.2 ⟨hq.1, hqs, hs_sm.1.ne'⟩)
  have hk40 : k < 2 ^ 40 := by
    have hss : s * s < 2 ^ 40 := by
      have : s * s < 2 ^ 20 * 2 ^ 20 := Nat.mul_lt_mul_of_lt_of_lt hs20 hs20
      simpa [← pow_add] using this
    exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos hs_sm.1 hs_sm.1) hk_dvd) hss
  simpa [mul_one] using smoothSqDivisorsAux_complete ps hps hs_sm.1 hk_dvd hk_sm hk40 (List.mem_singleton_self 1)

end ActiveSupport

/-!
## Weighted Packing, Local Gadgets (`kite5`, `triple3`), and 3-Way Branching
-/
section PackingLemmas

/-- Weighted packing dual bound: if every row `r` forces `≥ demand r` cover vertices in `supp r`,
    and every vertex `v` has total weight `≤ D`, then `D * (lb - 1) < ∑ w_r * demand_r`
    implies `lb ≤ C.card`! -/
theorem weighted_packing_cover_bound {ι : Type*} (R : Finset ι)
    (supp : ι → Finset ℕ) (demand weight : ι → ℕ)
    (C : Finset ℕ) (D lb : ℕ)
    (hdem : ∀ r ∈ R, demand r ≤ (C ∩ supp r).card)
    (hload : ∀ v ∈ C, ∑ r ∈ R.filter (fun r => v ∈ supp r), weight r ≤ D)
    (hnum : D * (lb - 1) < ∑ r ∈ R, weight r * demand r) :
    lb ≤ C.card := by
  have hsum : ∑ r ∈ R, weight r * demand r ≤ D * C.card := by
    calc
      ∑ r ∈ R, weight r * demand r
        ≤ ∑ r ∈ R, weight r * (C ∩ supp r).card :=
            Finset.sum_le_sum fun r hr => Nat.mul_le_mul_left _ (hdem r hr)
      _ = ∑ r ∈ R, ∑ v ∈ C, if v ∈ supp r then weight r else 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hcap : (C ∩ supp r).card = (C.filter (fun v => v ∈ supp r)).card := by
              apply congrArg Finset.card
              ext v; simp [Finset.mem_inter, Finset.mem_filter]
            rw [mul_comm, hcap, ← smul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      _ = ∑ v ∈ C, ∑ r ∈ R, if v ∈ supp r then weight r else 0 := Finset.sum_comm
      _ = ∑ v ∈ C, ∑ r ∈ R.filter (fun r => v ∈ supp r), weight r := by
            refine Finset.sum_congr rfl fun v _ => (Finset.sum_filter (fun r => v ∈ supp r) weight).symm
      _ ≤ ∑ _v ∈ C, D := Finset.sum_le_sum hload
      _ = C.card * D := by simp
      _ = D * C.card := mul_comm _ _
  have hlt : D * (lb - 1) < D * C.card := lt_of_lt_of_le hnum hsum
  have hDpos : 0 < D := by
    by_contra h0
    have : D = 0 := by omega
    subst this
    simp at hlt
  have h1 : lb - 1 < C.card := Nat.lt_of_mul_lt_mul_left hlt
  omega

/-- Five-vertex kite `{2g, 3g, 4g, 6g, 12g}` always forces `≥ 2` omissions! -/
lemma kite5_cover_ge_two {g : ℕ} (hg : 0 < g) {S C : Finset ℕ}
    (hcov : IsCoverOn S C)
    (h2 : 2 * g ∈ S) (h3 : 3 * g ∈ S) (h4 : 4 * g ∈ S) (h6 : 6 * g ∈ S) (h12 : 12 * g ∈ S) :
    2 ≤ (C ∩ {2 * g, 3 * g, 4 * g, 6 * g, 12 * g}).card := by
  have ht1 : IsTriple (2 * g) (3 * g) (6 * g) := by
    refine ⟨by omega, by omega, by omega, by ring⟩
  have ht2 : IsTriple (3 * g) (4 * g) (12 * g) := by
    refine ⟨by omega, by omega, by omega, by ring⟩
  have ht3 : IsTriple (4 * g) (6 * g) (12 * g) := by
    refine ⟨by omega, by omega, by omega, by ring⟩
  have hc1 := hcov _ h2 _ h3 _ h6 ht1
  have hc2 := hcov _ h3 _ h4 _ h12 ht2
  have hc3 := hcov _ h4 _ h6 _ h12 ht3
  set K : Finset ℕ := {2 * g, 3 * g, 4 * g, 6 * g, 12 * g}
  by_contra hlt
  have hle1 : (C ∩ K).card ≤ 1 := by omega
  have huniq := Finset.card_le_one.1 hle1
  rcases hc1 with h | h | h
  · have hmem : 2 * g ∈ C ∩ K := Finset.mem_inter.2 ⟨h, by simp [K]⟩
    rcases hc2 with h' | h' | h'
    · have := huniq (2 * g) hmem (3 * g) (Finset.mem_inter.2 ⟨h', by simp [K]⟩); omega
    · have := huniq (2 * g) hmem (4 * g) (Finset.mem_inter.2 ⟨h', by simp [K]⟩); omega
    · have := huniq (2 * g) hmem (12 * g) (Finset.mem_inter.2 ⟨h', by simp [K]⟩); omega
  · have hmem : 3 * g ∈ C ∩ K := Finset.mem_inter.2 ⟨h, by simp [K]⟩
    rcases hc3 with h' | h' | h'
    · have := huniq (3 * g) hmem (4 * g) (Finset.mem_inter.2 ⟨h', by simp [K]⟩); omega
    · have := huniq (3 * g) hmem (6 * g) (Finset.mem_inter.2 ⟨h', by simp [K]⟩); omega
    · have := huniq (3 * g) hmem (12 * g) (Finset.mem_inter.2 ⟨h', by simp [K]⟩); omega
  · have hmem : 6 * g ∈ C ∩ K := Finset.mem_inter.2 ⟨h, by simp [K]⟩
    rcases hc2 with h' | h' | h'
    · have := huniq (6 * g) hmem (3 * g) (Finset.mem_inter.2 ⟨h', by simp [K]⟩); omega
    · have := huniq (6 * g) hmem (4 * g) (Finset.mem_inter.2 ⟨h', by simp [K]⟩); omega
    · have := huniq (6 * g) hmem (12 * g) (Finset.mem_inter.2 ⟨h', by simp [K]⟩); omega

/-- Any three valid triples `T₁, T₂, T₃` in `S` with empty common intersection force `≥ 2` omissions
    on their union! -/
lemma triple3_cover_ge_two {S C : Finset ℕ} (hcov : IsCoverOn S C)
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℕ}
    (ht₁ : IsTriple a₁ b₁ c₁) (ht₂ : IsTriple a₂ b₂ c₂) (ht₃ : IsTriple a₃ b₃ c₃)
    (hs₁ : a₁ ∈ S ∧ b₁ ∈ S ∧ c₁ ∈ S)
    (hs₂ : a₂ ∈ S ∧ b₂ ∈ S ∧ c₂ ∈ S)
    (hs₃ : a₃ ∈ S ∧ b₃ ∈ S ∧ c₃ ∈ S)
    (hempty : ({a₁, b₁, c₁} : Finset ℕ) ∩ ({a₂, b₂, c₂} : Finset ℕ) ∩ ({a₃, b₃, c₃} : Finset ℕ) = ∅) :
    2 ≤ (C ∩ (({a₁, b₁, c₁} : Finset ℕ) ∪ {a₂, b₂, c₂} ∪ {a₃, b₃, c₃})).card := by
  set T₁ : Finset ℕ := {a₁, b₁, c₁}
  set T₂ : Finset ℕ := {a₂, b₂, c₂}
  set T₃ : Finset ℕ := {a₃, b₃, c₃}
  have h1 : (C ∩ T₁).Nonempty := by
    rcases hcov a₁ hs₁.1 b₁ hs₁.2.1 c₁ hs₁.2.2 ht₁ with h | h | h
    · exact ⟨a₁, Finset.mem_inter.2 ⟨h, by simp [T₁]⟩⟩
    · exact ⟨b₁, Finset.mem_inter.2 ⟨h, by simp [T₁]⟩⟩
    · exact ⟨c₁, Finset.mem_inter.2 ⟨h, by simp [T₁]⟩⟩
  have h2 : (C ∩ T₂).Nonempty := by
    rcases hcov a₂ hs₂.1 b₂ hs₂.2.1 c₂ hs₂.2.2 ht₂ with h | h | h
    · exact ⟨a₂, Finset.mem_inter.2 ⟨h, by simp [T₂]⟩⟩
    · exact ⟨b₂, Finset.mem_inter.2 ⟨h, by simp [T₂]⟩⟩
    · exact ⟨c₂, Finset.mem_inter.2 ⟨h, by simp [T₂]⟩⟩
  have h3 : (C ∩ T₃).Nonempty := by
    rcases hcov a₃ hs₃.1 b₃ hs₃.2.1 c₃ hs₃.2.2 ht₃ with h | h | h
    · exact ⟨a₃, Finset.mem_inter.2 ⟨h, by simp [T₃]⟩⟩
    · exact ⟨b₃, Finset.mem_inter.2 ⟨h, by simp [T₃]⟩⟩
    · exact ⟨c₃, Finset.mem_inter.2 ⟨h, by simp [T₃]⟩⟩
  rcases h1 with ⟨x₁, hx₁⟩
  rcases h2 with ⟨x₂, hx₂⟩
  rcases h3 with ⟨x₃, hx₃⟩
  have hm₁ : x₁ ∈ C ∩ (T₁ ∪ T₂ ∪ T₃) := by
    rcases Finset.mem_inter.1 hx₁ with ⟨hc, ht⟩
    exact Finset.mem_inter.2 ⟨hc, Finset.mem_union_left _ (Finset.mem_union_left _ ht)⟩
  have hm₂ : x₂ ∈ C ∩ (T₁ ∪ T₂ ∪ T₃) := by
    rcases Finset.mem_inter.1 hx₂ with ⟨hc, ht⟩
    exact Finset.mem_inter.2 ⟨hc, Finset.mem_union_left _ (Finset.mem_union_right _ ht)⟩
  have hm₃ : x₃ ∈ C ∩ (T₁ ∪ T₂ ∪ T₃) := by
    rcases Finset.mem_inter.1 hx₃ with ⟨hc, ht⟩
    exact Finset.mem_inter.2 ⟨hc, Finset.mem_union_right _ ht⟩
  by_contra hlt
  have hle1 : (C ∩ (T₁ ∪ T₂ ∪ T₃)).card ≤ 1 := by omega
  have huniq := Finset.card_le_one.1 hle1
  have e12 : x₁ = x₂ := huniq x₁ hm₁ x₂ hm₂
  have e13 : x₁ = x₃ := huniq x₁ hm₁ x₃ hm₃
  have hin : x₁ ∈ T₁ ∩ T₂ ∩ T₃ := by
    rw [Finset.mem_inter, Finset.mem_inter]
    exact ⟨⟨(Finset.mem_inter.1 hx₁).2, e12 ▸ (Finset.mem_inter.1 hx₂).2⟩,
      e13 ▸ (Finset.mem_inter.1 hx₃).2⟩
  rw [hempty] at hin
  simp at hin

/-- Three-way triple branching soundness: if `(a, b, c)` is a valid triple in `S`, and removing each
    of `a, b, c` still requires `≥ k - 1` omissions, then `S` requires `≥ k` omissions! -/
lemma branch3_cover_ge {S C : Finset ℕ} {a b c k : ℕ}
    (hcov : IsCoverOn S C) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ht : IsTriple a b c)
    (hA : ∀ C', IsCoverOn (S.erase a) C' → k - 1 ≤ C'.card)
    (hB : ∀ C', IsCoverOn (S.erase b) C' → k - 1 ≤ C'.card)
    (hC : ∀ C', IsCoverOn (S.erase c) C' → k - 1 ≤ C'.card) :
    k ≤ C.card := by
  have herase : ∀ x, x ∈ C → IsCoverOn (S.erase x) (C.erase x) := by
    intro x _ u hu v hv w hw ht'
    have hu' := Finset.mem_erase.1 hu
    have hv' := Finset.mem_erase.1 hv
    have hw' := Finset.mem_erase.1 hw
    rcases hcov u hu'.2 v hv'.2 w hw'.2 ht' with h | h | h
    · exact Or.inl (Finset.mem_erase.2 ⟨hu'.1, h⟩)
    · exact Or.inr (Or.inl (Finset.mem_erase.2 ⟨hv'.1, h⟩))
    · exact Or.inr (Or.inr (Finset.mem_erase.2 ⟨hw'.1, h⟩))
  rcases hcov a ha b hb c hc ht with h | h | h
  · have h1 := hA (C.erase a) (herase a h)
    have hcard := Finset.card_erase_of_mem h
    have hpos : 1 ≤ C.card := Finset.card_pos.2 ⟨a, h⟩
    omega
  · have h1 := hB (C.erase b) (herase b h)
    have hcard := Finset.card_erase_of_mem h
    have hpos : 1 ≤ C.card := Finset.card_pos.2 ⟨b, h⟩
    omega
  · have h1 := hC (C.erase c) (herase c h)
    have hcard := Finset.card_erase_of_mem h
    have hpos : 1 ≤ C.card := Finset.card_pos.2 ⟨c, h⟩
    omega

end PackingLemmas

end Erdos302

end
