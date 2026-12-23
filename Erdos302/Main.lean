module

public import Erdos302.Exterior
public import Erdos302.ExtData
public import Erdos302.Levels.Jumps
public import Erdos302.Levels.L00
public import Erdos302.Levels.L01
public import Erdos302.Levels.L02
public import Erdos302.Levels.L03
public import Erdos302.Levels.L04
public import Erdos302.Levels.L05
public import Erdos302.Levels.L06
public import Erdos302.Levels.L07
public import Erdos302.Levels.L08
public import Erdos302.Levels.L09
public import Erdos302.Levels.L10
public import Erdos302.Levels.L11
public import Erdos302.Levels.L12
public import Erdos302.Levels.L13
public import Erdos302.Levels.L14
public import Erdos302.Levels.L15
public import Erdos302.Levels.L16
public import Erdos302.Levels.L17
public import Erdos302.Levels.L18
public import Erdos302.Levels.L19
public import Erdos302.Levels.L20
public import Erdos302.Levels.L21
public import Erdos302.Levels.L22
public import Erdos302.Levels.L23
public import Erdos302.Levels.L24
public import Erdos302.Levels.L25
public import Erdos302.Levels.L26
public import Erdos302.Levels.L27
public import Erdos302.Levels.L28

@[expose] public section

open Filter Finset
open scoped Topology

namespace Erdos302

/-!
# Erdős Problem #302: Pure-Kernel Lean 4 Asymptotic Upper Bound `0.8429742`

Chains the 29 smooth-block priority-recurrence levels (`p ≤ 109`) with 1,432 disjoint exterior
windows (`Q_ext` primes `≤ 509`), proving in 100% pure-kernel Lean 4 (zero `sorry`, zero
`native_decide`, standard axioms only):

- `Erdos302.upper_0_8429742`: `f(N) ≤ (0.8429742 + ε) N` eventually
- `Erdos302.limsup_le_0_8429742`: `limsup f(N)/N ≤ 0.8429742`
- `Erdos302.upper_0_842975`: `f(N) ≤ (0.842975 + ε) N` eventually
- `Erdos302.upper_0_8461739827964010_corollary`: Formal Conjectures / KitaKen1 bound as corollary
- `Erdos302.upper_nine_tenths_corollary`: van Doorn's `9/10` bound as corollary
-/

section RationalDensityHelper

open Erdos302.Levels

def cdNum : List ℕ → ℕ
  | [] => 1
  | p :: ps => (p - 1) * cdNum ps

def cdDen : List ℕ → ℕ
  | [] => 1
  | p :: ps => p * cdDen ps

lemma cdDen_pos : ∀ (ps : List ℕ), (∀ p ∈ ps, 0 < p) → 0 < cdDen ps
  | [], _ => Nat.one_pos
  | p :: ps, h => Nat.mul_pos (h p (by simp)) (cdDen_pos ps (fun q hq => h q (by simp [hq])))

lemma coprimeDensity_eq_div : ∀ (ps : List ℕ), ps.Nodup → (∀ p ∈ ps, 0 < p) →
    coprimeDensity ps.toFinset = (cdNum ps : ℝ) / (cdDen ps : ℝ)
  | [], _, _ => by simp [coprimeDensity, cdNum, cdDen]
  | p :: ps, hnd, hpos => by
    rcases List.nodup_cons.1 hnd with ⟨hpnot, hnd'⟩
    have hp_pos : 0 < p := hpos p (by simp)
    have hps_pos : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (by simp [hq])
    have hpF : p ∉ ps.toFinset := by simpa using hpnot
    unfold coprimeDensity
    rw [List.toFinset_cons, Finset.prod_insert hpF]
    change (1 - (1 : ℝ) / p) * coprimeDensity ps.toFinset = _
    rw [coprimeDensity_eq_div ps hnd' hps_pos]
    simp only [cdNum, cdDen]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have h1 : (1 : ℝ) - 1 / (p : ℝ) = ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hp_pos.ne'), Nat.cast_one]
      field_simp
    rw [h1, Nat.cast_mul, Nat.cast_mul]
    ring

lemma coprimeDensity_term_eq {ps Q : List ℕ} {mass K : ℕ}
    (hnd : ps.Nodup) (hpos : ∀ p ∈ ps, 0 < p) (hQpos : 0 < cdDen Q) (hK : 0 < K)
    (hdvd : cdDen ps * (cdDen Q / cdDen ps) = cdDen Q) :
    coprimeDensity ps.toFinset * ((mass : ℝ) / (K : ℝ)) =
      ((cdNum ps * (cdDen Q / cdDen ps) * mass : ℕ) : ℝ) / ((K * cdDen Q : ℕ) : ℝ) := by
  rw [coprimeDensity_eq_div ps hnd hpos]
  have hd_pos : 0 < cdDen ps := cdDen_pos ps hpos
  have hdR : (cdDen ps : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hQR : (cdDen Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
  have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hmulR : (cdDen ps : ℝ) * ((cdDen Q / cdDen ps : ℕ) : ℝ) = (cdDen Q : ℝ) := by
    exact_mod_cast hdvd
  push_cast
  field_simp
  rw [← hmulR]
  ring

def Q_all : List ℕ := ps_29 ++ Q_extra

def termScaled (ps : List ℕ) (mass : ℕ) : ℕ :=
  cdNum ps * (cdDen Q_all / cdDen ps) * mass

/-- Inductive accumulator bundling a verified `LevelState` and its scaled integer omission density. -/
structure ChainAcc (ps : List ℕ) (X : ℕ) (jumps : List (ℕ × ℕ)) (S : ℕ) where
  st : LevelState
  hps : st.ps = ps
  hX : st.X = X
  hj : st.jumps = jumps
  D : ℝ
  hTendsto : Tendsto (fun N : ℕ => (∑ q ∈ RoughSet st.ps.toFinset N, (st.L (N / q) : ℝ)) / (N : ℝ))
               atTop (𝓝 D)
  hBound : (S : ℝ) / ((K_SC * cdDen Q_all : ℕ) : ℝ) ≤ D

noncomputable def chainAcc_init : ChainAcc ps_0 X_init jumps_0 0 where
  st := levelState_zero X_init (by norm_num [X_init])
  hps := rfl
  hX := rfl
  hj := rfl
  D := 0
  hTendsto := by
    have h0 : (fun N : ℕ => (∑ q ∈ RoughSet (levelState_zero X_init (by norm_num [X_init])).ps.toFinset N,
        ((levelState_zero X_init (by norm_num [X_init])).L (N / q) : ℝ)) / (N : ℝ)) = fun _ => (0 : ℝ) := by
      ext N; simp [levelState_zero]
    rw [h0]
    exact tendsto_const_nhds
  hBound := by simp

lemma Q_all_primes : ∀ q ∈ Q_all, q.Prime :=
  all_prime_of_isPrimeBool (by decide)

lemma Q_all_pos : ∀ q ∈ Q_all, 0 < q := fun q hq => (Q_all_primes q hq).pos

lemma Q_all_den_pos : 0 < cdDen Q_all := cdDen_pos Q_all Q_all_pos

lemma K_SC_pos : 0 < K_SC := by norm_num [K_SC]

noncomputable def chainAcc_step
    {psPrev : List ℕ} {XPrev : ℕ} {jPrev : List (ℕ × ℕ)} {SPrev : ℕ}
    (acc : ChainAcc psPrev XPrev jPrev SPrev)
    {p XCur d mass : ℕ} {jCur inactPrev inactCur : List (ℕ × ℕ)} {usePrev : Bool}
    {certs : List (ℕ × CertNode)}
    (hp : isPrimeBool p = true)
    (hp_not : !(listMemBool psPrev p) = true)
    (hX_le : XCur ≤ XPrev)
    (hXd : XCur < 4 ^ d)
    (hXpd : XPrev < 4 ^ d)
    (hchk : checkLevel psPrev p XPrev XCur d K_SC jPrev jCur inactPrev inactCur usePrev certs = some mass)
    (hdvd : cdDen psPrev * (cdDen Q_all / cdDen psPrev) = cdDen Q_all) :
    ChainAcc (p :: psPrev) XCur jCur (SPrev + termScaled psPrev mass) := by
  have hp_not_mem : p ∉ acc.st.ps := by
    rw [acc.hps]
    intro hmem
    have : listMemBool psPrev p = true := listMemBool_iff.2 hmem
    rw [this] at hp_not
    simp at hp_not
  have hchk' : checkLevel acc.st.ps p acc.st.X XCur d K_SC acc.st.jumps jCur
      inactPrev inactCur usePrev certs = some mass := by
    rw [acc.hps, acc.hX, acc.hj]
    exact hchk
  have hstep := levelState_step acc.st (isPrimeBool_sound hp) hp_not_mem
    (acc.hX.symm ▸ hX_le) hXd (acc.hX.symm ▸ hXpd) K_SC_pos hchk'
  let cur := Classical.choose hstep
  have h1 := Classical.choose_spec hstep
  let Δ := Classical.choose h1
  have h2 := Classical.choose_spec h1
  let mReal := Classical.choose h2
  rcases Classical.choose_spec h2 with ⟨hcur_ps, hcur_X, hcur_j, htel, hlim, hmass⟩
  refine {
    st := cur
    hps := hcur_ps.trans (congrArg (p :: ·) acc.hps)
    hX := hcur_X
    hj := hcur_j
    D := acc.D + mReal
    hTendsto := ?_
    hBound := ?_
  }
  · refine (acc.hTendsto.add hlim).congr fun N => ?_
    have htelR :
        (∑ q ∈ RoughSet cur.ps.toFinset N, (cur.L (N / q) : ℝ)) =
          (∑ r ∈ RoughSet acc.st.ps.toFinset N, (acc.st.L (N / r) : ℝ)) +
          (∑ r ∈ RoughSet acc.st.ps.toFinset N, (Δ (N / r) : ℝ)) := by
      have h := congrArg (Nat.cast (R := ℝ)) (htel N)
      push_cast at h
      exact h
    rw [htelR, add_div]
  · have hterm_eq : coprimeDensity acc.st.ps.toFinset * ((mass : ℝ) / (K_SC : ℝ)) =
        ((termScaled psPrev mass : ℕ) : ℝ) / ((K_SC * cdDen Q_all : ℕ) : ℝ) := by
      have hnd : psPrev.Nodup := acc.hps ▸ acc.st.hNodup
      have hpos : ∀ q ∈ psPrev, 0 < q := fun q hq => (acc.st.hPrimes q (acc.hps.symm ▸ hq)).pos
      rw [acc.hps]
      exact coprimeDensity_term_eq hnd hpos Q_all_den_pos K_SC_pos hdvd
    rw [Nat.cast_add, add_div]
    exact add_le_add acc.hBound (hterm_eq ▸ hmass)

end RationalDensityHelper

section FullChain

open Erdos302.Levels

def S_0 : ℕ := 0
def S_1 : ℕ := S_0 + termScaled ps_0 mass_1
def S_2 : ℕ := S_1 + termScaled ps_1 mass_2
def S_3 : ℕ := S_2 + termScaled ps_2 mass_3
def S_4 : ℕ := S_3 + termScaled ps_3 mass_4
def S_5 : ℕ := S_4 + termScaled ps_4 mass_5
def S_6 : ℕ := S_5 + termScaled ps_5 mass_6
def S_7 : ℕ := S_6 + termScaled ps_6 mass_7
def S_8 : ℕ := S_7 + termScaled ps_7 mass_8
def S_9 : ℕ := S_8 + termScaled ps_8 mass_9
def S_10 : ℕ := S_9 + termScaled ps_9 mass_10
def S_11 : ℕ := S_10 + termScaled ps_10 mass_11
def S_12 : ℕ := S_11 + termScaled ps_11 mass_12
def S_13 : ℕ := S_12 + termScaled ps_12 mass_13
def S_14 : ℕ := S_13 + termScaled ps_13 mass_14
def S_15 : ℕ := S_14 + termScaled ps_14 mass_15
def S_16 : ℕ := S_15 + termScaled ps_15 mass_16
def S_17 : ℕ := S_16 + termScaled ps_16 mass_17
def S_18 : ℕ := S_17 + termScaled ps_17 mass_18
def S_19 : ℕ := S_18 + termScaled ps_18 mass_19
def S_20 : ℕ := S_19 + termScaled ps_19 mass_20
def S_21 : ℕ := S_20 + termScaled ps_20 mass_21
def S_22 : ℕ := S_21 + termScaled ps_21 mass_22
def S_23 : ℕ := S_22 + termScaled ps_22 mass_23
def S_24 : ℕ := S_23 + termScaled ps_23 mass_24
def S_25 : ℕ := S_24 + termScaled ps_24 mass_25
def S_26 : ℕ := S_25 + termScaled ps_25 mass_26
def S_27 : ℕ := S_26 + termScaled ps_26 mass_27
def S_28 : ℕ := S_27 + termScaled ps_27 mass_28
def S_29 : ℕ := S_28 + termScaled ps_28 mass_29

noncomputable def acc_1 : ChainAcc ps_1 X_1 jumps_1 S_1 := chainAcc_step chainAcc_init (by decide) (by decide) (by norm_num [X_1, X_init]) (by norm_num [X_1]) (by norm_num [X_init]) L00.check_ok (by decide)
noncomputable def acc_2 : ChainAcc ps_2 X_2 jumps_2 S_2 := chainAcc_step acc_1 (by decide) (by decide) (by norm_num [X_2, X_1]) (by norm_num [X_2]) (by norm_num [X_1]) L01.check_ok (by decide)
noncomputable def acc_3 : ChainAcc ps_3 X_3 jumps_3 S_3 := chainAcc_step acc_2 (by decide) (by decide) (by norm_num [X_3, X_2]) (by norm_num [X_3]) (by norm_num [X_2]) L02.check_ok (by decide)
noncomputable def acc_4 : ChainAcc ps_4 X_4 jumps_4 S_4 := chainAcc_step acc_3 (by decide) (by decide) (by norm_num [X_4, X_3]) (by norm_num [X_4]) (by norm_num [X_3]) L03.check_ok (by decide)
noncomputable def acc_5 : ChainAcc ps_5 X_5 jumps_5 S_5 := chainAcc_step acc_4 (by decide) (by decide) (by norm_num [X_5, X_4]) (by norm_num [X_5]) (by norm_num [X_4]) L04.check_ok (by decide)
noncomputable def acc_6 : ChainAcc ps_6 X_6 jumps_6 S_6 := chainAcc_step acc_5 (by decide) (by decide) (by norm_num [X_6, X_5]) (by norm_num [X_6]) (by norm_num [X_5]) L05.check_ok (by decide)
noncomputable def acc_7 : ChainAcc ps_7 X_7 jumps_7 S_7 := chainAcc_step acc_6 (by decide) (by decide) (by norm_num [X_7, X_6]) (by norm_num [X_7]) (by norm_num [X_6]) L06.check_ok (by decide)
noncomputable def acc_8 : ChainAcc ps_8 X_8 jumps_8 S_8 := chainAcc_step acc_7 (by decide) (by decide) (by norm_num [X_8, X_7]) (by norm_num [X_8]) (by norm_num [X_7]) L07.check_ok (by decide)
noncomputable def acc_9 : ChainAcc ps_9 X_9 jumps_9 S_9 := chainAcc_step acc_8 (by decide) (by decide) (by norm_num [X_9, X_8]) (by norm_num [X_9]) (by norm_num [X_8]) L08.check_ok (by decide)
noncomputable def acc_10 : ChainAcc ps_10 X_10 jumps_10 S_10 := chainAcc_step acc_9 (by decide) (by decide) (by norm_num [X_10, X_9]) (by norm_num [X_10]) (by norm_num [X_9]) L09.check_ok (by decide)
noncomputable def acc_11 : ChainAcc ps_11 X_11 jumps_11 S_11 := chainAcc_step acc_10 (by decide) (by decide) (by norm_num [X_11, X_10]) (by norm_num [X_11]) (by norm_num [X_10]) L10.check_ok (by decide)
noncomputable def acc_12 : ChainAcc ps_12 X_12 jumps_12 S_12 := chainAcc_step acc_11 (by decide) (by decide) (by norm_num [X_12, X_11]) (by norm_num [X_12]) (by norm_num [X_11]) L11.check_ok (by decide)
noncomputable def acc_13 : ChainAcc ps_13 X_13 jumps_13 S_13 := chainAcc_step acc_12 (by decide) (by decide) (by norm_num [X_13, X_12]) (by norm_num [X_13]) (by norm_num [X_12]) L12.check_ok (by decide)
noncomputable def acc_14 : ChainAcc ps_14 X_14 jumps_14 S_14 := chainAcc_step acc_13 (by decide) (by decide) (by norm_num [X_14, X_13]) (by norm_num [X_14]) (by norm_num [X_13]) L13.check_ok (by decide)
noncomputable def acc_15 : ChainAcc ps_15 X_15 jumps_15 S_15 := chainAcc_step acc_14 (by decide) (by decide) (by norm_num [X_15, X_14]) (by norm_num [X_15]) (by norm_num [X_14]) L14.check_ok (by decide)
noncomputable def acc_16 : ChainAcc ps_16 X_16 jumps_16 S_16 := chainAcc_step acc_15 (by decide) (by decide) (by norm_num [X_16, X_15]) (by norm_num [X_16]) (by norm_num [X_15]) L15.check_ok (by decide)
noncomputable def acc_17 : ChainAcc ps_17 X_17 jumps_17 S_17 := chainAcc_step acc_16 (by decide) (by decide) (by norm_num [X_17, X_16]) (by norm_num [X_17]) (by norm_num [X_16]) L16.check_ok (by decide)
noncomputable def acc_18 : ChainAcc ps_18 X_18 jumps_18 S_18 := chainAcc_step acc_17 (by decide) (by decide) (by norm_num [X_18, X_17]) (by norm_num [X_18]) (by norm_num [X_17]) L17.check_ok (by decide)
noncomputable def acc_19 : ChainAcc ps_19 X_19 jumps_19 S_19 := chainAcc_step acc_18 (by decide) (by decide) (by norm_num [X_19, X_18]) (by norm_num [X_19]) (by norm_num [X_18]) L18.check_ok (by decide)
noncomputable def acc_20 : ChainAcc ps_20 X_20 jumps_20 S_20 := chainAcc_step acc_19 (by decide) (by decide) (by norm_num [X_20, X_19]) (by norm_num [X_20]) (by norm_num [X_19]) L19.check_ok (by decide)
noncomputable def acc_21 : ChainAcc ps_21 X_21 jumps_21 S_21 := chainAcc_step acc_20 (by decide) (by decide) (by norm_num [X_21, X_20]) (by norm_num [X_21]) (by norm_num [X_20]) L20.check_ok (by decide)
noncomputable def acc_22 : ChainAcc ps_22 X_22 jumps_22 S_22 := chainAcc_step acc_21 (by decide) (by decide) (by norm_num [X_22, X_21]) (by norm_num [X_22]) (by norm_num [X_21]) L21.check_ok (by decide)
noncomputable def acc_23 : ChainAcc ps_23 X_23 jumps_23 S_23 := chainAcc_step acc_22 (by decide) (by decide) (by norm_num [X_23, X_22]) (by norm_num [X_23]) (by norm_num [X_22]) L22.check_ok (by decide)
noncomputable def acc_24 : ChainAcc ps_24 X_24 jumps_24 S_24 := chainAcc_step acc_23 (by decide) (by decide) (by norm_num [X_24, X_23]) (by norm_num [X_24]) (by norm_num [X_23]) L23.check_ok (by decide)
noncomputable def acc_25 : ChainAcc ps_25 X_25 jumps_25 S_25 := chainAcc_step acc_24 (by decide) (by decide) (by norm_num [X_25, X_24]) (by norm_num [X_25]) (by norm_num [X_24]) L24.check_ok (by decide)
noncomputable def acc_26 : ChainAcc ps_26 X_26 jumps_26 S_26 := chainAcc_step acc_25 (by decide) (by decide) (by norm_num [X_26, X_25]) (by norm_num [X_26]) (by norm_num [X_25]) L25.check_ok (by decide)
noncomputable def acc_27 : ChainAcc ps_27 X_27 jumps_27 S_27 := chainAcc_step acc_26 (by decide) (by decide) (by norm_num [X_27, X_26]) (by norm_num [X_27]) (by norm_num [X_26]) L26.check_ok (by decide)
noncomputable def acc_28 : ChainAcc ps_28 X_28 jumps_28 S_28 := chainAcc_step acc_27 (by decide) (by decide) (by norm_num [X_28, X_27]) (by norm_num [X_28]) (by norm_num [X_27]) L27.check_ok (by decide)
noncomputable def acc_29 : ChainAcc ps_29 X_29 jumps_29 S_29 := chainAcc_step acc_28 (by decide) (by decide) (by norm_num [X_29, X_28]) (by norm_num [X_29]) (by norm_num [X_28]) L28.check_ok (by decide)

def totalInteriorScaled : ℕ := S_29

def totalCombinedScaled : ℕ :=
  totalInteriorScaled + cdNum Q_all * ExtData.extMass

lemma combined_omission_ge :
    1570258 * (K_SC * cdDen Q_all) ≤ 10000000 * totalCombinedScaled := by
  decide

lemma combined_master_bound (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((8429742 : ℝ) / 10000000 + ε) * N) ∧
    Filter.limsup (fun N : ℕ => (f N : ℝ) / (N : ℝ)) atTop ≤ (8429742 : ℝ) / 10000000 := by
  have hP29_prime : ∀ p ∈ ps_29, p.Prime := all_prime_of_isPrimeBool (by decide)
  have hQex_prime : ∀ q ∈ Q_extra, q.Prime := all_prime_of_isPrimeBool (by decide)
  have hDisjPQ : Disjoint ps_29.toFinset Q_extra.toFinset := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hchk : Q_extra.all (fun x => !(listMemBool ps_29 x)) = true := by decide
    have h1 := List.all_eq_true.1 hchk q (List.mem_toFinset.1 hq2)
    have h2 : listMemBool ps_29 q = true := listMemBool_iff.2 (List.mem_toFinset.1 hq1)
    rw [h2] at h1
    simp at h1
  have hps29 : acc_29.st.ps = ps_29 := acc_29.hps
  have hL29 : ∀ x C, IsCoverOn (SmoothSet ps_29.toFinset x) C → acc_29.st.L x ≤ C.card := by
    have h := acc_29.st.hCover
    rwa [hps29] at h
  obtain ⟨extF, extLim, hcomb_fin, hext_lim, hext_mass⟩ :=
    combined_interior_exterior_bound hP29_prime hQex_prime hDisjPQ acc_29.st.L hL29 K_SC_pos
      ExtData.ext_check_ok
  let g : ℕ → ℝ := fun N =>
    (∑ q ∈ RoughSet ps_29.toFinset N, (acc_29.st.L (N / q) : ℝ)) + (extF N : ℝ)
  have hg_lim : Tendsto (fun N : ℕ => g N / (N : ℝ)) atTop (𝓝 (acc_29.D + extLim)) := by
    have h1 : Tendsto (fun N : ℕ => (∑ q ∈ RoughSet ps_29.toFinset N, (acc_29.st.L (N / q) : ℝ)) / (N : ℝ))
        atTop (𝓝 acc_29.D) := by
      have h := acc_29.hTendsto
      rwa [hps29] at h
    refine (h1.add hext_lim).congr fun N => ?_
    simp [g, add_div]
  have hg_le : ∀ N, ∀ A ⊆ Finset.Icc 1 N, NoUnitFractionTriple A →
      g N ≤ ((Finset.Icc 1 N \ A).card : ℝ) := by
    intro N A hA hno
    dsimp [g]
    have h : ((∑ q ∈ RoughSet ps_29.toFinset N, acc_29.st.L (N / q) + extF N : ℕ) : ℝ) ≤
        ((Finset.Icc 1 N \ A).card : ℝ) := by
      exact_mod_cast hcomb_fin N A hA hno
    push_cast at h
    exact h
  have hQall_nd : Q_all.Nodup := by decide
  have hQall_fin : ps_29.toFinset ∪ Q_extra.toFinset = Q_all.toFinset := by
    simp [Q_all, List.toFinset_append]
  have hext_eq : coprimeDensity (ps_29.toFinset ∪ Q_extra.toFinset) * ((ExtData.extMass : ℝ) / (K_SC : ℝ)) =
      ((cdNum Q_all * ExtData.extMass : ℕ) : ℝ) / ((K_SC * cdDen Q_all : ℕ) : ℝ) := by
    rw [hQall_fin, coprimeDensity_eq_div Q_all hQall_nd Q_all_pos]
    push_cast
    ring
  have hD_ge : (totalCombinedScaled : ℝ) / ((K_SC * cdDen Q_all : ℕ) : ℝ) ≤ acc_29.D + extLim := by
    unfold totalCombinedScaled
    rw [Nat.cast_add, add_div]
    exact add_le_add acc_29.hBound (hext_eq ▸ hext_mass)
  have hden_pos : (0 : ℝ) < ((K_SC * cdDen Q_all : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos K_SC_pos Q_all_den_pos
  have hrat_ge : (1570258 : ℝ) / 10000000 ≤ (totalCombinedScaled : ℝ) / ((K_SC * cdDen Q_all : ℕ) : ℝ) := by
    have hcast : (1570258 : ℝ) * ((K_SC * cdDen Q_all : ℕ) : ℝ) ≤
        10000000 * (totalCombinedScaled : ℝ) := by
      exact_mod_cast combined_omission_ge
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10000000) hden_pos]
    linarith
  have hDC : 1 - (acc_29.D + extLim) ≤ (8429742 : ℝ) / 10000000 := by
    linarith
  exact upper_bound_of_omission_limit f hf g (acc_29.D + extLim) ((8429742 : ℝ) / 10000000)
    hg_lim hg_le hDC

end FullChain

/-- Main quantitative frontier theorem: `f(N) ≤ (0.8429742 + ε) N` eventually. -/
theorem upper_0_8429742_thm (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((8429742 : ℝ) / 10000000 + ε) * N :=
  (combined_master_bound f hf).1 ε hε

/-- Main quantitative frontier theorem in `Filter.limsup` form: `limsup f(N)/N ≤ 0.8429742`. -/
theorem limsup_le_0_8429742_thm (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    Filter.limsup (fun N : ℕ => (f N : ℝ) / (N : ℝ)) atTop ≤ (8429742 : ℝ) / 10000000 :=
  (combined_master_bound f hf).2

/-- Clean 6-decimal corollary: `f(N) ≤ (0.842975 + ε) N` eventually. -/
theorem upper_0_842975_thm (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((842975 : ℝ) / 1000000 + ε) * N := by
  filter_upwards [upper_0_8429742_thm f hf ε hε] with N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- Corollary recovering Formal Conjectures / KitaKen1's `0.8461739827964010` bound verbatim. -/
theorem erdos_302.variants.upper_0_8461739827964010_thm (f : ℕ → ℕ)
    (hf : ∀ N, IsMaxNoTripleCard N (f N)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((8461739827964010 : ℝ) / 10000000000000000 + ε) * N := by
  filter_upwards [upper_0_8429742_thm f hf ε hε] with N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- Corollary recovering van Doorn's `9/10` bound verbatim. -/
theorem erdos_302.variants.upper_nine_tenths_thm (f : ℕ → ℕ)
    (hf : ∀ N, IsMaxNoTripleCard N (f N)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((9 : ℝ) / 10 + ε) * N := by
  filter_upwards [upper_0_8429742_thm f hf ε hε] with N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

end Erdos302

end
