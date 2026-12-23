module

public import Erdos302.Defs

@[expose] public section

open Filter Finset
open scoped Topology

namespace Erdos302

/-- Coprime density `∏_{p ∈ Q} (1 - 1 / p)`. -/
noncomputable def coprimeDensity (Q : Finset ℕ) : ℝ :=
  ∏ p ∈ Q, (1 - (1 : ℝ) / p)

lemma roughSet_subset_mono {Q : Finset ℕ} {x y : ℕ} (hxy : x ≤ y) :
    RoughSet Q x ⊆ RoughSet Q y := by
  intro n hn
  rw [mem_roughSet] at hn ⊢
  exact ⟨hn.1, hn.2.1.trans hxy, hn.2.2⟩

/-- Every `n ∈ RoughSet Q x` is either in `RoughSet (insert p Q) x` or is `p * m` with
    `m ∈ RoughSet Q (x / p)`. -/
lemma roughSet_partition_sum {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {p : ℕ} (hp : p.Prime) (hpQ : p ∉ Q) (x : ℕ) (g : ℕ → ℕ) :
    ∑ r ∈ RoughSet Q x, g r =
      (∑ r ∈ RoughSet (insert p Q) x, g r) +
      (∑ m ∈ RoughSet Q (x / p), g (p * m)) := by
  have hpart :
      ∑ r ∈ RoughSet Q x, g r =
        (∑ r ∈ (RoughSet Q x).filter (fun r => ¬ p ∣ r), g r) +
        (∑ r ∈ (RoughSet Q x).filter (fun r => p ∣ r), g r) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (RoughSet Q x) (fun r => p ∣ r) g).symm
  rw [hpart]
  congr 1
  · congr 1
    ext r
    simp only [Finset.mem_filter, mem_roughSet, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hnp⟩
      refine ⟨h1, h2, ?_⟩
      rintro q (rfl | hq)
      · exact hnp
      · exact h3 q hq
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, fun q hq => h3 q (Or.inr hq)⟩, h3 p (Or.inl rfl)⟩
  · symm
    refine Finset.sum_nbij (fun m => p * m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [mem_roughSet] at hm
      rw [Finset.mem_filter, mem_roughSet]
      refine ⟨⟨?_, ?_, ?_⟩, dvd_mul_right p m⟩
      · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_pos hp.pos (by omega)).ne'
      · exact (Nat.mul_le_mul_left p hm.2.1).trans (Nat.mul_div_le x p)
      · intro q hq hqdvd
        have hqp := hQ q hq
        rcases hqp.dvd_mul.1 hqdvd with hqp' | hqm
        · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).1 hqp'
          exact hpQ (heq ▸ hq)
        · exact hm.2.2 q hq hqm
    · intro m₁ _ m₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_filter, mem_roughSet] at hr
      rcases hr with ⟨⟨h1, h2, h3⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ?_, rfl⟩
      rw [Finset.mem_coe, mem_roughSet]
      refine ⟨?_, ?_, ?_⟩
      · by_contra hm0
        have : m = 0 := by omega
        subst this
        omega
      · exact (Nat.le_div_iff_mul_le hp.pos).2 (by simpa [mul_comm] using h2)
      · intro q hq hqm
        exact h3 q hq (dvd_mul_of_dvd_right hqm p)
    · intro _ _; rfl

lemma roughSet_card_insert {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {p : ℕ} (hp : p.Prime) (hpQ : p ∉ Q) (x : ℕ) :
    (RoughSet Q x).card = (RoughSet (insert p Q) x).card + (RoughSet Q (x / p)).card := by
  have h := roughSet_partition_sum hQ hp hpQ x (fun _ => 1)
  simpa using h

/-- Exact one-step telescoping identity for the priority recurrence (strong induction on `N`). -/
theorem step_telescope {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {p : ℕ} (hp : p.Prime) (hpQ : p ∉ Q)
    (L_prev L_cur Δ : ℕ → ℕ)
    (hrec : ∀ n, L_cur n = L_prev n + L_cur (n / p) + Δ n)
    (h0_cur : L_cur 0 = 0) :
    ∀ N : ℕ,
      ∑ q ∈ RoughSet (insert p Q) N, L_cur (N / q) =
        ∑ r ∈ RoughSet Q N, (L_prev (N / r) + Δ (N / r)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp [RoughSet]
    · rw [roughSet_partition_sum hQ hp hpQ N (fun r => L_prev (N / r) + Δ (N / r))]
      have hdiv_lt : N / p < N := Nat.div_lt_self hNpos hp.one_lt
      have hih := ih (N / p) hdiv_lt
      have hshift :
          ∑ m ∈ RoughSet Q (N / p), (L_prev (N / (p * m)) + Δ (N / (p * m))) =
            ∑ m ∈ RoughSet Q (N / p), (L_prev ((N / p) / m) + Δ ((N / p) / m)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Nat.div_div_eq_div_mul]
      rw [hshift, ← hih]
      have hsub : RoughSet (insert p Q) (N / p) ⊆ RoughSet (insert p Q) N :=
        roughSet_subset_mono (Nat.div_le_self N p)
      have hext :
          ∑ q ∈ RoughSet (insert p Q) (N / p), L_cur ((N / p) / q) =
            ∑ q ∈ RoughSet (insert p Q) N, L_cur ((N / q) / p) := by
        have h1 :
            ∑ q ∈ RoughSet (insert p Q) (N / p), L_cur ((N / p) / q) =
              ∑ q ∈ RoughSet (insert p Q) (N / p), L_cur ((N / q) / p) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
        rw [h1]
        refine Finset.sum_subset hsub ?_
        intro q hq hqnot
        rw [mem_roughSet] at hq hqnot
        have hqgt : N / p < q := by
          by_contra hle
          exact hqnot ⟨hq.1, Nat.le_of_not_gt hle, hq.2.2⟩
        have hzero : (N / q) / p = 0 := by
          rw [Nat.div_div_eq_div_mul]
          apply Nat.div_eq_of_lt
          have h1 : N < (N / p + 1) * p := by
            have := Nat.div_add_mod N p
            have := Nat.mod_lt N hp.pos
            nlinarith
          have h2 : (N / p + 1) * p ≤ q * p := Nat.mul_le_mul_right p hqgt
          omega
        rw [hzero, h0_cur]
      rw [hext, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hrec (N / q)]
      omega

lemma tendsto_nat_div_const_atTop {a : ℕ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => N / a) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨a * b, fun N hN => (Nat.le_div_iff_mul_le ha).2 (by simpa [mul_comm] using hN)⟩

lemma tendsto_nat_div_cast_div (a : ℕ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => ((N / a : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 ((1 : ℝ) / (a : ℝ))) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / a - (1 : ℝ) / N) atTop (𝓝 ((1 : ℝ) / a)) := by
    have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hle : (N : ℝ) - a ≤ (a : ℝ) * ((N / a : ℕ) : ℝ) := by
      have hnat : N ≤ a * (N / a) + a := by
        have hdm := Nat.div_add_mod N a
        have hmod := Nat.mod_lt N ha
        omega
      have hcast : (N : ℝ) ≤ (a : ℝ) * ((N / a : ℕ) : ℝ) + a := by exact_mod_cast hnat
      linarith
    have hdiv : (N : ℝ) / a - 1 ≤ ((N / a : ℕ) : ℝ) := by
      have := (div_le_iff₀ haR).2 (by linarith : (N : ℝ) - a ≤ ((N / a : ℕ) : ℝ) * a)
      linarith [show ((N : ℝ) - a) / a = (N : ℝ) / a - 1 by field_simp]
    calc
      (1 : ℝ) / a - 1 / N = ((N : ℝ) / a - 1) / N := by field_simp
      _ ≤ ((N / a : ℕ) : ℝ) / N := div_le_div_of_nonneg_right hdiv hNR.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hle : ((N / a : ℕ) : ℝ) * a ≤ (N : ℝ) := by
      exact_mod_cast (by simpa [mul_comm] using Nat.mul_div_le N a)
    have hdiv : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a := (le_div_iff₀ haR).2 hle
    calc
      ((N / a : ℕ) : ℝ) / N ≤ ((N : ℝ) / a) / N := div_le_div_of_nonneg_right hdiv hNR.le
      _ = 1 / a := by field_simp

/-- Asymptotic density of `Q`-rough integers in `[1, N]` equals `∏_{p ∈ Q} (1 - 1 / p)`. -/
theorem tendsto_roughCount_div (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    Tendsto (fun N : ℕ => ((RoughSet Q N).card : ℝ) / (N : ℝ)) atTop (𝓝 (coprimeDensity Q)) := by
  induction Q using Finset.induction_on with
  | empty =>
    have hconst : (fun N : ℕ => ((RoughSet ∅ N).card : ℝ) / (N : ℝ)) =ᶠ[atTop] fun _ => (1 : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hcard : (RoughSet ∅ N).card = N := by
        have : RoughSet ∅ N = Finset.Icc 1 N := by
          ext x; simp [RoughSet]
        rw [this, Nat.card_Icc]
        omega
      have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      simp [hcard, hNR]
    simpa [coprimeDensity] using (tendsto_const_nhds.congr' hconst.symm)
  | @insert p Q hpQ ih =>
    have hp : p.Prime := hQ p (Finset.mem_insert_self p Q)
    have hQ' : ∀ q ∈ Q, q.Prime := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    have hih := ih hQ'
    have hdiv_tend :
        Tendsto (fun N : ℕ => ((RoughSet Q (N / p)).card : ℝ) / (N : ℝ)) atTop
          (𝓝 (coprimeDensity Q * ((1 : ℝ) / p))) := by
      have h1 : Tendsto (fun N : ℕ => ((RoughSet Q (N / p)).card : ℝ) / ((N / p : ℕ) : ℝ))
          atTop (𝓝 (coprimeDensity Q)) :=
        hih.comp (tendsto_nat_div_const_atTop hp.pos)
      have h2 := tendsto_nat_div_cast_div p hp.pos
      have hmul := h1.mul h2
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop p] with N hN
      have hpos : 0 < N / p := Nat.div_pos hN hp.pos
      have hne : ((N / p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp
    have hsub := hih.sub hdiv_tend
    have htarget : coprimeDensity Q - coprimeDensity Q * ((1 : ℝ) / p) =
        coprimeDensity (insert p Q) := by
      unfold coprimeDensity
      rw [Finset.prod_insert hpQ]
      ring
    rw [htarget] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N _
    have hcard := roughSet_card_insert hQ' hp hpQ N
    have hcast : ((RoughSet Q N).card : ℝ) =
        ((RoughSet (insert p Q) N).card : ℝ) + ((RoughSet Q (N / p)).card : ℝ) := by
      exact_mod_cast hcard
    have hsub' : ((RoughSet Q N).card : ℝ) - ((RoughSet Q (N / p)).card : ℝ) =
        ((RoughSet (insert p Q) N).card : ℝ) := by linarith
    rw [← sub_div, hsub']

lemma tendsto_roughCount_div_scale (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) {a : ℕ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => ((RoughSet Q (N / a)).card : ℝ) / (N : ℝ)) atTop
      (𝓝 (coprimeDensity Q * ((1 : ℝ) / a))) := by
  have h1 := (tendsto_roughCount_div Q hQ).comp (tendsto_nat_div_const_atTop ha)
  have h2 := tendsto_nat_div_cast_div a ha
  refine (h1.mul h2).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop a] with N hN
  have hpos : 0 < N / a := Nat.div_pos hN ha
  have hne : ((N / a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  dsimp only [Function.comp_apply]
  rw [div_mul_div_cancel₀ hne]

/-- Exact fiber decomposition of `∑_{r ∈ RoughSet Q N} Δ (N / r)` for finitely supported `Δ`. -/
lemma rough_delta_sum_eq (Q : Finset ℕ) (X : ℕ) (Δ : ℕ → ℕ)
    (h0 : Δ 0 = 0) (hsupp : ∀ n > X, Δ n = 0) (N : ℕ) :
    (∑ r ∈ RoughSet Q N, (Δ (N / r) : ℝ)) =
      ∑ x ∈ Finset.Icc 1 X, (Δ x : ℝ) *
        (((RoughSet Q (N / x)).card : ℝ) - ((RoughSet Q (N / (x + 1))).card : ℝ)) := by
  have hnat :
      ∑ r ∈ RoughSet Q N, Δ (N / r) =
        ∑ x ∈ Finset.Icc 1 X, Δ x * ((RoughSet Q (N / x)).card - (RoughSet Q (N / (x + 1))).card) := by
    have hsplit :
        ∑ r ∈ RoughSet Q N, Δ (N / r) =
          ∑ r ∈ (RoughSet Q N).filter (fun r => N / r ∈ Finset.Icc 1 X), Δ (N / r) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro r hr hnot
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hnot
      have hbad := hnot hr
      by_cases h0' : N / r = 0
      · rw [h0', h0]
      · exact hsupp (N / r) (hbad (Nat.pos_of_ne_zero h0'))
    rw [hsplit]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (RoughSet Q N).filter (fun r => N / r ∈ Finset.Icc 1 X))
      (t := Finset.Icc 1 X)
      (g := fun r => N / r)
      (f := fun r => Δ (N / r))
      (fun r hr => (Finset.mem_filter.1 hr).2)
    rw [← hfib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx1 : 1 ≤ x := (Finset.mem_Icc.1 hx).1
    have hconst :
        ∑ r ∈ ((RoughSet Q N).filter (fun r => N / r ∈ Finset.Icc 1 X)).filter (fun r => N / r = x),
          Δ (N / r) =
        (((RoughSet Q N).filter (fun r => N / r ∈ Finset.Icc 1 X)).filter (fun r => N / r = x)).card * Δ x := by
      calc
        ∑ r ∈ _, Δ (N / r) = ∑ _r ∈ _, Δ x :=
          Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.1 hr).2])
        _ = _ := by simp
    rw [hconst, mul_comm]
    congr 1
    have hset :
        ((RoughSet Q N).filter (fun r => N / r ∈ Finset.Icc 1 X)).filter (fun r => N / r = x) =
          RoughSet Q (N / x) \ RoughSet Q (N / (x + 1)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_sdiff, mem_roughSet]
      constructor
      · rintro ⟨⟨⟨hr1, hrN, hrQ⟩, _⟩, hdiv⟩
        refine ⟨⟨hr1, ?_, hrQ⟩, ?_⟩
        · have hmul : r * x ≤ N := by
            have := Nat.mul_div_le N r
            rw [hdiv] at this
            exact this
          exact (Nat.le_div_iff_mul_le (by omega : 0 < x)).2 hmul
        · rintro ⟨_, hle, _⟩
          have hmul : (x + 1) * r ≤ N := by
            have := (Nat.le_div_iff_mul_le (by omega : 0 < x + 1)).1 hle
            linarith [mul_comm r (x + 1)]
          have hge : x + 1 ≤ N / r := (Nat.le_div_iff_mul_le (by omega : 0 < r)).2
            (by simpa [mul_comm] using hmul)
          omega
      · rintro ⟨⟨hr1, hle, hrQ⟩, hnot⟩
        have hgt : N / (x + 1) < r := by
          by_contra h
          exact hnot ⟨hr1, Nat.le_of_not_gt h, hrQ⟩
        have hleN : r ≤ N := hle.trans (Nat.div_le_self N x)
        have hge : x ≤ N / r := (Nat.le_div_iff_mul_le (by omega : 0 < r)).2
          (by have := (Nat.le_div_iff_mul_le (by omega : 0 < x)).1 hle; simpa [mul_comm] using this)
        have hlt : N / r < x + 1 := by
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < r)]
          have : N < (N / (x + 1) + 1) * (x + 1) := by
            have := Nat.div_add_mod N (x + 1)
            have := Nat.mod_lt N (by omega : 0 < x + 1)
            nlinarith
          have : (N / (x + 1) + 1) * (x + 1) ≤ r * (x + 1) := Nat.mul_le_mul_right (x + 1) hgt
          nlinarith
        have hdiv : N / r = x := by omega
        exact ⟨⟨⟨hr1, hleN, hrQ⟩, hdiv ▸ hx⟩, hdiv⟩
    rw [hset, Finset.card_sdiff]
    have hsub : RoughSet Q (N / (x + 1)) ⊆ RoughSet Q (N / x) :=
      roughSet_subset_mono (Nat.div_le_div_left (Nat.le_succ x) (by omega))
    rw [Finset.inter_eq_left.2 hsub]
  have hcast :
      ((∑ r ∈ RoughSet Q N, Δ (N / r) : ℕ) : ℝ) =
        ((∑ x ∈ Finset.Icc 1 X, Δ x * ((RoughSet Q (N / x)).card - (RoughSet Q (N / (x + 1))).card) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  rw [hcast]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx1 : 1 ≤ x := (Finset.mem_Icc.1 hx).1
  have hsub : RoughSet Q (N / (x + 1)) ⊆ RoughSet Q (N / x) :=
    roughSet_subset_mono (Nat.div_le_div_left (Nat.le_succ x) (by omega))
  have hle : (RoughSet Q (N / (x + 1))).card ≤ (RoughSet Q (N / x)).card :=
    Finset.card_le_card hsub
  rw [Nat.cast_sub hle]

/-- Asymptotic limit of the `Q`-rough sum of a finitely supported correction `Δ`. -/
theorem tendsto_rough_delta_sum (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (X : ℕ) (Δ : ℕ → ℕ) (h0 : Δ 0 = 0) (hsupp : ∀ n > X, Δ n = 0) :
    Tendsto (fun N : ℕ => (∑ r ∈ RoughSet Q N, (Δ (N / r) : ℝ)) / (N : ℝ)) atTop
      (𝓝 (coprimeDensity Q * ∑ x ∈ Finset.Icc 1 X, (Δ x : ℝ) * ((1 : ℝ) / x - (1 : ℝ) / (x + 1)))) := by
  have hterm : ∀ x ∈ Finset.Icc 1 X,
      Tendsto (fun N : ℕ => (Δ x : ℝ) *
        ((((RoughSet Q (N / x)).card : ℝ) / (N : ℝ)) -
         (((RoughSet Q (N / (x + 1))).card : ℝ) / (N : ℝ)))) atTop
        (𝓝 ((Δ x : ℝ) * (coprimeDensity Q * ((1 : ℝ) / x) - coprimeDensity Q * ((1 : ℝ) / (x + 1))))) := by
    intro x hx
    have hxpos : 0 < x := by have := (Finset.mem_Icc.1 hx).1; omega
    have h1 := tendsto_roughCount_div_scale Q hQ hxpos
    have h2 := tendsto_roughCount_div_scale Q hQ (Nat.succ_pos x)
    simpa [Nat.cast_add, Nat.cast_one] using tendsto_const_nhds.mul (h1.sub h2)
  have hsum := tendsto_finsetSum (Finset.Icc 1 X) hterm
  have hlim :
      (∑ x ∈ Finset.Icc 1 X, (Δ x : ℝ) *
        (coprimeDensity Q * ((1 : ℝ) / x) - coprimeDensity Q * ((1 : ℝ) / (x + 1)))) =
      coprimeDensity Q * ∑ x ∈ Finset.Icc 1 X, (Δ x : ℝ) * ((1 : ℝ) / x - (1 : ℝ) / (x + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hlim] at hsum
  refine hsum.congr fun N => ?_
  rw [rough_delta_sum_eq Q X Δ h0 hsupp N, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Convert a `Tendsto` omission lower bound into the exact Formal Conjectures `Eventually` upper bound
    and `Filter.limsup` upper bound. -/
theorem upper_bound_of_omission_limit (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (g : ℕ → ℝ) (D C : ℝ)
    (hD : Tendsto (fun N : ℕ => g N / (N : ℝ)) atTop (𝓝 D))
    (hle : ∀ N, ∀ A ⊆ Finset.Icc 1 N, NoUnitFractionTriple A → g N ≤ ((Finset.Icc 1 N \ A).card : ℝ))
    (hDC : 1 - D ≤ C) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ (C + ε) * N) ∧
    Filter.limsup (fun N : ℕ => (f N : ℝ) / (N : ℝ)) atTop ≤ C := by
  have hbound : ∀ᶠ N : ℕ in atTop, (f N : ℝ) / (N : ℝ) ≤ 1 - g N / (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    obtain ⟨A, hA, hno, hcard⟩ := (hf N).1
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hcomp : A.card + (Finset.Icc 1 N \ A).card = N := by
      have h1 := Finset.card_sdiff_add_card_eq_card hA
      have h2 : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
      omega
    have h1 : (f N : ℝ) + g N ≤ (N : ℝ) := by
      have hg := hle N A hA hno
      have hc : (f N : ℝ) + ((Finset.Icc 1 N \ A).card : ℝ) = (N : ℝ) := by
        rw [← hcard]; exact_mod_cast hcomp
      linarith
    have h2 : (f N : ℝ) / N + g N / N ≤ 1 := by
      rw [← add_div, div_le_one hNR]
      exact h1
    linarith
  have hlim1 : Tendsto (fun N : ℕ => 1 - g N / (N : ℝ)) atTop (𝓝 (1 - D)) :=
    tendsto_const_nhds.sub hD
  have hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ (C + ε) * N := by
    intro ε hε
    have hlt := (tendsto_order.1 hlim1).2 (1 - D + ε) (by linarith)
    filter_upwards [hbound, hlt, Filter.eventually_ge_atTop 1] with N hb hl hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hrat : (f N : ℝ) / N ≤ C + ε := by linarith
    exact (div_le_iff₀ hNR).1 hrat
  refine ⟨hev, ?_⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun N : ℕ => (f N : ℝ) / (N : ℝ)) := by
    refine ⟨0, fun a ha => ?_⟩
    obtain ⟨N, hN⟩ := (Filter.eventually_map.1 ha).exists
    exact le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hN
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine Filter.limsup_le_of_le hcobdd ?_
  filter_upwards [hev ε hε, Filter.eventually_ge_atTop 1] with N hN hN1
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  exact (div_le_iff₀ hNR).2 hN

end Erdos302

end
