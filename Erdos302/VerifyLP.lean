module

public import Erdos302.Checker

@[expose] public section

open Filter Finset
open scoped Topology

namespace Erdos302

/-!
# Pure-Kernel `QuadTrie` / `BoolTrie` LP-Dual Verifier and Inductive Level-Transition Soundness

Zero `sorry`, zero `native_decide`. Every level's certificate check reduces inside the Lean kernel
via `decide` / `rfl`, yielding exact smooth-block cover lower bounds and exact telescoping density.
-/

/-! ## 4-Way Radix Tries (`QuadTrie` and `BoolTrie`) Soundness -/
section RadixTries

inductive QuadTrie.WF : ℕ → QuadTrie → Prop where
  | empty (d : ℕ) : QuadTrie.WF d .empty
  | leaf (v : ℕ) : QuadTrie.WF 0 (.leaf v)
  | node {d : ℕ} {c0 c1 c2 c3 : QuadTrie} :
      c0.WF d → c1.WF d → c2.WF d → c3.WF d → QuadTrie.WF (d + 1) (.node c0 c1 c2 c3)

lemma QuadTrie.add_wf : ∀ {d : ℕ} {t : QuadTrie}, t.WF d → ∀ k w, (t.add d k w).WF d
  | 0, .empty, _, _, _ => .leaf _
  | 0, .leaf _, _, _, _ => .leaf _
  | d + 1, .empty, _, k, w => by
    unfold QuadTrie.add
    have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hrem with h | h | h | h <;> rw [h]
    · exact .node (add_wf (.empty d) _ _) (.empty d) (.empty d) (.empty d)
    · exact .node (.empty d) (add_wf (.empty d) _ _) (.empty d) (.empty d)
    · exact .node (.empty d) (.empty d) (add_wf (.empty d) _ _) (.empty d)
    · exact .node (.empty d) (.empty d) (.empty d) (add_wf (.empty d) _ _)
  | d + 1, .node c0 c1 c2 c3, .node h0 h1 h2 h3, k, w => by
    unfold QuadTrie.add
    have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hrem with h | h | h | h <;> rw [h]
    · exact .node (add_wf h0 _ _) h1 h2 h3
    · exact .node h0 (add_wf h1 _ _) h2 h3
    · exact .node h0 h1 (add_wf h2 _ _) h3
    · exact .node h0 h1 h2 (add_wf h3 _ _)

lemma QuadTrie.set_wf : ∀ {d : ℕ} {t : QuadTrie}, t.WF d → ∀ k w, (t.set d k w).WF d
  | 0, .empty, _, _, _ => .leaf _
  | 0, .leaf _, _, _, _ => .leaf _
  | d + 1, .empty, _, k, w => by
    unfold QuadTrie.set
    have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hrem with h | h | h | h <;> rw [h]
    · exact .node (set_wf (.empty d) _ _) (.empty d) (.empty d) (.empty d)
    · exact .node (.empty d) (set_wf (.empty d) _ _) (.empty d) (.empty d)
    · exact .node (.empty d) (.empty d) (set_wf (.empty d) _ _) (.empty d)
    · exact .node (.empty d) (.empty d) (.empty d) (set_wf (.empty d) _ _)
  | d + 1, .node c0 c1 c2 c3, .node h0 h1 h2 h3, k, w => by
    unfold QuadTrie.set
    have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hrem with h | h | h | h <;> rw [h]
    · exact .node (set_wf h0 _ _) h1 h2 h3
    · exact .node h0 (set_wf h1 _ _) h2 h3
    · exact .node h0 h1 (set_wf h2 _ _) h3
    · exact .node h0 h1 h2 (set_wf h3 _ _)

lemma QuadTrie.get_empty (d x : ℕ) : QuadTrie.empty.get d x = 0 := by
  cases d <;> rfl

lemma QuadTrie.get_add : ∀ {d : ℕ} {t : QuadTrie}, t.WF d →
    ∀ {k x w : ℕ}, k < 4 ^ d → x < 4 ^ d →
      (t.add d k w).get d x = t.get d x + (if x = k then w else 0)
  | 0, .empty, _, k, x, w, hk, hx => by
    have hk0 : k = 0 := by omega
    have hx0 : x = 0 := by omega
    subst hk0; subst hx0
    simp [QuadTrie.add, QuadTrie.get]
  | 0, .leaf v, _, k, x, w, hk, hx => by
    have hk0 : k = 0 := by omega
    have hx0 : x = 0 := by omega
    subst hk0; subst hx0
    simp [QuadTrie.add, QuadTrie.get]
  | d + 1, .empty, _, k, x, w, hk, hx => by
    have hkd : k / 4 < 4 ^ d := by rw [pow_succ'] at hk; omega
    have hxd : x / 4 < 4 ^ d := by rw [pow_succ'] at hx; omega
    have hkr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    have hxr : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    have heq_iff : x = k ↔ x / 4 = k / 4 ∧ x % 4 = k % 4 := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; omega
    unfold QuadTrie.add
    rcases hkr with hkr | hkr | hkr | hkr <;>
      rcases hxr with hxr | hxr | hxr | hxr <;>
      simp only [hkr, hxr, QuadTrie.get, QuadTrie.get_empty]
    all_goals
      first
      | (rw [get_add (.empty d) hkd hxd, QuadTrie.get_empty]; by_cases hq : x / 4 = k / 4 <;> simp [heq_iff, hkr, hxr, hq])
      | (have hne : x ≠ k := by { omega }; simp [hne])
  | d + 1, .node c0 c1 c2 c3, .node h0 h1 h2 h3, k, x, w, hk, hx => by
    have hkd : k / 4 < 4 ^ d := by rw [pow_succ'] at hk; omega
    have hxd : x / 4 < 4 ^ d := by rw [pow_succ'] at hx; omega
    have hkr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    have hxr : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    have heq_iff : x = k ↔ x / 4 = k / 4 ∧ x % 4 = k % 4 := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; omega
    unfold QuadTrie.add
    rcases hkr with hkr | hkr | hkr | hkr <;>
      rcases hxr with hxr | hxr | hxr | hxr <;>
      simp only [hkr, hxr, QuadTrie.get]
    all_goals
      first
      | (rw [get_add h0 hkd hxd]; by_cases hq : x / 4 = k / 4 <;> simp [heq_iff, hkr, hxr, hq])
      | (rw [get_add h1 hkd hxd]; by_cases hq : x / 4 = k / 4 <;> simp [heq_iff, hkr, hxr, hq])
      | (rw [get_add h2 hkd hxd]; by_cases hq : x / 4 = k / 4 <;> simp [heq_iff, hkr, hxr, hq])
      | (rw [get_add h3 hkd hxd]; by_cases hq : x / 4 = k / 4 <;> simp [heq_iff, hkr, hxr, hq])
      | (have hne : x ≠ k := by { omega }; simp [hne])

lemma QuadTrie.get_set : ∀ {d : ℕ} {t : QuadTrie}, t.WF d →
    ∀ {k x w : ℕ}, k < 4 ^ d → x < 4 ^ d →
      (t.set d k w).get d x = if x = k then w else t.get d x
  | 0, .empty, _, k, x, w, hk, hx => by
    have hk0 : k = 0 := by omega
    have hx0 : x = 0 := by omega
    subst hk0; subst hx0
    simp [QuadTrie.set, QuadTrie.get]
  | 0, .leaf v, _, k, x, w, hk, hx => by
    have hk0 : k = 0 := by omega
    have hx0 : x = 0 := by omega
    subst hk0; subst hx0
    simp [QuadTrie.set, QuadTrie.get]
  | d + 1, .empty, _, k, x, w, hk, hx => by
    have hkd : k / 4 < 4 ^ d := by rw [pow_succ'] at hk; omega
    have hxd : x / 4 < 4 ^ d := by rw [pow_succ'] at hx; omega
    have hkr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    have hxr : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    have heq_iff : x = k ↔ x / 4 = k / 4 ∧ x % 4 = k % 4 := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; omega
    unfold QuadTrie.set
    rcases hkr with hkr | hkr | hkr | hkr <;>
      rcases hxr with hxr | hxr | hxr | hxr <;>
      simp only [hkr, hxr, QuadTrie.get, QuadTrie.get_empty]
    all_goals
      first
      | (rw [get_set (.empty d) hkd hxd, QuadTrie.get_empty]; by_cases hq : x / 4 = k / 4 <;> simp [heq_iff, hkr, hxr, hq])
      | (have hne : x ≠ k := by { omega }; simp [hne])
  | d + 1, .node c0 c1 c2 c3, .node h0 h1 h2 h3, k, x, w, hk, hx => by
    have hkd : k / 4 < 4 ^ d := by rw [pow_succ'] at hk; omega
    have hxd : x / 4 < 4 ^ d := by rw [pow_succ'] at hx; omega
    have hkr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    have hxr : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    have heq_iff : x = k ↔ x / 4 = k / 4 ∧ x % 4 = k % 4 := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; omega
    unfold QuadTrie.set
    rcases hkr with hkr | hkr | hkr | hkr <;>
      rcases hxr with hxr | hxr | hxr | hxr <;>
      simp only [hkr, hxr, QuadTrie.get]
    all_goals
      first
      | (rw [get_set h0 hkd hxd]; by_cases hq : x / 4 = k / 4 <;> simp [heq_iff, hkr, hxr, hq])
      | (rw [get_set h1 hkd hxd]; by_cases hq : x / 4 = k / 4 <;> simp [heq_iff, hkr, hxr, hq])
      | (rw [get_set h2 hkd hxd]; by_cases hq : x / 4 = k / 4 <;> simp [heq_iff, hkr, hxr, hq])
      | (rw [get_set h3 hkd hxd]; by_cases hq : x / 4 = k / 4 <;> simp [heq_iff, hkr, hxr, hq])
      | (have hne : x ≠ k := by { omega }; simp [hne])

lemma QuadTrie.allLe_sound {D : ℕ} :
    ∀ {t : QuadTrie}, t.allLe D = true → ∀ d x, t.get d x ≤ D
  | .empty, _, d, x => by rw [QuadTrie.get_empty]; exact Nat.zero_le D
  | .leaf v, h, d, x => by
    cases d with
    | zero => simpa [QuadTrie.allLe, QuadTrie.get, Nat.ble_eq] using h
    | succ _ => simp [QuadTrie.get]
  | .node c0 c1 c2 c3, h, d, x => by
    simp only [QuadTrie.allLe, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    cases d with
    | zero => simp [QuadTrie.get]
    | succ d' =>
      simp only [QuadTrie.get]
      have hxr : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases hxr with hr | hr | hr | hr <;> rw [hr]
      · exact allLe_sound h0 d' (x / 4)
      · exact allLe_sound h1 d' (x / 4)
      · exact allLe_sound h2 d' (x / 4)
      · exact allLe_sound h3 d' (x / 4)

lemma QuadTrie.addList_wf (d w : ℕ) :
    ∀ (vs : List ℕ) {t : QuadTrie}, t.WF d → (t.addList d w vs).WF d
  | [], _, ht => ht
  | v :: vs, _, ht => addList_wf d w vs (QuadTrie.add_wf ht v w)

lemma QuadTrie.get_addList (d w : ℕ) :
    ∀ (vs : List ℕ) {t : QuadTrie}, t.WF d →
      (∀ v ∈ vs, v < 4 ^ d) →
      ∀ {x : ℕ}, x < 4 ^ d →
        t.get d x + (if x ∈ vs then w else 0) ≤ (t.addList d w vs).get d x
  | [], t, _, _, x, _ => by simp [QuadTrie.addList]
  | v :: vs, t, ht, hlt, x, hx => by
    unfold QuadTrie.addList
    simp only [List.foldl_cons]
    have hv : v < 4 ^ d := hlt v (by simp)
    have hrest : ∀ u ∈ vs, u < 4 ^ d := fun u hu => hlt u (by simp [hu])
    have ht' := QuadTrie.add_wf ht v w
    have hstep := QuadTrie.get_add ht hv hx (w := w)
    have hih := get_addList d w vs ht' hrest hx
    by_cases hxv : x = v
    · subst hxv
      have hmem : x ∈ x :: vs := by simp
      simp only [hmem, ↓reduceIte]
      have h1 : t.get d x + w = (t.add d x w).get d x := by simpa using hstep.symm
      rw [h1]
      exact Nat.le_trans (Nat.le_add_right _ _) hih
    · have h1 : (t.add d v w).get d x = t.get d x := by simpa [hxv] using hstep
      rw [h1] at hih
      simpa [QuadTrie.addList, List.mem_cons, hxv] using hih

inductive BoolTrie.WF : ℕ → BoolTrie → Prop where
  | empty (d : ℕ) : BoolTrie.WF d .empty
  | leaf : BoolTrie.WF 0 .leaf
  | node {d : ℕ} {c0 c1 c2 c3 : BoolTrie} :
      c0.WF d → c1.WF d → c2.WF d → c3.WF d → BoolTrie.WF (d + 1) (.node c0 c1 c2 c3)

lemma BoolTrie.insert_wf : ∀ {d : ℕ} {t : BoolTrie}, t.WF d → ∀ k, (t.insert d k).WF d
  | 0, .empty, _, _ => .leaf
  | 0, .leaf, _, _ => .leaf
  | d + 1, .empty, _, k => by
    unfold BoolTrie.insert
    have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hrem with h | h | h | h <;> rw [h]
    · exact .node (insert_wf (.empty d) _) (.empty d) (.empty d) (.empty d)
    · exact .node (.empty d) (insert_wf (.empty d) _) (.empty d) (.empty d)
    · exact .node (.empty d) (.empty d) (insert_wf (.empty d) _) (.empty d)
    · exact .node (.empty d) (.empty d) (.empty d) (insert_wf (.empty d) _)
  | d + 1, .node c0 c1 c2 c3, .node h0 h1 h2 h3, k => by
    unfold BoolTrie.insert
    have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hrem with h | h | h | h <;> rw [h]
    · exact .node (insert_wf h0 _) h1 h2 h3
    · exact .node h0 (insert_wf h1 _) h2 h3
    · exact .node h0 h1 (insert_wf h2 _) h3
    · exact .node h0 h1 h2 (insert_wf h3 _)

lemma BoolTrie.mem_empty (d x : ℕ) : BoolTrie.empty.mem d x = false := by
  cases d <;> rfl

lemma BoolTrie.mem_insert : ∀ {d : ℕ} {t : BoolTrie}, t.WF d →
    ∀ {k x : ℕ}, k < 4 ^ d → x < 4 ^ d →
      (t.insert d k).mem d x = (decide (x = k) || t.mem d x)
  | 0, .empty, _, k, x, hk, hx => by
    have hk0 : k = 0 := by omega
    have hx0 : x = 0 := by omega
    subst hk0; subst hx0; simp [BoolTrie.insert, BoolTrie.mem]
  | 0, .leaf, _, k, x, hk, hx => by
    have hk0 : k = 0 := by omega
    have hx0 : x = 0 := by omega
    subst hk0; subst hx0; simp [BoolTrie.insert, BoolTrie.mem]
  | d + 1, .empty, _, k, x, hk, hx => by
    have hkd : k / 4 < 4 ^ d := by rw [pow_succ'] at hk; omega
    have hxd : x / 4 < 4 ^ d := by rw [pow_succ'] at hx; omega
    have hkr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    have hxr : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    have heq_iff : x = k ↔ x / 4 = k / 4 ∧ x % 4 = k % 4 := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; omega
    unfold BoolTrie.insert
    rcases hkr with hkr | hkr | hkr | hkr <;>
      rcases hxr with hxr | hxr | hxr | hxr <;>
      simp only [hkr, hxr, BoolTrie.mem, BoolTrie.mem_empty]
    all_goals
      first
      | (rw [mem_insert (.empty d) hkd hxd, BoolTrie.mem_empty]; by_cases hq : x / 4 = k / 4 <;> simp [heq_iff, hkr, hxr, hq])
      | (have hne : x ≠ k := by { omega }; simp [hne])
  | d + 1, .node c0 c1 c2 c3, .node h0 h1 h2 h3, k, x, hk, hx => by
    have hkd : k / 4 < 4 ^ d := by rw [pow_succ'] at hk; omega
    have hxd : x / 4 < 4 ^ d := by rw [pow_succ'] at hx; omega
    have hkr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    have hxr : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    have heq_iff : x = k ↔ x / 4 = k / 4 ∧ x % 4 = k % 4 := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; omega
    unfold BoolTrie.insert
    rcases hkr with hkr | hkr | hkr | hkr <;>
      rcases hxr with hxr | hxr | hxr | hxr <;>
      simp only [hkr, hxr, BoolTrie.mem]
    all_goals
      first
      | (rw [mem_insert h0 hkd hxd]; by_cases hq : x / 4 = k / 4 <;> simp [heq_iff, hkr, hxr, hq])
      | (rw [mem_insert h1 hkd hxd]; by_cases hq : x / 4 = k / 4 <;> simp [heq_iff, hkr, hxr, hq])
      | (rw [mem_insert h2 hkd hxd]; by_cases hq : x / 4 = k / 4 <;> simp [heq_iff, hkr, hxr, hq])
      | (rw [mem_insert h3 hkd hxd]; by_cases hq : x / 4 = k / 4 <;> simp [heq_iff, hkr, hxr, hq])
      | (have hne : x ≠ k := by { omega }; simp [hne])

lemma BoolTrie.mem_ofList_sound (d : ℕ) (l : List ℕ) (hlt : ∀ y ∈ l, y < 4 ^ d) :
    ∀ {x : ℕ}, x < 4 ^ d → (BoolTrie.ofList d l).mem d x = true → x ∈ l := by
  have haux : ∀ (ls : List ℕ) (t : BoolTrie), t.WF d →
      (∀ y ∈ ls, y < 4 ^ d) →
      ∀ {x : ℕ}, x < 4 ^ d → (ls.foldl (fun a y => a.insert d y) t).mem d x = true →
        t.mem d x = true ∨ x ∈ ls := by
    intro ls
    induction ls with
    | nil => intro t _ _ x _ h; exact Or.inl h
    | cons y ys ih =>
      intro t ht hys x hx h
      simp only [List.foldl_cons] at h
      have hy : y < 4 ^ d := hys y (by simp)
      rcases ih (t.insert d y) (BoolTrie.insert_wf ht y) (fun u hu => hys u (by simp [hu])) hx h with h1 | h2
      · rw [BoolTrie.mem_insert ht hy hx, Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with rfl | htmem
        · exact Or.inr (by simp)
        · exact Or.inl htmem
      · exact Or.inr (List.mem_cons_of_mem _ h2)
  intro x hx h
  rcases haux l .empty (.empty d) hlt hx h with h0 | hm
  · simp [BoolTrie.mem_empty] at h0
  · exact hm

end RadixTries

/-! ## Smooth Number Enumeration & Sparse Inactive-Support Trie -/
section SmoothEnumeration

lemma isSmooth_mul {P : Finset ℕ} {a b : ℕ} (ha : IsSmooth P a) (hb : IsSmooth P b) :
    IsSmooth P (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, ?_⟩
  intro q hq
  rw [Nat.mem_primeFactors] at hq
  rcases hq.1.dvd_mul.1 hq.2.1 with hqa | hqb
  · exact ha.2 q (Nat.mem_primeFactors.2 ⟨hq.1, hqa, ha.1.ne'⟩)
  · exact hb.2 q (Nat.mem_primeFactors.2 ⟨hq.1, hqb, hb.1.ne'⟩)

lemma isSmooth_mono {P Q : Finset ℕ} (hPQ : P ⊆ Q) {n : ℕ} (hn : IsSmooth P n) :
    IsSmooth Q n :=
  ⟨hn.1, fun q hq => hPQ (hn.2 q hq)⟩

lemma mem_mulPowsUpTo_of_mem : ∀ (f p X cur : ℕ) (acc : List ℕ) (y : ℕ),
    y ∈ acc → y ∈ mulPowsUpTo f p X cur acc
  | 0, _, _, _, _, _, hy => hy
  | f + 1, p, X, cur, acc, y, hy => by
    unfold mulPowsUpTo
    split_ifs
    · exact hy
    · exact List.mem_cons_of_mem _ hy
    · exact mem_mulPowsUpTo_of_mem f p X (cur * p) (cur :: acc) y (List.mem_cons_of_mem _ hy)

lemma mem_mulPowsUpTo_pow : ∀ (e f p X cur : ℕ) (acc : List ℕ),
    e < f → 2 ≤ p → cur * p ^ e ≤ X → cur * p ^ e ∈ mulPowsUpTo f p X cur acc
  | 0, f + 1, p, X, cur, acc, _, hp, hle => by
    unfold mulPowsUpTo
    have h1 : Nat.blt X cur = false := by
      cases hc : Nat.blt X cur with
      | false => rfl
      | true => rw [Nat.blt_eq] at hc; simp at hle; omega
    have h2 : Nat.ble p 1 = false := by
      cases hc : Nat.ble p 1 with
      | false => rfl
      | true => rw [Nat.ble_eq] at hc; omega
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one]
    exact mem_mulPowsUpTo_of_mem f p X (cur * p) (cur :: acc) cur (by simp)
  | e + 1, f + 1, p, X, cur, acc, hef, hp, hle => by
    unfold mulPowsUpTo
    have hle1 : cur ≤ cur * p ^ (e + 1) := Nat.le_mul_of_pos_right _ (by positivity)
    have h1 : Nat.blt X cur = false := by
      cases hc : Nat.blt X cur with
      | false => rfl
      | true => rw [Nat.blt_eq] at hc; omega
    have h2 : Nat.ble p 1 = false := by
      cases hc : Nat.ble p 1 with
      | false => rfl
      | true => rw [Nat.ble_eq] at hc; omega
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    have hmul : cur * p ^ (e + 1) = (cur * p) * p ^ e := by rw [pow_succ', mul_assoc]
    rw [hmul] at hle ⊢
    exact mem_mulPowsUpTo_pow e f p X (cur * p) (cur :: acc) (by omega) hp hle

lemma mulPowsUpTo_sound {P : Finset ℕ} {p X : ℕ} (hp : p.Prime) (hpP : p ∈ P) :
    ∀ (f cur : ℕ) (acc : List ℕ),
      IsSmooth P cur →
      (∀ y ∈ acc, IsSmooth P y ∧ y ≤ X) →
      ∀ y ∈ mulPowsUpTo f p X cur acc, IsSmooth P y ∧ y ≤ X
  | 0, _, _, _, hacc, y, hy => hacc y hy
  | f + 1, cur, acc, hcur, hacc, y, hy => by
    unfold mulPowsUpTo at hy
    split_ifs at hy with h1 h2
    · exact hacc y hy
    · simp only [Nat.blt_eq] at h1
      rcases List.mem_cons.1 hy with rfl | htail
      · exact ⟨hcur, by omega⟩
      · exact hacc y htail
    · simp only [Nat.blt_eq] at h1
      have hp_sm : IsSmooth P p := by
        refine ⟨hp.pos, ?_⟩
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq.1 hp).1 hq.2.1
        exact heq ▸ hpP
      refine mulPowsUpTo_sound hp hpP f (cur * p) (cur :: acc) (isSmooth_mul hcur hp_sm) ?_ y hy
      intro z hz
      rcases List.mem_cons.1 hz with rfl | htail
      · exact ⟨hcur, by omega⟩
      · exact hacc z htail

lemma genSmoothList_sound : ∀ (ps : List ℕ),
    (∀ p ∈ ps, p.Prime) →
    ∀ {X s : ℕ}, s ∈ genSmoothList ps X → IsSmooth ps.toFinset s ∧ s ≤ X
  | [], _, X, s, hs => by
    unfold genSmoothList at hs
    split_ifs at hs with hX
    · rw [Nat.ble_eq] at hX
      simp only [List.mem_singleton] at hs
      subst hs
      exact ⟨⟨Nat.one_pos, by simp⟩, hX⟩
    · simp at hs
  | p :: ps, hps, X, s, hs => by
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    have hpP : p ∈ (p :: ps).toFinset := by simp
    have hsub : ps.toFinset ⊆ (p :: ps).toFinset := by
      intro q hq; simp [Finset.mem_insert, hq]
    unfold genSmoothList at hs
    have hfold : ∀ (l acc : List ℕ),
        (∀ x ∈ l, IsSmooth (p :: ps).toFinset x) →
        (∀ y ∈ acc, IsSmooth (p :: ps).toFinset y ∧ y ≤ X) →
        ∀ y ∈ l.foldl (fun a x => mulPowsUpTo 20 p X x a) acc,
          IsSmooth (p :: ps).toFinset y ∧ y ≤ X := by
      intro l
      induction l with
      | nil => intro acc _ hacc y hy; exact hacc y hy
      | cons hd tl ih =>
        intro acc hl hacc y hy
        simp only [List.foldl_cons] at hy
        refine ih _ (fun x hx => hl x (by simp [hx])) ?_ y hy
        exact mulPowsUpTo_sound hp hpP 20 hd acc (hl hd (by simp)) hacc
    exact hfold (genSmoothList ps X) []
      (fun x hx => isSmooth_mono hsub (genSmoothList_sound ps hps' hx).1)
      (fun y hy => by simp at hy) s hs

lemma genSmoothList_complete : ∀ (ps : List ℕ),
    (∀ p ∈ ps, p.Prime) →
    ∀ {X s : ℕ}, X < 2 ^ 20 → IsSmooth ps.toFinset s → s ≤ X → s ∈ genSmoothList ps X
  | [], _, X, s, _, hs, hsX => by
    have hs1 : s = 1 := by
      by_contra hne
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
      have := hs.2 q (Nat.mem_primeFactors.2 ⟨hq, hqdvd, hs.1.ne'⟩)
      simp at this
    subst hs1
    have h1X : Nat.ble 1 X = true := Nat.ble_eq.mpr hsX
    simp [genSmoothList, h1X]
  | p :: ps, hps, X, s, hX20, hs, hsX => by
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    set e := s.factorization p
    set m := s / p ^ e
    have hpe_dvd : p ^ e ∣ s := Nat.ordProj_dvd s p
    have hs_eq : m * p ^ e = s := Nat.div_mul_cancel hpe_dvd
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, zero_mul] at hs_eq
      exact hs.1.ne' hs_eq.symm
    have hnp_m : ¬ p ∣ m := by
      intro hd
      have hsucc : p ^ (e + 1) ∣ s := by
        rw [pow_succ, ← hs_eq, mul_comm m (p ^ e)]
        exact mul_dvd_mul_left (p ^ e) hd
      have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization hs.1.ne').1 hsucc
      omega
    have hm_smooth : IsSmooth ps.toFinset m := by
      refine ⟨hm_pos, ?_⟩
      intro q hq
      rw [Nat.mem_primeFactors] at hq
      have hqs : q ∣ s := hq.2.1.trans (by rw [← hs_eq]; exact dvd_mul_right m (p ^ e))
      have hqmem := hs.2 q (Nat.mem_primeFactors.2 ⟨hq.1, hqs, hs.1.ne'⟩)
      simp only [List.toFinset_cons, Finset.mem_insert] at hqmem
      rcases hqmem with rfl | hqps
      · exact absurd hq.2.1 hnp_m
      · exact hqps
    have hm_le : m ≤ X := (Nat.le_mul_of_pos_right m (pow_pos hp.pos e)).trans (hs_eq.le.trans hsX)
    have hm_in : m ∈ genSmoothList ps X := genSmoothList_complete ps hps' hX20 hm_smooth hm_le
    have he_lt : e < 20 := by
      have h2e : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
      have hpe_le : p ^ e ≤ s := Nat.le_of_dvd hs.1 hpe_dvd
      have h2lt : 2 ^ e < 2 ^ 20 := lt_of_le_of_lt (h2e.trans (hpe_le.trans hsX)) hX20
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2lt
    unfold genSmoothList
    have hfold : ∀ (l : List ℕ) (acc : List ℕ),
        (s ∈ acc ∨ m ∈ l) →
        s ∈ l.foldl (fun a x => mulPowsUpTo 20 p X x a) acc := by
      intro l
      induction l with
      | nil =>
        intro acc h
        rcases h with h | h
        · exact h
        · simp at h
      | cons hd tl ih =>
        intro acc h
        simp only [List.foldl_cons]
        rcases h with hacc | hmem
        · exact ih _ (Or.inl (mem_mulPowsUpTo_of_mem 20 p X hd acc s hacc))
        · rcases List.mem_cons.1 hmem with rfl | htl
          · refine ih _ (Or.inl ?_)
            rw [← hs_eq]
            exact mem_mulPowsUpTo_pow e 20 p X m acc he_lt hp.two_le (hs_eq.le.trans hsX)
          · exact ih _ (Or.inr htl)
    exact hfold (genSmoothList ps X) [] (Or.inr hm_in)

lemma buildFtTrieAux_sound (ps : List ℕ) (d : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (t out : QuadTrie),
      t.WF d →
      (∀ x < 4 ^ d, t.get d x = 0 ∨ (0 < t.get d x ∧ isActiveBound ps (t.get d x - 1) x = false)) →
      buildFtTrieAux ps d l t = some out →
      out.WF d ∧
      ∀ x < 4 ^ d, out.get d x = 0 ∨ (0 < out.get d x ∧ isActiveBound ps (out.get d x - 1) x = false)
  | [], t, out, hwf, hinv, h => by
    simp only [buildFtTrieAux, Option.some.injEq] at h
    subst h
    exact ⟨hwf, hinv⟩
  | (s, ft) :: rest, t, out, hwf, hinv, h => by
    unfold buildFtTrieAux at h
    cases hcond : (Nat.blt 0 ft && Nat.blt s (4 ^ d) && !(isActiveBound ps (ft - 1) s)) with
    | false => rw [hcond] at h; simp at h
    | true =>
      simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨hft, hs4⟩, hinact⟩
      refine buildFtTrieAux_sound ps d rest (t.set d s ft) out (QuadTrie.set_wf hwf s ft) ?_ h
      intro x hx
      rw [QuadTrie.get_set hwf hs4 hx]
      split_ifs with hxs
      · subst hxs; exact Or.inr ⟨hft, hinact⟩
      · exact hinv x hx

lemma buildFtTrie_sound {ps : List ℕ} {d : ℕ} {inact : List (ℕ × ℕ)} {out : QuadTrie}
    (h : buildFtTrie ps d inact = some out) :
    out.WF d ∧
    ∀ x < 4 ^ d, out.get d x = 0 ∨ (0 < out.get d x ∧ isActiveBound ps (out.get d x - 1) x = false) :=
  buildFtTrieAux_sound ps d inact .empty out (.empty d)
    (fun x _ => Or.inl (QuadTrie.get_empty d x)) h

lemma ftTrie_le_of_triple {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime)
    {d : ℕ} {ftTrie : QuadTrie}
    (hft : ∀ x < 4 ^ d, ftTrie.get d x = 0 ∨
      (0 < ftTrie.get d x ∧ isActiveBound ps (ftTrie.get d x - 1) x = false))
    {a b c m s : ℕ} (hs_sm : IsSmooth ps.toFinset s) (hs20 : s < 2 ^ 20) (hs4 : s < 4 ^ d)
    (ht : IsTriple a b c) (hcm : c ≤ m) (hmem : s = a ∨ s = b ∨ s = c) :
    ftTrie.get d s ≤ m := by
  by_contra hgt
  have hlt : m < ftTrie.get d s := Nat.lt_of_not_ge hgt
  rcases hft s hs4 with h0 | ⟨hpos, hinact⟩
  · omega
  · have hcm' : c ≤ ftTrie.get d s - 1 := by omega
    have hact := isActiveBound_complete hps hs_sm hs20 ht hcm' hmem
    rw [hinact] at hact
    simp at hact

end SmoothEnumeration

/-! ## LP Dual & 3-Way Branching Certificate Checker Soundness -/
section CertVerifier

lemma listMemBool_iff {l : List ℕ} {x : ℕ} : listMemBool l x = true ↔ x ∈ l := by
  simp [listMemBool, Nat.beq_eq]

lemma mem_listDedup {x : ℕ} : ∀ {l : List ℕ}, x ∈ listDedup l ↔ x ∈ l
  | [] => by simp [listDedup]
  | y :: ys => by
    unfold listDedup
    split_ifs with h
    · rw [mem_listDedup]
      have hy : y ∈ ys := listMemBool_iff.1 h
      constructor
      · exact List.mem_cons_of_mem y
      · intro hx; rcases List.mem_cons.1 hx with rfl | hxs; exact hy; exact hxs
    · simp only [List.mem_cons, mem_listDedup]

lemma listDisjoint_sound {forb vs : List ℕ} (h : listDisjoint forb vs = true) :
    ∀ v ∈ vs, v ∉ forb := by
  unfold listDisjoint at h
  rcases Bool.or_eq_true_iff.1 h with hemp | hall
  · have hnil : forb = [] := List.isEmpty_iff.1 hemp
    subst hnil
    intro v _ hv; simp at hv
  · intro v hv hvf
    have h1 := List.all_eq_true.1 hall v hv
    simp only [Bool.not_eq_true'] at h1
    have h2 : listMemBool forb v = true := listMemBool_iff.2 hvf
    rw [h2] at h1
    simp at h1

lemma evalStepAux_eq_of_ge {prevA prevV X : ℕ} :
    ∀ (J : List (ℕ × ℕ)), jumpListValidAux prevA prevV X J = true →
      ∀ {m : ℕ}, X ≤ m → evalStepAux prevV J m = evalStepAux prevV J X
  | [], _, _, _ => rfl
  | (a, v) :: rest, hval, m, hXm => by
    simp only [jumpListValidAux, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hval
    have h1 : Nat.blt m a = false := by
      cases hc : Nat.blt m a with
      | false => rfl
      | true => rw [Nat.blt_eq] at hc; omega
    have h2 : Nat.blt X a = false := by
      cases hc : Nat.blt X a with
      | false => rfl
      | true => rw [Nat.blt_eq] at hc; omega
    simp only [evalStepAux, h1, h2, Bool.false_eq_true, ↓reduceIte]
    exact evalStepAux_eq_of_ge rest hval.2 hXm

lemma evalStep_eq_min {X : ℕ} {J : List (ℕ × ℕ)} (hJ : jumpListValid X J = true) (m : ℕ) :
    evalStep J (min m X) = evalStep J m := by
  by_cases hle : m ≤ X
  · simp [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]
    exact (evalStepAux_eq_of_ge J hJ (Nat.le_of_not_ge hle)).symm

lemma divOutPrime_smooth {P : Finset ℕ} (hP : ∀ r ∈ P, r.Prime) :
    ∀ (f p n : ℕ), p ∈ P → IsSmooth P (divOutPrime f p n) → IsSmooth P n
  | 0, _, _, _, hs => hs
  | f + 1, p, n, hpP, hs => by
    unfold divOutPrime at hs
    split_ifs at hs with h1 h2
    · exact hs
    · rw [Nat.beq_eq] at h2
      have hsub := divOutPrime_smooth hP f p (n / p) hpP hs
      have hdiv : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)
      have hp_prime : p.Prime := hP p hpP
      have hnpos : 0 < n := hdiv ▸ Nat.mul_pos hp_prime.pos hsub.1
      refine ⟨hnpos, ?_⟩
      intro q hq
      rw [Nat.mem_primeFactors] at hq
      rcases hq with ⟨hqP, hqdvd, _⟩
      rw [← hdiv] at hqdvd
      rcases hqP.dvd_mul.1 hqdvd with hqp | hqn
      · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hqP hp_prime).1 hqp
        exact heq ▸ hpP
      · exact hsub.2 q (Nat.mem_primeFactors.2 ⟨hqP, hqn, hsub.1.ne'⟩)
    · exact hs

lemma isSmoothBool_sound : ∀ (ps : List ℕ) (P : Finset ℕ),
    (∀ p ∈ ps, p ∈ P) → (∀ r ∈ P, r.Prime) →
    ∀ n, isSmoothBool ps n = true → IsSmooth P n
  | [], P, _, _, n, h => by
    simp only [isSmoothBool, Nat.beq_eq] at h
    subst h
    exact ⟨Nat.one_pos, by simp⟩
  | p :: ps, P, hsub, hP, n, h => by
    unfold isSmoothBool at h
    split_ifs at h with hn0 hn1 hmod
    · rw [Nat.beq_eq] at hn1
      subst hn1
      exact ⟨Nat.one_pos, by simp⟩
    · rw [Nat.beq_eq] at hmod
      have hrec := isSmoothBool_sound ps P (fun q hq => hsub q (by simp [hq])) hP _ h
      have hdiv_sm := divOutPrime_smooth hP 20 p (n / p) (hsub p (by simp)) hrec
      have hp_prime : p.Prime := hP p (hsub p (by simp))
      have hdiv : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      have hp_sm : IsSmooth P p := by
        refine ⟨hp_prime.pos, ?_⟩
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq.1 hp_prime).1 hq.2.1
        exact heq ▸ hsub p (by simp)
      exact hdiv ▸ isSmooth_mul hp_sm hdiv_sm
    · exact isSmoothBool_sound ps P (fun q hq => hsub q (by simp [hq])) hP n h

lemma powUpTo_smooth {P : Finset ℕ} {p X : ℕ} (hp : p.Prime) (hpP : p ∈ P) :
    ∀ (f acc : ℕ), IsSmooth P acc → IsSmooth P (powUpTo p X f acc)
  | 0, acc, hacc => hacc
  | f + 1, acc, hacc => by
      unfold powUpTo
      split_ifs
      · exact hacc
      · exact hacc
      · have hp_sm : IsSmooth P p := by
          refine ⟨hp.pos, fun q hq => ?_⟩
          rw [Nat.mem_primeFactors] at hq
          exact ((Nat.prime_dvd_prime_iff_eq hq.1 hp).1 hq.2.1) ▸ hpP
        exact powUpTo_smooth hp hpP f (acc * p) (isSmooth_mul hacc hp_sm)

lemma smoothProd_smooth (X : ℕ) :
    ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime) → IsSmooth ps.toFinset (smoothProd X ps)
  | [], _ => ⟨Nat.one_pos, by simp [smoothProd]⟩
  | p :: ps, hps => by
      unfold smoothProd
      have hp : p.Prime := hps p (by simp)
      have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
      have h1 : IsSmooth (p :: ps).toFinset (powUpTo p X 20 1) :=
        powUpTo_smooth hp (by simp) 20 1 ⟨Nat.one_pos, by simp⟩
      have h2 : IsSmooth (p :: ps).toFinset (smoothProd X ps) :=
        isSmooth_mono (fun q hq => by simp [Finset.mem_insert, hq]) (smoothProd_smooth X ps hps')
      exact isSmooth_mul h1 h2

lemma isSmooth_of_mod_eq_zero {P : Finset ℕ} {M v : ℕ} (hM : IsSmooth P M) (hv : 0 < v)
    (hmod : M % v = 0) : IsSmooth P v := by
  refine ⟨hv, fun q hq => hM.2 q ?_⟩
  rw [Nat.mem_primeFactors] at hq ⊢
  exact ⟨hq.1, hq.2.1.trans (Nat.dvd_of_mod_eq_zero hmod), hM.1.ne'⟩

/-- Soundness of a single validated row `checkOneRow`. -/
lemma checkOneRow_sound
    {psCur psPrev : List ℕ} (hpsCur : ∀ p ∈ psCur, p.Prime) (hpsPrev : ∀ p ∈ psPrev, p.Prime)
    {smoothM : ℕ} (hM : IsSmooth psCur.toFinset smoothM)
    (hsubP : psPrev.toFinset ⊆ psCur.toFinset)
    {XCur XPrev d n : ℕ} (hXCur20 : XCur < 2 ^ 20) (hXPrev20 : XPrev < 2 ^ 20)
    (hXCur4 : XCur < 4 ^ d) (hXPrev4 : XPrev < 4 ^ d) (hnX : n ≤ XCur)
    {forb : List ℕ}
    {ftCur ftPrev : QuadTrie}
    (hftCur : ∀ x < 4 ^ d, ftCur.get d x = 0 ∨
      (0 < ftCur.get d x ∧ isActiveBound psCur (ftCur.get d x - 1) x = false))
    (hftPrev : usePrev = true → ∀ x < 4 ^ d, ftPrev.get d x = 0 ∨
      (0 < ftPrev.get d x ∧ isActiveBound psPrev (ftPrev.get d x - 1) x = false))
    {jCurPrefix jPrev : List (ℕ × ℕ)}
    (hJPrevValid : jumpListValid XPrev jPrev = true)
    (hCurPrefix : ∀ m < n, ∀ C0, IsCoverOn (SmoothSet psCur.toFinset m) C0 → evalStep jCurPrefix m ≤ C0.card)
    (hPrevBound : ∀ m, ∀ C0, IsCoverOn (SmoothSet psPrev.toFinset m) C0 → evalStep jPrev m ≤ C0.card)
    {C : Finset ℕ} (hcov : IsCoverOn (SmoothSet psCur.toFinset n \ forb.toFinset) C)
    {spec : RowSpec} {vs : List ℕ} {dem : ℕ}
    (hrow : checkOneRow d n XPrev forb smoothM psCur psPrev ftCur ftPrev jCurPrefix jPrev usePrev spec = some (vs, dem)) :
    (∀ v ∈ vs, v ≤ n) ∧ dem ≤ (C ∩ vs.toFinset).card := by
  have hsm : ∀ v, 0 < v → smoothM % v = 0 → IsSmooth psCur.toFinset v := fun v hv hmod =>
    isSmooth_of_mod_eq_zero hM hv hmod
  have hmem_S : ∀ v, 0 < v → v ≤ n → smoothM % v = 0 → v ∉ forb →
      v ∈ SmoothSet psCur.toFinset n \ forb.toFinset := by
    intro v hv hvn hmod hnf
    have hs := hsm v hv hmod
    rw [Finset.mem_sdiff, mem_smoothSet, List.mem_toFinset]
    exact ⟨⟨by omega, hvn, hs.2⟩, hnf⟩
  cases spec with
  | triple a b c =>
    simp only [checkOneRow] at hrow
    cases hcond : (Nat.blt 0 a && Nat.blt a b && Nat.blt b c && Nat.ble c n &&
        Nat.beq (a * (b + c)) (b * c) &&
        Nat.beq (smoothM % a) 0 && Nat.beq (smoothM % b) 0 && Nat.beq (smoothM % c) 0 && listDisjoint forb [a, b, c]) with
    | false => rw [hcond] at hrow; simp at hrow
    | true =>
      simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrow
      rcases hrow with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨ha, hab⟩, hbc⟩, hcn⟩, heq⟩, hma⟩, hmb⟩, hmc⟩, hdisj⟩
      have hnf := listDisjoint_sound hdisj
      refine ⟨fun v hv => by simp at hv; omega, ?_⟩
      have haS := hmem_S a ha (by omega) hma (hnf a (by simp))
      have hbS := hmem_S b (by omega) (by omega) hmb (hnf b (by simp))
      have hcS := hmem_S c (by omega) hcn hmc (hnf c (by simp))
      rcases hcov a haS b hbS c hcS ⟨ha, hab, hbc, heq⟩ with h | h | h
      · exact Finset.card_pos.2 ⟨a, Finset.mem_inter.2 ⟨h, by simp⟩⟩
      · exact Finset.card_pos.2 ⟨b, Finset.mem_inter.2 ⟨h, by simp⟩⟩
      · exact Finset.card_pos.2 ⟨c, Finset.mem_inter.2 ⟨h, by simp⟩⟩
  | kite g =>
    simp only [checkOneRow] at hrow
    cases hcond : (Nat.blt 0 g && Nat.ble (12 * g) n &&
        Nat.beq (smoothM % 2) 0 && Nat.beq (smoothM % 3) 0 && Nat.beq (smoothM % g) 0 &&
        listDisjoint forb [2 * g, 3 * g, 4 * g, 6 * g, 12 * g]) with
    | false => rw [hcond] at hrow; simp at hrow
    | true =>
      simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrow
      rcases hrow with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨hg, h12⟩, hm2⟩, hm3⟩, hmg⟩, hdisj⟩
      have hnf := listDisjoint_sound hdisj
      have hs2 := hsm 2 (by omega) hm2
      have hs3 := hsm 3 (by omega) hm3
      have hsg := hsm g hg hmg
      have hsm_k : ∀ k, IsSmooth psCur.toFinset k → k * g ≤ n → k * g ∉ forb →
          k * g ∈ SmoothSet psCur.toFinset n \ forb.toFinset := by
        intro k hsk hle hnot
        have hkg := isSmooth_mul hsk hsg
        rw [Finset.mem_sdiff, mem_smoothSet, List.mem_toFinset]
        exact ⟨⟨by have := hkg.1; omega, hle, hkg.2⟩, hnot⟩
      have hs4 := isSmooth_mul hs2 hs2
      have hs6 := isSmooth_mul hs2 hs3
      have hs12 := isSmooth_mul hs2 hs6
      have h2S := hsm_k 2 hs2 (by omega) (hnf (2 * g) (by simp))
      have h3S := hsm_k 3 hs3 (by omega) (hnf (3 * g) (by simp))
      have h4S := hsm_k 4 (by simpa using hs4) (by omega) (hnf (4 * g) (by simp))
      have h6S := hsm_k 6 (by simpa using hs6) (by omega) (hnf (6 * g) (by simp))
      have h12S := hsm_k 12 (by simpa using hs12) h12 (hnf (12 * g) (by simp))
      refine ⟨fun v hv => by simp at hv; omega, ?_⟩
      have hk := kite5_cover_ge_two hg hcov h2S h3S h4S h6S h12S
      convert hk using 2
      ext x; simp
  | g3 g a1 b1 c1 a2 b2 c2 a3 b3 c3 =>
    simp only [checkOneRow] at hrow
    set ok1 := Nat.blt 0 (g * a1) && Nat.blt (g * a1) (g * b1) && Nat.blt (g * b1) (g * c1) &&
        Nat.ble (g * c1) n && Nat.beq (g * a1 * (g * b1 + g * c1)) (g * b1 * (g * c1)) &&
        Nat.beq (smoothM % (g * a1)) 0 && Nat.beq (smoothM % (g * b1)) 0 && Nat.beq (smoothM % (g * c1)) 0
    set ok2 := Nat.blt 0 (g * a2) && Nat.blt (g * a2) (g * b2) && Nat.blt (g * b2) (g * c2) &&
        Nat.ble (g * c2) n && Nat.beq (g * a2 * (g * b2 + g * c2)) (g * b2 * (g * c2)) &&
        Nat.beq (smoothM % (g * a2)) 0 && Nat.beq (smoothM % (g * b2)) 0 && Nat.beq (smoothM % (g * c2)) 0
    set ok3 := Nat.blt 0 (g * a3) && Nat.blt (g * a3) (g * b3) && Nat.blt (g * b3) (g * c3) &&
        Nat.ble (g * c3) n && Nat.beq (g * a3 * (g * b3 + g * c3)) (g * b3 * (g * c3)) &&
        Nat.beq (smoothM % (g * a3)) 0 && Nat.beq (smoothM % (g * b3)) 0 && Nat.beq (smoothM % (g * c3)) 0
    set disj3 := [g * a1, g * b1, g * c1].all (fun x =>
        !(listMemBool [g * a2, g * b2, g * c2] x && listMemBool [g * a3, g * b3, g * c3] x))
    set vs0 := listDedup [g * a1, g * b1, g * c1, g * a2, g * b2, g * c2, g * a3, g * b3, g * c3]
    change (if (ok1 && ok2 && ok3 && disj3 && listDisjoint forb vs0) = true then some (vs0, 2) else none) =
      some (vs, dem) at hrow
    cases hcond : (ok1 && ok2 && ok3 && disj3 && listDisjoint forb vs0) with
    | false => rw [hcond] at hrow; simp at hrow
    | true =>
      simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrow
      rcases hrow with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨⟨⟨hok1, hok2⟩, hok3⟩, hdisj3⟩, hforb⟩
      simp only [ok1, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hok1
      simp only [ok2, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hok2
      simp only [ok3, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hok3
      rcases hok1 with ⟨⟨⟨⟨⟨⟨⟨ha1, hab1⟩, hbc1⟩, hc1n⟩, heq1⟩, hma1⟩, hmb1⟩, hmc1⟩
      rcases hok2 with ⟨⟨⟨⟨⟨⟨⟨ha2, hab2⟩, hbc2⟩, hc2n⟩, heq2⟩, hma2⟩, hmb2⟩, hmc2⟩
      rcases hok3 with ⟨⟨⟨⟨⟨⟨⟨ha3, hab3⟩, hbc3⟩, hc3n⟩, heq3⟩, hma3⟩, hmb3⟩, hmc3⟩
      have hnf_raw : ∀ x ∈ [g * a1, g * b1, g * c1, g * a2, g * b2, g * c2, g * a3, g * b3, g * c3],
          x ∉ forb := by
        intro x hx
        exact listDisjoint_sound hforb x (mem_listDedup.2 hx)
      have hv_le : ∀ v ∈ vs0, v ≤ n := by
        intro v hv
        have hv' := mem_listDedup.1 hv
        simp at hv'
        omega
      refine ⟨hv_le, ?_⟩
      have hempty :
          ({g * a1, g * b1, g * c1} : Finset ℕ) ∩ {g * a2, g * b2, g * c2} ∩ {g * a3, g * b3, g * c3} = ∅ := by
        ext x
        constructor
        · intro h
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with ⟨⟨hx1, hx2⟩, hx3⟩
          have h1 : x ∈ [g * a1, g * b1, g * c1] := by simp [hx1]
          have h2 : listMemBool [g * a2, g * b2, g * c2] x = true :=
            listMemBool_iff.2 (by simp [hx2])
          have h3 : listMemBool [g * a3, g * b3, g * c3] x = true :=
            listMemBool_iff.2 (by simp [hx3])
          have hbad := List.all_eq_true.1 hdisj3 x h1
          simp [h2, h3] at hbad
        · intro h; simp at h
      have hs1 : g * a1 ∈ SmoothSet psCur.toFinset n \ forb.toFinset ∧
                 g * b1 ∈ SmoothSet psCur.toFinset n \ forb.toFinset ∧
                 g * c1 ∈ SmoothSet psCur.toFinset n \ forb.toFinset :=
        ⟨hmem_S _ ha1 (by omega) hma1 (hnf_raw _ (by simp)),
         hmem_S _ (by omega) (by omega) hmb1 (hnf_raw _ (by simp)),
         hmem_S _ (by omega) hc1n hmc1 (hnf_raw _ (by simp))⟩
      have hs2 : g * a2 ∈ SmoothSet psCur.toFinset n \ forb.toFinset ∧
                 g * b2 ∈ SmoothSet psCur.toFinset n \ forb.toFinset ∧
                 g * c2 ∈ SmoothSet psCur.toFinset n \ forb.toFinset :=
        ⟨hmem_S _ ha2 (by omega) hma2 (hnf_raw _ (by simp)),
         hmem_S _ (by omega) (by omega) hmb2 (hnf_raw _ (by simp)),
         hmem_S _ (by omega) hc2n hmc2 (hnf_raw _ (by simp))⟩
      have hs3 : g * a3 ∈ SmoothSet psCur.toFinset n \ forb.toFinset ∧
                 g * b3 ∈ SmoothSet psCur.toFinset n \ forb.toFinset ∧
                 g * c3 ∈ SmoothSet psCur.toFinset n \ forb.toFinset :=
        ⟨hmem_S _ ha3 (by omega) hma3 (hnf_raw _ (by simp)),
         hmem_S _ (by omega) (by omega) hmb3 (hnf_raw _ (by simp)),
         hmem_S _ (by omega) hc3n hmc3 (hnf_raw _ (by simp))⟩
      have h3 := triple3_cover_ge_two hcov ⟨ha1, hab1, hbc1, heq1⟩ ⟨ha2, hab2, hbc2, heq2⟩
        ⟨ha3, hab3, hbc3, heq3⟩ hs1 hs2 hs3 hempty
      convert h3 using 2
      ext x
      simp only [vs0, Finset.mem_inter, List.mem_toFinset, mem_listDedup, List.mem_cons,
        List.not_mem_nil, or_false, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        or_assoc]
  | scaledSelf g m =>
    simp only [checkOneRow] at hrow
    cases hcond : (Nat.blt 0 g && Nat.blt 0 m && Nat.blt m n && Nat.ble (g * m) n && Nat.beq (smoothM % g) 0) with
    | false => rw [hcond] at hrow; simp at hrow
    | true =>
      simp only [hcond, ↓reduceIte] at hrow
      set raw := (genSmoothList psCur m).filter (fun s => Nat.ble (ftCur.get d s) m)
      cases hdisj : listDisjoint forb (raw.map (g * ·)) with
      | false => rw [hdisj] at hrow; simp at hrow
      | true =>
        simp only [hdisj, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrow
        rcases hrow with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨hg, hmpos⟩, hmn⟩, hgm⟩, hmg⟩
        have hsg : IsSmooth psCur.toFinset g := hsm g hg hmg
        have hm20 : m < 2 ^ 20 := lt_of_le_of_lt (le_trans (le_of_lt hmn) hnX) hXCur20
        have hv_le : ∀ v ∈ raw.map (g * ·), v ≤ n := by
          intro v hv
          rcases List.mem_map.1 hv with ⟨s, hs, rfl⟩
          have hs_le : s ≤ m := (genSmoothList_sound psCur hpsCur (List.mem_filter.1 hs).1).2
          exact (Nat.mul_le_mul_left g hs_le).trans hgm
        refine ⟨hv_le, ?_⟩
        set C0 : Finset ℕ := raw.toFinset.filter (fun s => g * s ∈ C)
        have hcard_le : C0.card ≤ (C ∩ (raw.map (g * ·)).toFinset).card := by
          have hinj : (C0.image (g * ·)).card = C0.card :=
            Finset.card_image_of_injective C0 (fun x y hxy => Nat.eq_of_mul_eq_mul_left hg hxy)
          rw [← hinj]
          refine Finset.card_le_card ?_
          intro v hv
          rcases Finset.mem_image.1 hv with ⟨s, hs, rfl⟩
          rcases Finset.mem_filter.1 hs with ⟨hsraw, hgsC⟩
          refine Finset.mem_inter.2 ⟨hgsC, ?_⟩
          rw [List.mem_toFinset] at hsraw ⊢
          exact List.mem_map.2 ⟨s, hsraw, rfl⟩
        have hcov0 : IsCoverOn (SmoothSet psCur.toFinset m) C0 := by
          intro a ha b hb c hc ht
          have hc' := mem_smoothSet.1 hc
          have hmem_raw : ∀ s, s ∈ SmoothSet psCur.toFinset m → (s = a ∨ s = b ∨ s = c) → s ∈ raw := by
            intro s hs hpart
            have hs' := mem_smoothSet.1 hs
            have hssm : IsSmooth psCur.toFinset s := ⟨by omega, hs'.2.2⟩
            have hsX : s ≤ XCur := hs'.2.1.trans (le_trans (le_of_lt hmn) hnX)
            have hsin : s ∈ genSmoothList psCur m :=
              genSmoothList_complete psCur hpsCur hm20 hssm hs'.2.1
            have hft_le : ftCur.get d s ≤ m :=
              ftTrie_le_of_triple hpsCur hftCur hssm (lt_of_le_of_lt hsX hXCur20)
                (lt_of_le_of_lt hsX hXCur4) ht hc'.2.1 hpart
            exact List.mem_filter.2 ⟨hsin, by simp [Nat.ble_eq, hft_le]⟩
          have har : a ∈ raw := hmem_raw a ha (Or.inl rfl)
          have hbr : b ∈ raw := hmem_raw b hb (Or.inr (Or.inl rfl))
          have hcr : c ∈ raw := hmem_raw c hc (Or.inr (Or.inr rfl))
          have hnf := listDisjoint_sound hdisj
          have hS_mul : ∀ s, s ∈ SmoothSet psCur.toFinset m → s ∈ raw →
              g * s ∈ SmoothSet psCur.toFinset n \ forb.toFinset := by
            intro s hs hsr
            have hs' := mem_smoothSet.1 hs
            have hgs := isSmooth_mul hsg ⟨by omega, hs'.2.2⟩
            have hgs_le : g * s ≤ n := (Nat.mul_le_mul_left g hs'.2.1).trans hgm
            have hgs_nf : g * s ∉ forb := hnf (g * s) (List.mem_map.2 ⟨s, hsr, rfl⟩)
            rw [Finset.mem_sdiff, mem_smoothSet, List.mem_toFinset]
            exact ⟨⟨by have := hgs.1; omega, hgs_le, hgs.2⟩, hgs_nf⟩
          rcases hcov (g * a) (hS_mul a ha har) (g * b) (hS_mul b hb hbr) (g * c) (hS_mul c hc hcr)
              (isTriple_mul hg ht) with h | h | h
          · exact Or.inl (Finset.mem_filter.2 ⟨List.mem_toFinset.2 har, h⟩)
          · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hbr, h⟩))
          · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hcr, h⟩))
        exact (hCurPrefix m hmn C0 hcov0).trans hcard_le
  | scaledPrev g m =>
    simp only [checkOneRow] at hrow
    cases hcond : (usePrev && Nat.blt 0 g && Nat.blt 0 m && Nat.ble (g * m) n && Nat.beq (smoothM % g) 0) with
    | false => rw [hcond] at hrow; simp at hrow
    | true =>
      simp only [hcond, ↓reduceIte] at hrow
      set m' := min m XPrev
      set raw := (genSmoothList psPrev m').filter (fun s => Nat.ble (ftPrev.get d s) m)
      cases hdisj : listDisjoint forb (raw.map (g * ·)) with
      | false => rw [hdisj] at hrow; simp at hrow
      | true =>
        simp only [hdisj, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrow
        rcases hrow with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨huse, hg⟩, hmpos⟩, hgm⟩, hmg⟩
        have hsg : IsSmooth psCur.toFinset g := hsm g hg hmg
        have hm'20 : m' < 2 ^ 20 := lt_of_le_of_lt (Nat.min_le_right m XPrev) hXPrev20
        have hv_le : ∀ v ∈ raw.map (g * ·), v ≤ n := by
          intro v hv
          rcases List.mem_map.1 hv with ⟨s, hs, rfl⟩
          have hs_le : s ≤ m := (genSmoothList_sound psPrev hpsPrev (List.mem_filter.1 hs).1).2.trans (Nat.min_le_left m XPrev)
          exact (Nat.mul_le_mul_left g hs_le).trans hgm
        refine ⟨hv_le, ?_⟩
        set C0 : Finset ℕ := raw.toFinset.filter (fun s => g * s ∈ C)
        have hcard_le : C0.card ≤ (C ∩ (raw.map (g * ·)).toFinset).card := by
          have hinj : (C0.image (g * ·)).card = C0.card :=
            Finset.card_image_of_injective C0 (fun x y hxy => Nat.eq_of_mul_eq_mul_left hg hxy)
          rw [← hinj]
          refine Finset.card_le_card ?_
          intro v hv
          rcases Finset.mem_image.1 hv with ⟨s, hs, rfl⟩
          rcases Finset.mem_filter.1 hs with ⟨hsraw, hgsC⟩
          refine Finset.mem_inter.2 ⟨hgsC, ?_⟩
          rw [List.mem_toFinset] at hsraw ⊢
          exact List.mem_map.2 ⟨s, hsraw, rfl⟩
        have hcov0 : IsCoverOn (SmoothSet psPrev.toFinset m') C0 := by
          intro a ha b hb c hc ht
          have hc' := mem_smoothSet.1 hc
          have hcm : c ≤ m := hc'.2.1.trans (Nat.min_le_left m XPrev)
          have hmem_raw : ∀ s, s ∈ SmoothSet psPrev.toFinset m' → (s = a ∨ s = b ∨ s = c) → s ∈ raw := by
            intro s hs hpart
            have hs' := mem_smoothSet.1 hs
            have hssm : IsSmooth psPrev.toFinset s := ⟨by omega, hs'.2.2⟩
            have hsX : s ≤ XPrev := hs'.2.1.trans (Nat.min_le_right m XPrev)
            have hsin : s ∈ genSmoothList psPrev m' :=
              genSmoothList_complete psPrev hpsPrev hm'20 hssm hs'.2.1
            have hft_le : ftPrev.get d s ≤ m :=
              ftTrie_le_of_triple hpsPrev (hftPrev huse) hssm (lt_of_le_of_lt hsX hXPrev20)
                (lt_of_le_of_lt hsX hXPrev4) ht hcm hpart
            exact List.mem_filter.2 ⟨hsin, by simp [Nat.ble_eq, hft_le]⟩
          have har : a ∈ raw := hmem_raw a ha (Or.inl rfl)
          have hbr : b ∈ raw := hmem_raw b hb (Or.inr (Or.inl rfl))
          have hcr : c ∈ raw := hmem_raw c hc (Or.inr (Or.inr rfl))
          have hnf := listDisjoint_sound hdisj
          have hS_mul : ∀ s, s ∈ SmoothSet psPrev.toFinset m' → s ∈ raw →
              g * s ∈ SmoothSet psCur.toFinset n \ forb.toFinset := by
            intro s hs hsr
            have hs' := mem_smoothSet.1 hs
            have hsm_cur : IsSmooth psCur.toFinset s := isSmooth_mono hsubP ⟨by omega, hs'.2.2⟩
            have hgs := isSmooth_mul hsg hsm_cur
            have hgs_le : g * s ≤ n :=
              (Nat.mul_le_mul_left g (hs'.2.1.trans (Nat.min_le_left m XPrev))).trans hgm
            have hgs_nf : g * s ∉ forb := hnf (g * s) (List.mem_map.2 ⟨s, hsr, rfl⟩)
            rw [Finset.mem_sdiff, mem_smoothSet, List.mem_toFinset]
            exact ⟨⟨by have := hgs.1; omega, hgs_le, hgs.2⟩, hgs_nf⟩
          rcases hcov (g * a) (hS_mul a ha har) (g * b) (hS_mul b hb hbr) (g * c) (hS_mul c hc hcr)
              (isTriple_mul hg ht) with h | h | h
          · exact Or.inl (Finset.mem_filter.2 ⟨List.mem_toFinset.2 har, h⟩)
          · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hbr, h⟩))
          · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hcr, h⟩))
        rw [← evalStep_eq_min hJPrevValid m]
        exact (hPrevBound m' C0 hcov0).trans hcard_le

lemma packBase_pos : 0 < packBase := by decide

lemma QuadTrie.addPack_wf : ∀ (d k w : ℕ) {t : QuadTrie}, t.WF d → (t.addPack d k w).WF d
  | 0, _, _, _, .empty _ => .leaf _
  | 0, _, _, _, .leaf _ => .leaf _
  | d + 1, k, w, _, .empty _ => by
      simp only [QuadTrie.addPack]
      split_ifs <;> exact .node (by first | exact addPack_wf d (k / 4) w (.empty d) | exact .empty d)
        (by first | exact addPack_wf d (k / 4) w (.empty d) | exact .empty d)
        (by first | exact addPack_wf d (k / 4) w (.empty d) | exact .empty d)
        (by first | exact addPack_wf d (k / 4) w (.empty d) | exact .empty d)
  | d + 1, k, w, _, .node h0 h1 h2 h3 => by
      simp only [QuadTrie.addPack]
      split_ifs <;> exact .node
        (by first | exact addPack_wf d (k / 4) w h0 | exact h0)
        (by first | exact addPack_wf d (k / 4) w h1 | exact h1)
        (by first | exact addPack_wf d (k / 4) w h2 | exact h2)
        (by first | exact addPack_wf d (k / 4) w h3 | exact h3)

lemma QuadTrie.addPackList_wf (d w : ℕ) :
    ∀ (vs : List ℕ) {t : QuadTrie}, t.WF d → (QuadTrie.addPackList d w vs t).WF d
  | [], _, hwf => hwf
  | v :: vs, _, hwf => addPackList_wf d w vs (addPack_wf d v w hwf)

lemma mod_pow4_iff (d b k : ℕ) (_hb : b < 4 ^ (d + 1)) :
    b = k % 4 ^ (d + 1) ↔ b % 4 = k % 4 ∧ b / 4 = (k / 4) % 4 ^ d := by
  have hpow : 4 ^ (d + 1) = 4 * 4 ^ d := by ring
  have hk : k % (4 * 4 ^ d) = k % 4 + 4 * ((k / 4) % 4 ^ d) := by
    have h1 := Nat.div_add_mod k 4
    have h2 := Nat.div_add_mod (k / 4) (4 ^ d)
    have h3 : k = (4 * 4 ^ d) * (k / 4 / 4 ^ d) + (k % 4 + 4 * ((k / 4) % 4 ^ d)) := by
      rw [mul_assoc]; omega
    have hlt : k % 4 + 4 * ((k / 4) % 4 ^ d) < 4 * 4 ^ d := by
      have hm1 : k % 4 < 4 := Nat.mod_lt _ (by decide)
      have hm2 : (k / 4) % 4 ^ d < 4 ^ d := Nat.mod_lt _ (by positivity)
      omega
    calc
      k % (4 * 4 ^ d) = ((4 * 4 ^ d) * (k / 4 / 4 ^ d) + (k % 4 + 4 * ((k / 4) % 4 ^ d))) % (4 * 4 ^ d) := by
        rw [← h3]
      _ = (k % 4 + 4 * ((k / 4) % 4 ^ d)) % (4 * 4 ^ d) := Nat.mul_add_mod _ _ _
      _ = k % 4 + 4 * ((k / 4) % 4 ^ d) := Nat.mod_eq_of_lt hlt
  rw [hpow, hk]
  have hb4 := Nat.div_add_mod b 4
  have hbm : b % 4 < 4 := Nat.mod_lt _ (by decide)
  have hkm : k % 4 < 4 := Nat.mod_lt _ (by decide)
  omega

lemma div_pow4_step (d k : ℕ) : (k / 4) / 4 ^ d = k / 4 ^ (d + 1) := by
  rw [Nat.div_div_eq_div_mul]
  congr 1; ring

lemma QuadTrie.get_addPack :
    ∀ (d k w b : ℕ) {t : QuadTrie}, t.WF d → b < 4 ^ d →
      (t.addPack d k w).get d b = t.get d b + if b = k % 4 ^ d then w * packBase ^ (k / 4 ^ d) else 0
  | 0, k, w, b, _, .empty _, hb => by
      have hb0 : b = 0 := by omega
      subst hb0; simp [QuadTrie.addPack, QuadTrie.get, Nat.mod_one]
  | 0, k, w, b, _, .leaf v, hb => by
      have hb0 : b = 0 := by omega
      subst hb0; simp [QuadTrie.addPack, QuadTrie.get, Nat.mod_one]
  | d + 1, k, w, b, _, .empty _, hb => by
      have hb4 : b / 4 < 4 ^ d := by
        have : 4 ^ (d + 1) = 4 * 4 ^ d := by ring
        omega
      have hkm : k % 4 < 4 := Nat.mod_lt _ (by decide)
      have hbm : b % 4 < 4 := Nat.mod_lt _ (by decide)
      have hiff := mod_pow4_iff d b k hb
      have hdiv := div_pow4_step d k
      have hget_add := get_addPack d (k / 4) w (b / 4) (.empty d) hb4
      rw [QuadTrie.get_empty, Nat.zero_add] at hget_add
      rw [QuadTrie.get_empty, Nat.zero_add]
      simp only [hiff]
      rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with hk | hk | hk | hk <;>
        rcases (show b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 by omega) with hbm' | hbm' | hbm' | hbm' <;>
        simp [QuadTrie.addPack, QuadTrie.get, hk, hbm', hget_add, QuadTrie.get_empty, hdiv]
  | d + 1, k, w, b, _, .node h0 h1 h2 h3, hb => by
      have hb4 : b / 4 < 4 ^ d := by
        have : 4 ^ (d + 1) = 4 * 4 ^ d := by ring
        omega
      have hkm : k % 4 < 4 := Nat.mod_lt _ (by decide)
      have hbm : b % 4 < 4 := Nat.mod_lt _ (by decide)
      have hiff := mod_pow4_iff d b k hb
      have hdiv := div_pow4_step d k
      have hg0 := get_addPack d (k / 4) w (b / 4) h0 hb4
      have hg1 := get_addPack d (k / 4) w (b / 4) h1 hb4
      have hg2 := get_addPack d (k / 4) w (b / 4) h2 hb4
      have hg3 := get_addPack d (k / 4) w (b / 4) h3 hb4
      simp only [hiff]
      rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with hk | hk | hk | hk <;>
        rcases (show b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 by omega) with hbm' | hbm' | hbm' | hbm' <;>
        simp [QuadTrie.addPack, QuadTrie.get, hk, hbm', hg0, hg1, hg2, hg3, hdiv]

lemma checkDigits_zero (D : ℕ) : ∀ M, checkDigits D M 0 = true
  | 0 => rfl
  | _ + 1 => rfl

lemma checkDigits_sound (D : ℕ) :
    ∀ (M : ℕ) (g : ℕ → ℕ),
      (∀ s < M, g s < packBase) →
      checkDigits D M (∑ s ∈ Finset.range M, g s * packBase ^ s) = true →
      ∀ s < M, g s ≤ D
  | 0, _, _, _, _, hs => by omega
  | M + 1, g, hlt, hchk, s, hs => by
      have hsplit : ∑ i ∈ Finset.range (M + 1), g i * packBase ^ i =
          g 0 + packBase * ∑ i ∈ Finset.range M, g (i + 1) * packBase ^ i := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, mul_one, pow_succ', mul_left_comm, ← Finset.mul_sum]
        omega
      rw [hsplit] at hchk
      unfold checkDigits at hchk
      split_ifs at hchk with hz
      · rw [Nat.beq_eq] at hz
        have hsum0 : ∑ i ∈ Finset.range (M + 1), g i * packBase ^ i = 0 := by omega
        have hterm0 : g s * packBase ^ s = 0 :=
          (Finset.sum_eq_zero_iff.1 hsum0) s (Finset.mem_range.2 hs)
        have hpow_pos : 0 < packBase ^ s := pow_pos packBase_pos s
        have hgs0 : g s = 0 := by
          rcases Nat.mul_eq_zero.1 hterm0 with h | h
          · exact h
          · omega
        omega
      · simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
        rcases hchk with ⟨h0le, hrest⟩
        have hg0_lt : g 0 < packBase := hlt 0 (Nat.succ_pos M)
        have hmod : (g 0 + packBase * ∑ i ∈ Finset.range M, g (i + 1) * packBase ^ i) % packBase = g 0 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg0_lt]
        have hdiv : (g 0 + packBase * ∑ i ∈ Finset.range M, g (i + 1) * packBase ^ i) / packBase =
            ∑ i ∈ Finset.range M, g (i + 1) * packBase ^ i := by
          rw [Nat.add_mul_div_left _ _ packBase_pos, Nat.div_eq_of_lt hg0_lt, Nat.zero_add]
        rw [hmod] at h0le
        rw [hdiv] at hrest
        cases s with
        | zero => exact h0le
        | succ s' =>
            exact checkDigits_sound D M (fun i => g (i + 1))
              (fun i hi => hlt (i + 1) (Nat.succ_lt_succ hi)) hrest s' (Nat.lt_of_succ_lt_succ hs)

lemma QuadTrie.allLePack_sound {maxSlot D : ℕ} :
    ∀ {t : QuadTrie}, t.allLePack maxSlot D = true →
      ∀ (d b : ℕ), checkDigits D maxSlot (t.get d b) = true
  | .empty, _, d, b => by rw [QuadTrie.get_empty]; exact checkDigits_zero D maxSlot
  | .leaf v, h, d, b => by
      cases d with
      | zero => simpa [QuadTrie.allLePack, QuadTrie.get] using h
      | succ d => simp [QuadTrie.get, checkDigits_zero]
  | .node c0 c1 c2 c3, h, d, b => by
      simp only [QuadTrie.allLePack, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      cases d with
      | zero => simp [QuadTrie.get, checkDigits_zero]
      | succ d =>
          unfold QuadTrie.get
          rcases (show b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 by omega) with hm | hm | hm | hm
          · simp only [hm]; exact allLePack_sound h0 d (b / 4)
          · simp only [hm]; exact allLePack_sound h1 d (b / 4)
          · simp only [hm]; exact allLePack_sound h2 d (b / 4)
          · simp only [hm]; exact allLePack_sound h3 d (b / 4)

lemma addPack_bucket_sum {n v w : ℕ} (hvn : v ≤ n) {t : QuadTrie} (hwf : t.WF 5)
    {f : ℕ → ℕ}
    (hpack : ∀ b < 1024, t.get 5 b =
      ∑ s ∈ Finset.range (n / 1024 + 1), f (b + 1024 * s) * packBase ^ s) :
    ∀ b < 1024, (t.addPack 5 v w).get 5 b =
      ∑ s ∈ Finset.range (n / 1024 + 1),
        (f (b + 1024 * s) + if b + 1024 * s = v then w else 0) * packBase ^ s := by
  intro b hb
  have hb5 : b < 4 ^ 5 := by norm_num; exact hb
  rw [QuadTrie.get_addPack 5 v w b hwf hb5, hpack b hb]
  have hpow : (4 : ℕ) ^ 5 = 1024 := by norm_num
  rw [hpow]
  have hsum_add :
      ∑ s ∈ Finset.range (n / 1024 + 1), (f (b + 1024 * s) + if b + 1024 * s = v then w else 0) * packBase ^ s =
        (∑ s ∈ Finset.range (n / 1024 + 1), f (b + 1024 * s) * packBase ^ s) +
        (∑ s ∈ Finset.range (n / 1024 + 1), (if b + 1024 * s = v then w * packBase ^ s else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  rw [hsum_add]
  congr 1
  by_cases hbm : b = v % 1024
  · subst hbm
    simp only [↓reduceIte]
    have hsv : v / 1024 ∈ Finset.range (n / 1024 + 1) := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single (v / 1024)]
    · have heq : v % 1024 + 1024 * (v / 1024) = v := by omega
      simp [heq]
    · intro s _ hne
      have hne2 : v % 1024 + 1024 * s ≠ v := by omega
      simp [hne2]
    · intro hnot; exact absurd hsv hnot
  · simp only [hbm, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun s _ => ?_
    have hne : b + 1024 * s ≠ v := by omega
    simp [hne]

lemma addPackList_bucket_inv {n w : ℕ} :
    ∀ (vs : List ℕ), (∀ v ∈ vs, v ≤ n) → ∀ (t : QuadTrie), t.WF 5 →
      ∀ (f : ℕ → ℕ) (sumW : ℕ),
      (∀ x, f x ≤ sumW) →
      (∀ b < 1024, t.get 5 b =
        ∑ s ∈ Finset.range (n / 1024 + 1), f (b + 1024 * s) * packBase ^ s) →
      ∃ f' : ℕ → ℕ,
        (∀ x, f' x ≤ sumW + w * vs.length) ∧
        (∀ x, f x + (if x ∈ vs then w else 0) ≤ f' x) ∧
        (∀ b < 1024, (QuadTrie.addPackList 5 w vs t).get 5 b =
          ∑ s ∈ Finset.range (n / 1024 + 1), f' (b + 1024 * s) * packBase ^ s)
  | [], _, t, _, f, sumW, hf_le, hpack =>
      ⟨f, by simpa using hf_le, by simp, hpack⟩
  | v :: rest, hvs, t, hwf, f, sumW, hf_le, hpack => by
      have hv_le : v ≤ n := hvs v (by simp)
      let f1 : ℕ → ℕ := fun x => f x + if x = v then w else 0
      have hf1_le : ∀ x, f1 x ≤ sumW + w := fun x => by
        dsimp [f1]; split_ifs <;> have := hf_le x <;> omega
      have hpack1 := addPack_bucket_sum (w := w) hv_le hwf hpack
      obtain ⟨f', hf'_le, hf'_ge, hpack'⟩ := addPackList_bucket_inv rest (fun x hx => hvs x (by simp [hx]))
        (t.addPack 5 v w) (QuadTrie.addPack_wf 5 v w hwf) f1 (sumW + w) hf1_le hpack1
      refine ⟨f', ?_, ?_, hpack'⟩
      · intro x
        have := hf'_le x
        simp only [List.length_cons]
        have heq : sumW + w + w * rest.length = sumW + w * (rest.length + 1) := by ring
        omega
      · intro x
        have hstep := hf'_ge x
        dsimp [f1] at hstep
        by_cases hxv : x = v
        · subst hxv; simp only [List.mem_cons, true_or, ↓reduceIte] at *; omega
        · simp only [hxv, ↓reduceIte, Nat.add_zero, List.mem_cons, false_or] at hstep ⊢
          exact hstep

/-- Inductive invariant for `checkRowsLP` using bit-packed depth-5 `QuadTrie` (1024 buckets). -/
lemma checkRowsLP_sound
    {psCur psPrev : List ℕ} (hpsCur : ∀ p ∈ psCur, p.Prime) (hpsPrev : ∀ p ∈ psPrev, p.Prime)
    {smoothM : ℕ} (hM : IsSmooth psCur.toFinset smoothM)
    (hsubP : psPrev.toFinset ⊆ psCur.toFinset)
    {XCur XPrev d n : ℕ} (hXCur20 : XCur < 2 ^ 20) (hXPrev20 : XPrev < 2 ^ 20)
    (hXCur4 : XCur < 4 ^ d) (hXPrev4 : XPrev < 4 ^ d) (hnX : n ≤ XCur)
    {forb : List ℕ}
    {ftCur ftPrev : QuadTrie}
    (hftCur : ∀ x < 4 ^ d, ftCur.get d x = 0 ∨
      (0 < ftCur.get d x ∧ isActiveBound psCur (ftCur.get d x - 1) x = false))
    (hftPrev : usePrev = true → ∀ x < 4 ^ d, ftPrev.get d x = 0 ∨
      (0 < ftPrev.get d x ∧ isActiveBound psPrev (ftPrev.get d x - 1) x = false))
    {jCurPrefix jPrev : List (ℕ × ℕ)}
    (hJPrevValid : jumpListValid XPrev jPrev = true)
    (hCurPrefix : ∀ m < n, ∀ C0, IsCoverOn (SmoothSet psCur.toFinset m) C0 → evalStep jCurPrefix m ≤ C0.card)
    (hPrevBound : ∀ m, ∀ C0, IsCoverOn (SmoothSet psPrev.toFinset m) C0 → evalStep jPrev m ≤ C0.card)
    {C : Finset ℕ} (hCsub : C ⊆ SmoothSet psCur.toFinset n \ forb.toFinset)
    (hcov : IsCoverOn (SmoothSet psCur.toFinset n \ forb.toFinset) C) :
    ∀ (rows : List (RowSpec × ℕ)) (t outT : QuadTrie) (numAcc sumW outNum outSumW : ℕ) (f : ℕ → ℕ),
      t.WF 5 →
      (∀ x, f x ≤ sumW) →
      (∀ b < 1024, t.get 5 b = ∑ s ∈ Finset.range (n / 1024 + 1), f (b + 1024 * s) * packBase ^ s) →
      numAcc ≤ ∑ v ∈ C, f v →
      checkRowsLP d n XPrev forb smoothM psCur psPrev ftCur ftPrev jCurPrefix jPrev usePrev t numAcc sumW rows =
        some (outT, outNum, outSumW) →
      ∃ f' : ℕ → ℕ,
        outT.WF 5 ∧
        (∀ x, f' x ≤ outSumW) ∧
        (∀ b < 1024, outT.get 5 b = ∑ s ∈ Finset.range (n / 1024 + 1), f' (b + 1024 * s) * packBase ^ s) ∧
        outNum ≤ ∑ v ∈ C, f' v
  | [], t, outT, numAcc, sumW, outNum, outSumW, f, hwf, hf_le, hpack, hinv, h => by
      simp only [checkRowsLP, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨f, hwf, hf_le, hpack, hinv⟩
  | (spec, w) :: rest, t, outT, numAcc, sumW, outNum, outSumW, f, hwf, hf_le, hpack, hinv, h => by
      cases spec with
      | triple a b c =>
          unfold checkRowsLP at h
          cases hcond : (Nat.blt 0 a && Nat.blt a b && Nat.blt b c && Nat.ble c n &&
              Nat.beq (a * (b + c)) (b * c) &&
              Nat.beq (smoothM % a) 0 && Nat.beq (smoothM % b) 0 && Nat.beq (smoothM % c) 0 &&
              (forb.isEmpty || (!(listMemBool forb a) && !(listMemBool forb b) && !(listMemBool forb c)))) with
          | false => simp [hcond] at h
          | true =>
              simp only [hcond, ↓reduceIte] at h
              simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hcond
              rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨ha, hab⟩, hbc⟩, hcn⟩, heq⟩, hma⟩, hmb⟩, hmc⟩, hforb⟩
              have hnf : ∀ x, (x = a ∨ x = b ∨ x = c) → x ∉ forb := by
                intro x hx
                rcases Bool.or_eq_true_iff.1 hforb with hemp | hmem
                · cases forb with
                  | nil => simp
                  | cons _ _ => simp at hemp
                · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmem
                  rcases hmem with ⟨⟨hfa, hfb⟩, hfc⟩
                  intro hxin
                  have ht := listMemBool_iff.2 hxin
                  rcases hx with rfl | rfl | rfl
                  · rw [ht] at hfa; simp at hfa
                  · rw [ht] at hfb; simp at hfb
                  · rw [ht] at hfc; simp at hfc
              have hmem_S : ∀ v, 0 < v → v ≤ n → smoothM % v = 0 → v ∉ forb →
                  v ∈ SmoothSet psCur.toFinset n \ forb.toFinset := by
                intro v hv hvn hmod hnot
                have hs := isSmooth_of_mod_eq_zero hM hv hmod
                rw [Finset.mem_sdiff, mem_smoothSet, List.mem_toFinset]
                exact ⟨⟨by omega, hvn, hs.2⟩, hnot⟩
              have haS := hmem_S a ha (by omega) hma (hnf a (Or.inl rfl))
              have hbS := hmem_S b (by omega) (by omega) hmb (hnf b (Or.inr (Or.inl rfl)))
              have hcS := hmem_S c (by omega) hcn hmc (hnf c (Or.inr (Or.inr rfl)))
              have hdem : 1 ≤ (C ∩ ([a, b, c] : List ℕ).toFinset).card := by
                rcases hcov a haS b hbS c hcS ⟨ha, hab, hbc, heq⟩ with hc1 | hc1 | hc1
                · exact Finset.card_pos.2 ⟨a, Finset.mem_inter.2 ⟨hc1, by simp⟩⟩
                · exact Finset.card_pos.2 ⟨b, Finset.mem_inter.2 ⟨hc1, by simp⟩⟩
                · exact Finset.card_pos.2 ⟨c, Finset.mem_inter.2 ⟨hc1, by simp⟩⟩
              have hvs : ∀ v ∈ ([a, b, c] : List ℕ), v ≤ n := by intro v hv; simp at hv; omega
              have hlist_eq : QuadTrie.addPackList 5 w [a, b, c] t =
                  (((t.addPack 5 a w).addPack 5 b w).addPack 5 c w) := rfl
              obtain ⟨f1, hf1_le, hf1_ge, hpack1⟩ :=
                addPackList_bucket_inv [a, b, c] hvs t hwf f sumW hf_le hpack
              rw [hlist_eq] at hpack1
              have hf1_le' : ∀ x, f1 x ≤ sumW + 3 * w := fun x => by
                have := hf1_le x; simp only [List.length_cons, List.length_nil] at this; omega
              have hstep : numAcc + w ≤ ∑ v ∈ C, f1 v := by
                have hsum_w : w * (C ∩ ([a, b, c] : List ℕ).toFinset).card =
                    ∑ v ∈ C, if v ∈ ([a, b, c] : List ℕ) then w else 0 := by
                  have hcap : (C ∩ ([a, b, c] : List ℕ).toFinset).card =
                      (C.filter (fun v => v ∈ ([a, b, c] : List ℕ))).card := by
                    apply congrArg Finset.card
                    ext v; simp [Finset.mem_inter, Finset.mem_filter]
                  rw [mul_comm, hcap, ← smul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
                calc
                  numAcc + w = numAcc + w * 1 := by omega
                  _ ≤ (∑ v ∈ C, f v) + w * (C ∩ ([a, b, c] : List ℕ).toFinset).card :=
                      Nat.add_le_add hinv (Nat.mul_le_mul_left w hdem)
                  _ = ∑ v ∈ C, (f v + if v ∈ ([a, b, c] : List ℕ) then w else 0) := by
                      rw [hsum_w, ← Finset.sum_add_distrib]
                  _ ≤ ∑ v ∈ C, f1 v := Finset.sum_le_sum fun v _ => hf1_ge v
              have hwf1 : (((t.addPack 5 a w).addPack 5 b w).addPack 5 c w).WF 5 :=
                QuadTrie.addPack_wf 5 c w (QuadTrie.addPack_wf 5 b w (QuadTrie.addPack_wf 5 a w hwf))
              exact checkRowsLP_sound hpsCur hpsPrev hM hsubP hXCur20 hXPrev20 hXCur4 hXPrev4 hnX
                hftCur hftPrev hJPrevValid hCurPrefix hPrevBound hCsub hcov
                rest _ outT (numAcc + w) (sumW + 3 * w) outNum outSumW f1 hwf1 hf1_le' hpack1 hstep h
      | kite _ | g3 _ _ _ _ _ _ _ _ _ _ | scaledSelf _ _ | scaledPrev _ _ =>
          change (match checkOneRow d n XPrev forb smoothM psCur psPrev ftCur ftPrev jCurPrefix jPrev usePrev _ with
            | none => none
            | some (vs, dem) =>
                checkRowsLP d n XPrev forb smoothM psCur psPrev ftCur ftPrev jCurPrefix jPrev usePrev
                  (QuadTrie.addPackList 5 w vs t) (numAcc + w * dem) (sumW + w * vs.length) rest) =
            some (outT, outNum, outSumW) at h
          cases hrow : checkOneRow d n XPrev forb smoothM psCur psPrev ftCur ftPrev jCurPrefix jPrev usePrev _ with
          | none => rw [hrow] at h; cases h
          | some p =>
              rcases p with ⟨vs, dem⟩
              rw [hrow] at h
              dsimp only at h
              have hsound := checkOneRow_sound hpsCur hpsPrev hM hsubP hXCur20 hXPrev20 hXCur4 hXPrev4 hnX
                hftCur hftPrev hJPrevValid hCurPrefix hPrevBound hcov hrow
              obtain ⟨f1, hf1_le, hf1_ge, hpack1⟩ :=
                addPackList_bucket_inv vs hsound.1 t hwf f sumW hf_le hpack
              have hstep : numAcc + w * dem ≤ ∑ v ∈ C, f1 v := by
                have hsum_w : w * (C ∩ vs.toFinset).card = ∑ v ∈ C, if v ∈ vs then w else 0 := by
                  have hcap : (C ∩ vs.toFinset).card = (C.filter (fun v => v ∈ vs)).card := by
                    apply congrArg Finset.card
                    ext v; simp [Finset.mem_inter, Finset.mem_filter, List.mem_toFinset]
                  rw [mul_comm, hcap, ← smul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
                calc
                  numAcc + w * dem
                    ≤ (∑ v ∈ C, f v) + w * (C ∩ vs.toFinset).card :=
                        Nat.add_le_add hinv (Nat.mul_le_mul_left w hsound.2)
                  _ = ∑ v ∈ C, (f v + if v ∈ vs then w else 0) := by
                        rw [hsum_w, ← Finset.sum_add_distrib]
                  _ ≤ ∑ v ∈ C, f1 v := Finset.sum_le_sum fun v _ => hf1_ge v
              exact checkRowsLP_sound hpsCur hpsPrev hM hsubP hXCur20 hXPrev20 hXCur4 hXPrev4 hnX
                hftCur hftPrev hJPrevValid hCurPrefix hPrevBound hCsub hcov
                rest (QuadTrie.addPackList 5 w vs t) outT (numAcc + w * dem) (sumW + w * vs.length)
                outNum outSumW f1 (QuadTrie.addPackList_wf 5 w vs hwf) hf1_le hpack1 hstep h

/-- Soundness of a recursive `CertNode` (LP dual or 3-way triple branch). -/
theorem checkCertNode_sound
    {psCur psPrev : List ℕ} (hpsCur : ∀ p ∈ psCur, p.Prime) (hpsPrev : ∀ p ∈ psPrev, p.Prime)
    {smoothM : ℕ} (hM : IsSmooth psCur.toFinset smoothM)
    (hsubP : psPrev.toFinset ⊆ psCur.toFinset)
    {XCur XPrev d n : ℕ} (hXCur20 : XCur < 2 ^ 20) (hXPrev20 : XPrev < 2 ^ 20)
    (hXCur4 : XCur < 4 ^ d) (hXPrev4 : XPrev < 4 ^ d) (hnX : n ≤ XCur)
    {ftCur ftPrev : QuadTrie}
    (hftCur : ∀ x < 4 ^ d, ftCur.get d x = 0 ∨
      (0 < ftCur.get d x ∧ isActiveBound psCur (ftCur.get d x - 1) x = false))
    (hftPrev : usePrev = true → ∀ x < 4 ^ d, ftPrev.get d x = 0 ∨
      (0 < ftPrev.get d x ∧ isActiveBound psPrev (ftPrev.get d x - 1) x = false))
    {jCurPrefix jPrev : List (ℕ × ℕ)}
    (hJPrevValid : jumpListValid XPrev jPrev = true)
    (hCurPrefix : ∀ m < n, ∀ C0, IsCoverOn (SmoothSet psCur.toFinset m) C0 → evalStep jCurPrefix m ≤ C0.card)
    (hPrevBound : ∀ m, ∀ C0, IsCoverOn (SmoothSet psPrev.toFinset m) C0 → evalStep jPrev m ≤ C0.card) :
    ∀ (cert : CertNode) (lb : ℕ) (forb : List ℕ),
      checkCertNode d n XPrev lb forb smoothM psCur psPrev ftCur ftPrev jCurPrefix jPrev usePrev cert = true →
      ∀ C, IsCoverOn (SmoothSet psCur.toFinset n \ forb.toFinset) C → lb ≤ C.card
  | .lp D rows, lb, forb, hcert, C, hcov => by
    unfold checkCertNode at hcert
    cases hrun : checkRowsLP d n XPrev forb smoothM psCur psPrev ftCur ftPrev jCurPrefix jPrev usePrev .empty 0 0 rows with
    | none => simp [hrun] at hcert
    | some p =>
      rcases p with ⟨outT, outNum, outSumW⟩
      simp only [hrun, Bool.and_eq_true, Nat.blt_eq] at hcert
      rcases hcert with ⟨⟨hsumW, hall⟩, hnum⟩
      set S := SmoothSet psCur.toFinset n \ forb.toFinset
      set C' := C ∩ S
      have hC'sub : C' ⊆ S := Finset.inter_subset_right
      have hcov' : IsCoverOn S C' := by
        intro a ha b hb c hc ht
        rcases hcov a ha b hb c hc ht with h | h | h
        · exact Or.inl (Finset.mem_inter.2 ⟨h, ha⟩)
        · exact Or.inr (Or.inl (Finset.mem_inter.2 ⟨h, hb⟩))
        · exact Or.inr (Or.inr (Finset.mem_inter.2 ⟨h, hc⟩))
      obtain ⟨f', _, hf'_le, hpack', hnum_le⟩ :=
        checkRowsLP_sound hpsCur hpsPrev hM hsubP hXCur20 hXPrev20 hXCur4 hXPrev4 hnX
          hftCur hftPrev hJPrevValid hCurPrefix hPrevBound hC'sub hcov'
          rows .empty outT 0 0 outNum outSumW (fun _ => 0) (.empty 5)
          (fun _ => le_rfl) (fun b _ => by simp [QuadTrie.get_empty]) (by simp) hrun
      have hf'_le_D : ∀ v ∈ C', f' v ≤ D := by
        intro v hv
        have hvS := (Finset.mem_sdiff.1 (hC'sub hv)).1
        have hvn : v ≤ n := (mem_smoothSet.1 hvS).2.1
        let b := v % 1024
        let s := v / 1024
        have hb : b < 1024 := Nat.mod_lt _ (by decide)
        have hs : s < n / 1024 + 1 := by omega
        have hchk_b := QuadTrie.allLePack_sound hall 5 b
        rw [hpack' b hb] at hchk_b
        have hle := checkDigits_sound D (n / 1024 + 1) (fun i => f' (b + 1024 * i))
          (fun i _ => lt_of_le_of_lt (hf'_le _) hsumW) hchk_b s hs
        have hveq : b + 1024 * s = v := by omega
        rwa [hveq] at hle
      have hsum_le : ∑ v ∈ C', f' v ≤ D * C'.card := by
        calc
          ∑ v ∈ C', f' v ≤ ∑ _v ∈ C', D := Finset.sum_le_sum hf'_le_D
          _ = C'.card * D := by simp
          _ = D * C'.card := mul_comm _ _
      have hlt : D * (lb - 1) < D * C'.card := lt_of_lt_of_le hnum (hnum_le.trans hsum_le)
      have h1 : lb - 1 < C'.card := Nat.lt_of_mul_lt_mul_left hlt
      have hcard : C'.card ≤ C.card := Finset.card_le_card Finset.inter_subset_left
      omega
  | .branch a b c subA subB subC, lb, forb, hcert, C, hcov => by
    unfold checkCertNode at hcert
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hcert
    rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hab⟩, hbc⟩, hcn⟩, heq⟩, hma⟩, hmb⟩, hmc⟩, hdisj⟩, hA⟩, hB⟩, hC⟩
    have hnf := listDisjoint_sound hdisj
    have hmem_S : ∀ v, 0 < v → v ≤ n → smoothM % v = 0 → v ∉ forb →
        v ∈ SmoothSet psCur.toFinset n \ forb.toFinset := by
      intro v hv hvn hmod hnot
      have hs := isSmooth_of_mod_eq_zero hM hv hmod
      rw [Finset.mem_sdiff, mem_smoothSet, List.mem_toFinset]
      exact ⟨⟨by omega, hvn, hs.2⟩, hnot⟩
    have herase_eq : ∀ x, (SmoothSet psCur.toFinset n \ forb.toFinset).erase x =
        SmoothSet psCur.toFinset n \ (x :: forb).toFinset := by
      intro x; ext y
      simp only [Finset.mem_erase, Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, not_or]
      tauto
    refine branch3_cover_ge hcov
      (hmem_S a ha (by omega) hma (hnf a (by simp)))
      (hmem_S b (by omega) (by omega) hmb (hnf b (by simp)))
      (hmem_S c (by omega) hcn hmc (hnf c (by simp)))
      ⟨ha, hab, hbc, heq⟩ ?_ ?_ ?_
    · intro C' hcov'
      rw [herase_eq a] at hcov'
      exact checkCertNode_sound hpsCur hpsPrev hM hsubP hXCur20 hXPrev20 hXCur4 hXPrev4 hnX
        hftCur hftPrev hJPrevValid hCurPrefix hPrevBound
        subA (lb - 1) (a :: forb) hA C' hcov'
    · intro C' hcov'
      rw [herase_eq b] at hcov'
      exact checkCertNode_sound hpsCur hpsPrev hM hsubP hXCur20 hXPrev20 hXCur4 hXPrev4 hnX
        hftCur hftPrev hJPrevValid hCurPrefix hPrevBound
        subB (lb - 1) (b :: forb) hB C' hcov'
    · intro C' hcov'
      rw [herase_eq c] at hcov'
      exact checkCertNode_sound hpsCur hpsPrev hM hsubP hXCur20 hXPrev20 hXCur4 hXPrev4 hnX
        hftCur hftPrev hJPrevValid hCurPrefix hPrevBound
        subC (lb - 1) (c :: forb) hC C' hcov'

end CertVerifier

/-! ## Causal Jump Verification and Inductive Level Transitions -/
section LevelTransition

/-- Disjoint partition of `SmoothSet (insert p P) n` into `SmoothSet P n` and `p * SmoothSet (insert p P) (n / p)`. -/
lemma cover_card_ge_split_prime {P : Finset ℕ} (_hP : ∀ q ∈ P, q.Prime)
    {p : ℕ} (hp : p.Prime) (hpP : p ∉ P) {n b₁ b₂ : ℕ} {C : Finset ℕ}
    (hcov : IsCoverOn (SmoothSet (insert p P) n) C)
    (hb₁ : ∀ C₁, IsCoverOn (SmoothSet P n) C₁ → b₁ ≤ C₁.card)
    (hb₂ : ∀ C₂, IsCoverOn (SmoothSet (insert p P) (n / p)) C₂ → b₂ ≤ C₂.card) :
    b₁ + b₂ ≤ C.card := by
  set S₁ := SmoothSet P n
  set S₂ := (SmoothSet (insert p P) (n / p)).image (p * ·)
  have hS₁_sub : S₁ ⊆ SmoothSet (insert p P) n := by
    intro x hx
    rw [mem_smoothSet] at hx ⊢
    exact ⟨hx.1, hx.2.1, fun q hq => Finset.mem_insert_of_mem (hx.2.2 q hq)⟩
  have hS₂_sub : S₂ ⊆ SmoothSet (insert p P) n := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨s, hs, rfl⟩
    rw [mem_smoothSet] at hs ⊢
    refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_pos hp.pos (by omega)).ne',
      (Nat.mul_le_mul_left p hs.2.1).trans (Nat.mul_div_le n p), ?_⟩
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    rcases hq.1.dvd_mul.1 hq.2.1 with hqp | hqs
    · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq.1 hp).1 hqp
      exact heq ▸ Finset.mem_insert_self p P
    · exact hs.2.2 q (Nat.mem_primeFactors.2 ⟨hq.1, hqs, by omega⟩)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.1 hx2 with ⟨s, _, rfl⟩
    have hx1' := mem_smoothSet.1 hx1
    have hp_in : p ∈ (p * s).primeFactors :=
      Nat.mem_primeFactors.2 ⟨hp, dvd_mul_right p s, by omega⟩
    exact hpP (hx1'.2.2 p hp_in)
  have hcov1 : IsCoverOn S₁ (C ∩ S₁) := by
    intro a ha b hb c hc ht
    rcases hcov a (hS₁_sub ha) b (hS₁_sub hb) c (hS₁_sub hc) ht with h | h | h
    · exact Or.inl (Finset.mem_inter.2 ⟨h, ha⟩)
    · exact Or.inr (Or.inl (Finset.mem_inter.2 ⟨h, hb⟩))
    · exact Or.inr (Or.inr (Finset.mem_inter.2 ⟨h, hc⟩))
  set C₂ := (SmoothSet (insert p P) (n / p)).filter (fun s => p * s ∈ C)
  have hcov2 : IsCoverOn (SmoothSet (insert p P) (n / p)) C₂ := by
    intro a ha b hb c hc ht
    have hma : p * a ∈ SmoothSet (insert p P) n := hS₂_sub (Finset.mem_image.2 ⟨a, ha, rfl⟩)
    have hmb : p * b ∈ SmoothSet (insert p P) n := hS₂_sub (Finset.mem_image.2 ⟨b, hb, rfl⟩)
    have hmc : p * c ∈ SmoothSet (insert p P) n := hS₂_sub (Finset.mem_image.2 ⟨c, hc, rfl⟩)
    rcases hcov (p * a) hma (p * b) hmb (p * c) hmc (isTriple_mul hp.pos ht) with h | h | h
    · exact Or.inl (Finset.mem_filter.2 ⟨ha, h⟩)
    · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨hb, h⟩))
    · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨hc, h⟩))
  have hC2_card : C₂.card ≤ (C ∩ S₂).card := by
    have hinj : (C₂.image (p * ·)).card = C₂.card :=
      Finset.card_image_of_injective C₂ (fun x y hxy => Nat.eq_of_mul_eq_mul_left hp.pos hxy)
    rw [← hinj]
    refine Finset.card_le_card ?_
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨s, hs, rfl⟩
    rcases Finset.mem_filter.1 hs with ⟨hsS, hpsC⟩
    exact Finset.mem_inter.2 ⟨hpsC, Finset.mem_image.2 ⟨s, hsS, rfl⟩⟩
  have hdisjC : Disjoint (C ∩ S₁) (C ∩ S₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hunion_sub : (C ∩ S₁) ∪ (C ∩ S₂) ⊆ C :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  calc
    b₁ + b₂ ≤ (C ∩ S₁).card + C₂.card := Nat.add_le_add (hb₁ _ hcov1) (hb₂ _ hcov2)
    _ ≤ (C ∩ S₁).card + (C ∩ S₂).card := Nat.add_le_add_left hC2_card _
    _ = ((C ∩ S₁) ∪ (C ∩ S₂)).card := (Finset.card_union_of_disjoint hdisjC).symm
    _ ≤ C.card := Finset.card_le_card hunion_sub

lemma evalStepAux_append_singleton {acc a v : ℕ} :
    ∀ (J : List (ℕ × ℕ)), (∀ av ∈ J, av.1 < a) →
      ∀ m, evalStepAux acc (J ++ [(a, v)]) m =
        if m < a then evalStepAux acc J m else v
  | [], _, m => by
    simp only [List.nil_append, evalStepAux]
    by_cases h : m < a
    · have hb : Nat.blt m a = true := Nat.blt_eq.mpr h
      simp [h, hb]
    · have hb : Nat.blt m a = false := by
        cases hc : Nat.blt m a with
        | false => rfl
        | true => exact absurd (Nat.blt_eq.mp hc) h
      simp [h, hb]
  | (a₀, v₀) :: rest, hlt, m => by
    simp only [List.cons_append, evalStepAux]
    have ha0 : a₀ < a := hlt (a₀, v₀) (by simp)
    have hrest : ∀ av ∈ rest, av.1 < a := fun av hav => hlt av (by simp [hav])
    by_cases h1 : m < a₀
    · have h2 : m < a := lt_trans h1 ha0
      have hb1 : Nat.blt m a₀ = true := Nat.blt_eq.mpr h1
      simp [h2, hb1]
    · have hb1 : Nat.blt m a₀ = false := by
        cases hc : Nat.blt m a₀ with
        | false => rfl
        | true => exact absurd (Nat.blt_eq.mp hc) h1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      exact evalStepAux_append_singleton rest hrest m

lemma evalStep_append_singleton {a v : ℕ} {J : List (ℕ × ℕ)} (hlt : ∀ av ∈ J, av.1 < a) (m : ℕ) :
    evalStep (J ++ [(a, v)]) m = if m < a then evalStep J m else v :=
  evalStepAux_append_singleton J hlt m

lemma checkJumpsAux_sound
    {psPrev : List ℕ} (hpsPrev : ∀ q ∈ psPrev, q.Prime)
    {p : ℕ} (hp : p.Prime) (hp_not : p ∉ psPrev)
    {smoothM : ℕ} (hM : IsSmooth (p :: psPrev).toFinset smoothM)
    {XCur XPrev d : ℕ} (hXCur20 : XCur < 2 ^ 20) (hXPrev20 : XPrev < 2 ^ 20)
    (hXCur4 : XCur < 4 ^ d) (hXPrev4 : XPrev < 4 ^ d)
    {ftCur ftPrev : QuadTrie}
    (hftCur : ∀ x < 4 ^ d, ftCur.get d x = 0 ∨
      (0 < ftCur.get d x ∧ isActiveBound (p :: psPrev) (ftCur.get d x - 1) x = false))
    (hftPrev : usePrev = true → ∀ x < 4 ^ d, ftPrev.get d x = 0 ∨
      (0 < ftPrev.get d x ∧ isActiveBound psPrev (ftPrev.get d x - 1) x = false))
    {jPrev : List (ℕ × ℕ)}
    (hJPrevValid : jumpListValid XPrev jPrev = true)
    (hPrevBound : ∀ m, ∀ C0, IsCoverOn (SmoothSet psPrev.toFinset m) C0 → evalStep jPrev m ≤ C0.card) :
    ∀ (restJ curPrefix : List (ℕ × ℕ)) (certs : List (ℕ × CertNode)) (prevA prevV : ℕ),
      jumpListValidAux prevA prevV XCur restJ = true →
      (∀ av ∈ curPrefix, av.1 ≤ prevA) →
      (∀ m, ∀ C, IsCoverOn (SmoothSet (p :: psPrev).toFinset m) C → evalStep curPrefix m ≤ C.card) →
      checkJumpsAux p d XPrev smoothM (p :: psPrev) psPrev ftCur ftPrev jPrev usePrev curPrefix restJ certs = true →
      ∀ m, ∀ C, IsCoverOn (SmoothSet (p :: psPrev).toFinset m) C →
        evalStep (curPrefix ++ restJ) m ≤ C.card
  | [], curPrefix, _, _, _, _, _, hPref, _, m, C, hcov => by
    simpa using hPref m C hcov
  | (a, v) :: restJ, curPrefix, certs, prevA, prevV, hval, hleA, hPref, hchk, m, C, hcov => by
    have hpsCur : ∀ q ∈ p :: psPrev, q.Prime := by
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq'
      · exact hp
      · exact hpsPrev q hq'
    have hsubP : psPrev.toFinset ⊆ (p :: psPrev).toFinset := by
      intro q hq; simp [Finset.mem_insert, hq]
    have hpP : p ∉ psPrev.toFinset := by simpa using hp_not
    simp only [jumpListValidAux, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hval
    rcases hval with ⟨⟨⟨hprevA_a, haX⟩, _⟩, hval_rest⟩
    have hpref_lt : ∀ av ∈ curPrefix, av.1 < a := fun av hav =>
      lt_of_le_of_lt (hleA av hav) hprevA_a
    have hnew_le : ∀ av ∈ curPrefix ++ [(a, v)], av.1 ≤ a := by
      intro av hav
      rcases List.mem_append.1 hav with h1 | h2
      · exact le_of_lt (hpref_lt av h1)
      · simp only [List.mem_singleton] at h2; subst h2; exact le_rfl
    have hstep_bound : (∀ C0, IsCoverOn (SmoothSet (p :: psPrev).toFinset a) C0 → v ≤ C0.card) →
        ∀ m', ∀ C', IsCoverOn (SmoothSet (p :: psPrev).toFinset m') C' →
          evalStep (curPrefix ++ [(a, v)]) m' ≤ C'.card := by
      intro hvC m' C' hcov'
      rw [evalStep_append_singleton hpref_lt m']
      split_ifs with hlt
      · exact hPref m' C' hcov'
      · have ham : a ≤ m' := Nat.le_of_not_lt hlt
        have hsubS : SmoothSet (p :: psPrev).toFinset a ⊆ SmoothSet (p :: psPrev).toFinset m' := by
          intro x hx
          rw [mem_smoothSet] at hx ⊢
          exact ⟨hx.1, hx.2.1.trans ham, hx.2.2⟩
        have hcovA : IsCoverOn (SmoothSet (p :: psPrev).toFinset a) C' :=
          fun x hx y hy z hz ht => hcov' x (hsubS hx) y (hsubS hy) z (hsubS hz) ht
        exact hvC C' hcovA
    unfold checkJumpsAux at hchk
    dsimp only at hchk
    split_ifs at hchk with hrec
    · rw [Nat.ble_eq] at hrec
      have hvC : ∀ C0, IsCoverOn (SmoothSet (p :: psPrev).toFinset a) C0 → v ≤ C0.card := by
        intro C0 hcov0
        rw [List.toFinset_cons] at hcov0
        have hsplit := cover_card_ge_split_prime (fun q hq => hpsPrev q (List.mem_toFinset.1 hq))
          hp hpP hcov0 (hPrevBound a) (fun C2 hcov2 => by
            rw [← List.toFinset_cons] at hcov2
            exact hPref (a / p) C2 hcov2)
        exact hrec.trans hsplit
      have hih := checkJumpsAux_sound hpsPrev hp hp_not hM hXCur20 hXPrev20 hXCur4 hXPrev4
        hftCur hftPrev hJPrevValid hPrevBound
        restJ (curPrefix ++ [(a, v)]) certs a v hval_rest hnew_le (hstep_bound hvC) hchk m C hcov
      simpa [List.append_assoc] using hih
    · cases certs with
      | nil => simp at hchk
      | cons hd restC =>
        rcases hd with ⟨cn, cert⟩
        dsimp only at hchk
        cases hcc : (Nat.beq cn a &&
            checkCertNode d a XPrev v [] smoothM (p :: psPrev) psPrev ftCur ftPrev curPrefix jPrev usePrev cert) with
        | false => simp [hcc] at hchk
        | true =>
          simp only [hcc, ↓reduceIte] at hchk
          simp only [Bool.and_eq_true, Nat.beq_eq] at hcc
          rcases hcc with ⟨hcn_eq, hcert⟩
          subst cn
          have hvC : ∀ C0, IsCoverOn (SmoothSet (p :: psPrev).toFinset a) C0 → v ≤ C0.card := by
            intro C0 hcov0
            have hcov0' : IsCoverOn (SmoothSet (p :: psPrev).toFinset a \ ([] : List ℕ).toFinset) C0 := by
              simpa using hcov0
            exact checkCertNode_sound hpsCur hpsPrev hM hsubP hXCur20 hXPrev20 hXCur4 hXPrev4 haX
              hftCur hftPrev hJPrevValid
              (fun m' _ C' hcov' => hPref m' C' hcov') hPrevBound cert v [] hcert C0 hcov0'
          have hih := checkJumpsAux_sound hpsPrev hp hp_not hM hXCur20 hXPrev20 hXCur4 hXPrev4
            hftCur hftPrev hJPrevValid hPrevBound
            restJ (curPrefix ++ [(a, v)]) restC a v hval_rest hnew_le (hstep_bound hvC) hchk m C hcov
          simpa [List.append_assoc] using hih

/-- Well-founded priority-recurrence extension of `L` to all `n : ℕ`. -/
def extendRec (p X : ℕ) (Lprev : ℕ → ℕ) (jP jC : List (ℕ × ℕ)) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      if hp : 2 ≤ p then
        have : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
        let d := if n + 1 ≤ X then evalStep jC (n + 1) - evalStep jP (n + 1) - evalStep jC ((n + 1) / p) else 0
        Lprev (n + 1) + extendRec p X Lprev jP jC ((n + 1) / p) + d
      else 0
termination_by n => n

def deltaOfJumps (p X : ℕ) (jP jC : List (ℕ × ℕ)) (n : ℕ) : ℕ :=
  if 1 ≤ n ∧ n ≤ X then evalStep jC n - evalStep jP n - evalStep jC (n / p) else 0

lemma extendRec_eq {p X : ℕ} (hp : p.Prime) (Lprev : ℕ → ℕ) (hL0 : Lprev 0 = 0)
    (jP jC : List (ℕ × ℕ)) (n : ℕ) :
    extendRec p X Lprev jP jC n =
      Lprev n + extendRec p X Lprev jP jC (n / p) + deltaOfJumps p X jP jC n := by
  cases n with
  | zero =>
    simp [extendRec, deltaOfJumps, hL0]
  | succ m =>
    conv_lhs => unfold extendRec
    have h2 : 2 ≤ p := hp.two_le
    simp only [h2, ↓reduceDIte, deltaOfJumps]
    have h1 : 1 ≤ m + 1 := Nat.succ_pos m
    simp [h1]

/-- Verified smooth-block lower bound state after processing primes `ps`. -/
structure LevelState where
  ps : List ℕ
  X : ℕ
  jumps : List (ℕ × ℕ)
  L : ℕ → ℕ
  hPrimes : ∀ p ∈ ps, p.Prime
  hNodup : ps.Nodup
  hX20 : X < 2 ^ 20
  hJumpValid : jumpListValid X jumps = true
  hL_zero : L 0 = 0
  hL_eq : ∀ n ≤ X, L n = evalStep jumps n
  hCover : ∀ n C, IsCoverOn (SmoothSet ps.toFinset n) C → L n ≤ C.card

/-- Base state `ps = []`, `L = 0`. -/
def levelState_zero (X : ℕ) (hX20 : X < 2 ^ 20) : LevelState where
  ps := []
  X := X
  jumps := []
  L := fun _ => 0
  hPrimes := fun _ h => by simp at h
  hNodup := List.nodup_nil
  hX20 := hX20
  hJumpValid := rfl
  hL_zero := rfl
  hL_eq := fun _ _ => rfl
  hCover := fun _ _ _ => Nat.zero_le _

/-- Master one-step level transition theorem:
    From a single kernel check `checkLevel ... = some mass`, constructs the next `LevelState`,
    proves the EXACT finite-`N` telescoping identity, AND proves the asymptotic density lower bound! -/
theorem levelState_step (prev : LevelState) {p XCur d K mass : ℕ}
    (hp : p.Prime) (hp_not : p ∉ prev.ps)
    (hX_le : XCur ≤ prev.X) (hXd : XCur < 4 ^ d) (hXpd : prev.X < 4 ^ d) (hK : 0 < K)
    {jC inactPrev inactCur : List (ℕ × ℕ)} {usePrev : Bool} {certs : List (ℕ × CertNode)}
    (hchk : checkLevel prev.ps p prev.X XCur d K prev.jumps jC inactPrev inactCur usePrev certs = some mass) :
    ∃ (cur : LevelState) (Δ : ℕ → ℕ) (mReal : ℝ),
      cur.ps = p :: prev.ps ∧
      cur.X = XCur ∧
      cur.jumps = jC ∧
      (∀ N, ∑ q ∈ RoughSet cur.ps.toFinset N, cur.L (N / q) =
        (∑ r ∈ RoughSet prev.ps.toFinset N, prev.L (N / r)) +
        (∑ r ∈ RoughSet prev.ps.toFinset N, Δ (N / r))) ∧
      Tendsto (fun N : ℕ => (∑ r ∈ RoughSet prev.ps.toFinset N, (Δ (N / r) : ℝ)) / (N : ℝ))
        atTop (𝓝 mReal) ∧
      coprimeDensity prev.ps.toFinset * ((mass : ℝ) / (K : ℝ)) ≤ mReal := by
  unfold checkLevel at hchk
  cases hJV : jumpListValid XCur jC with
  | false => simp [hJV] at hchk
  | true =>
    simp only [hJV, ↓reduceIte] at hchk
    cases hM : mergeCheck p XCur K prev.jumps jC with
    | none => simp [hM] at hchk
    | some mass' =>
      simp only [hM] at hchk
      cases hFC : buildFtTrie (p :: prev.ps) d inactCur with
      | none => simp [hFC] at hchk
      | some ftCur =>
        simp only [hFC] at hchk
        cases hFP : (if usePrev then buildFtTrie prev.ps d inactPrev else some .empty) with
        | none => simp [hFP] at hchk
        | some ftPrev =>
          simp only [hFP] at hchk
          cases hJumps : checkJumpsAux p d prev.X (smoothProd XCur (p :: prev.ps)) (p :: prev.ps) prev.ps
              ftCur ftPrev prev.jumps usePrev [] jC certs with
          | false => simp only [hJumps, Bool.false_eq_true, ↓reduceIte] at hchk; cases hchk
          | true =>
            simp only [hJumps, ↓reduceIte, Option.some.injEq] at hchk
            subst hchk
            have hXCur20 : XCur < 2 ^ 20 := lt_of_le_of_lt hX_le prev.hX20
            have hpsCur : ∀ q ∈ p :: prev.ps, q.Prime := by
              intro q hq
              rcases List.mem_cons.1 hq with rfl | hq'
              · exact hp
              · exact prev.hPrimes q hq'
            have hSmoothM : IsSmooth (p :: prev.ps).toFinset (smoothProd XCur (p :: prev.ps)) :=
              smoothProd_smooth XCur (p :: prev.ps) hpsCur
            have hftCur_s := (buildFtTrie_sound hFC).2
            have hftPrev_s : usePrev = true → ∀ x < 4 ^ d, ftPrev.get d x = 0 ∨
                (0 < ftPrev.get d x ∧ isActiveBound prev.ps (ftPrev.get d x - 1) x = false) := by
              intro huse
              simp only [huse, ↓reduceIte] at hFP
              exact (buildFtTrie_sound hFP).2
            have hPrevBound : ∀ m C0, IsCoverOn (SmoothSet prev.ps.toFinset m) C0 →
                evalStep prev.jumps m ≤ C0.card := by
              intro m C0 hcov0
              rw [← evalStep_eq_min prev.hJumpValid m]
              have hm_le : min m prev.X ≤ prev.X := Nat.min_le_right m prev.X
              rw [← prev.hL_eq (min m prev.X) hm_le]
              have hsubS : SmoothSet prev.ps.toFinset (min m prev.X) ⊆ SmoothSet prev.ps.toFinset m := by
                intro x hx
                rw [mem_smoothSet] at hx ⊢
                exact ⟨hx.1, hx.2.1.trans (Nat.min_le_left m prev.X), hx.2.2⟩
              exact prev.hCover (min m prev.X) C0
                (fun a ha b hb c hc ht => hcov0 a (hsubS ha) b (hsubS hb) c (hsubS hc) ht)
            have hJumps_s : ∀ m C, IsCoverOn (SmoothSet (p :: prev.ps).toFinset m) C →
                evalStep jC m ≤ C.card := by
              have h1 := checkJumpsAux_sound prev.hPrimes hp hp_not hSmoothM hXCur20 prev.hX20 hXd hXpd
                hftCur_s hftPrev_s
                prev.hJumpValid hPrevBound jC [] certs 0 0 hJV (fun _ h => by simp at h)
                (fun _ _ _ => Nat.zero_le _) hJumps
              simpa using h1
            have hMerge := mergeCheck_sound hp.pos hK hM
            set Lcur := extendRec p XCur prev.L prev.jumps jC
            set Δ := deltaOfJumps p XCur prev.jumps jC
            have hLcur_rec : ∀ n, Lcur n = prev.L n + Lcur (n / p) + Δ n :=
              extendRec_eq hp prev.L prev.hL_zero prev.jumps jC
            have hLcur_zero : Lcur 0 = 0 := by simp [Lcur, extendRec]
            have hLcur_eq : ∀ n ≤ XCur, Lcur n = evalStep jC n := by
              intro n
              induction n using Nat.strong_induction_on with
              | ind n ih =>
                intro hnX
                rcases Nat.eq_zero_or_pos n with rfl | hnpos
                · rw [hLcur_zero]; exact (evalStep_zero hJV).symm
                · rw [hLcur_rec n]
                  have hdiv_lt : n / p < n := Nat.div_lt_self hnpos hp.one_lt
                  have h1 : prev.L n = evalStep prev.jumps n := prev.hL_eq n (hnX.trans hX_le)
                  have h2 : Lcur (n / p) = evalStep jC (n / p) := ih (n / p) hdiv_lt (le_of_lt hdiv_lt |>.trans hnX)
                  have h3 : evalStep prev.jumps n + evalStep jC (n / p) ≤ evalStep jC n :=
                    hMerge.1 n hnpos hnX
                  have hn1 : 1 ≤ n := hnpos
                  have hΔ : Δ n = evalStep jC n - evalStep prev.jumps n - evalStep jC (n / p) := by
                    simp [Δ, deltaOfJumps, hn1, hnX]
                  rw [h1, h2, hΔ]
                  omega
            have hLcur_cov : ∀ n C, IsCoverOn (SmoothSet (p :: prev.ps).toFinset n) C → Lcur n ≤ C.card := by
              intro n
              induction n using Nat.strong_induction_on with
              | ind n ih =>
                intro C hcov
                by_cases hnX : n ≤ XCur
                · rw [hLcur_eq n hnX]
                  exact hJumps_s n C hcov
                · have hnpos : 0 < n := by omega
                  have hΔ0 : Δ n = 0 := by simp [Δ, deltaOfJumps, hnX]
                  rw [hLcur_rec n, hΔ0, add_zero]
                  rw [List.toFinset_cons] at hcov
                  have hpP : p ∉ prev.ps.toFinset := by simpa using hp_not
                  exact cover_card_ge_split_prime
                    (fun q hq => prev.hPrimes q (List.mem_toFinset.1 hq))
                    hp hpP hcov (prev.hCover n)
                    (fun C2 hcov2 => by
                      rw [← List.toFinset_cons] at hcov2
                      exact ih (n / p) (Nat.div_lt_self hnpos hp.one_lt) C2 hcov2)
            let cur : LevelState := {
              ps := p :: prev.ps
              X := XCur
              jumps := jC
              L := Lcur
              hPrimes := hpsCur
              hNodup := List.nodup_cons.2 ⟨hp_not, prev.hNodup⟩
              hX20 := hXCur20
              hJumpValid := hJV
              hL_zero := hLcur_zero
              hL_eq := hLcur_eq
              hCover := hLcur_cov
            }
            set mReal : ℝ :=
              coprimeDensity prev.ps.toFinset *
                ∑ x ∈ Finset.Icc 1 XCur, (Δ x : ℝ) * ((1 : ℝ) / x - (1 : ℝ) / (x + 1))
            refine ⟨cur, Δ, mReal, rfl, rfl, rfl, ?_, ?_, ?_⟩
            · intro N
              have hpP : p ∉ prev.ps.toFinset := by simpa using hp_not
              have htel := step_telescope
                (fun q hq => prev.hPrimes q (List.mem_toFinset.1 hq))
                hp hpP prev.L Lcur Δ hLcur_rec hLcur_zero N
              simpa [cur, List.toFinset_cons, Finset.sum_add_distrib] using htel
            · exact tendsto_rough_delta_sum prev.ps.toFinset
                (fun q hq => prev.hPrimes q (List.mem_toFinset.1 hq))
                XCur Δ (by simp [Δ, deltaOfJumps]) (fun n hn => by simp [Δ, deltaOfJumps, Nat.not_le.2 hn])
            · have hrho_nn : 0 ≤ coprimeDensity prev.ps.toFinset := by
                unfold coprimeDensity
                refine Finset.prod_nonneg fun q hq => ?_
                have hqp : q.Prime := prev.hPrimes q (List.mem_toFinset.1 hq)
                have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
                have hinv : (1 : ℝ) / q ≤ 1 := (div_le_one (by positivity)).2 hq1
                linarith
              refine mul_le_mul_of_nonneg_left ?_ hrho_nn
              refine hMerge.2.trans_eq ?_
              refine Finset.sum_congr rfl fun x hx => ?_
              have hx' := Finset.mem_Icc.1 hx
              simp [Δ, deltaOfJumps, hx'.1, hx'.2]

end LevelTransition

end Erdos302

end
