import Mathlib
open Relation
namespace MonopoleEquations.RescaledTreeConvergence
variable {n : ℕ} {par : Fin n → Option (Fin n)}

abbrev IsDescendant (par : Fin n → Option (Fin n)) (w v : Fin n) : Prop :=
  ReflTransGen (fun a b => par a = some b) w v

theorem le_of_isDescendant (h : ∀ v u, par v = some u → u < v) {w v : Fin n} (hb : IsDescendant par w v) : v ≤ w := by
  induction hb with
  | refl => exact le_rfl
  | tail _ hc ih => exact (h _ _ hc).le.trans ih

theorem exists_root_isDescendant (h : ∀ v u, par v = some u → u < v) (u : Fin n) :
    ∃ m, par m = none ∧ IsDescendant par u m := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    cases hu : par u with
    | none => exact ⟨u, hu, .refl⟩
    | some u' =>
      obtain ⟨m, hm, hb⟩ := ih u' (h _ _ hu)
      exact ⟨m, hm, .head hu hb⟩

theorem eq_or_exists_child_of_isDescendant {w v : Fin n} (hb : IsDescendant par w v) : w = v ∨ ∃ m, par m = some v ∧ IsDescendant par w m := by
  rcases hb.cases_tail with h | ⟨m, h1, h2⟩
  · exact .inl h.symm
  · exact .inr ⟨m, h2, h1⟩

theorem isDescendant_or_exists_distinct_siblings (h : ∀ v u, par v = some u → u < v) (c u : Fin n) :
    IsDescendant par c u ∨ IsDescendant par u c ∨
      ∃ m1 m2, m1 ≠ m2 ∧ par m1 = par m2 ∧ IsDescendant par c m1 ∧ IsDescendant par u m2 := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    cases hc : par c with
    | none =>
      obtain ⟨m, hm, hb⟩ := exists_root_isDescendant h u
      by_cases e : c = m
      · exact .inr (.inl (e ▸ hb))
      · exact .inr (.inr ⟨c, m, e, hc.trans hm.symm, .refl, hb⟩)
    | some c1 =>
      rcases ih c1 (h _ _ hc) with h1 | h1 | ⟨m1, m2, hne, hp, h1, h2⟩
      · exact .inl (.head hc h1)
      · rcases eq_or_exists_child_of_isDescendant h1 with rfl | ⟨m, hm, hb⟩
        · exact .inl (.single hc)
        · by_cases e : c = m
          · exact .inr (.inl (e ▸ hb))
          · exact .inr (.inr ⟨c, m, e, hc.trans hm.symm, .refl, hb⟩)
      · exact .inr (.inr ⟨m1, m2, hne, hp, .head hc h1, h2⟩)

theorem isDescendant_or_isDescendant_of_common_descendant {w a b : Fin n} (ha : IsDescendant par w a) (hb : IsDescendant par w b) : IsDescendant par a b ∨ IsDescendant par b a :=
  ReflTransGen.total_of_right_unique
    (fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2)) ha hb

theorem eq_of_isDescendant_of_parent_eq (h : ∀ v u, par v = some u → u < v) {w a b v : Fin n} (ha : IsDescendant par w a)
    (hb : IsDescendant par w b) (pa : par a = some v) (pb : par b = some v) : a = b := by
  have key : ∀ a b, par a = some v → par b = some v → IsDescendant par a b → a = b := by
    intro a b pa pb hab
    rcases hab.cases_head with e | ⟨c, hc, hcb⟩
    · exact e
    · have : c = v := Option.some.inj (hc.symm.trans pa)
      subst this
      exact absurd (le_of_isDescendant h hcb) (not_le.2 (h _ _ pb))
  rcases isDescendant_or_isDescendant_of_common_descendant ha hb with h1 | h1
  · exact key _ _ pa pb h1
  · exact (key _ _ pb pa h1).symm

open Classical in
noncomputable def subtreeMass (par : Fin n → Option (Fin n)) (μ : Fin n → ℝ) (c : Fin n) : ℝ :=
  ∑ w, if IsDescendant par w c then μ w else 0

theorem subtreeMass_nonneg {μ : Fin n → ℝ} (hμ : ∀ v, 0 ≤ μ v) (c) : 0 ≤ subtreeMass par μ c :=
  Finset.sum_nonneg fun w _ => by split_ifs; exacts [hμ w, le_rfl]

theorem add_sum_children_le_subtreeMass (h : ∀ v u, par v = some u → u < v) {μ : Fin n → ℝ} (hμ : ∀ v, 0 ≤ μ v) (c) :
    μ c + ∑ k, (if par k = some c then subtreeMass par μ k else 0) ≤ subtreeMass par μ c := by
  classical
  have e1 : ∑ k, (if par k = some c then subtreeMass par μ k else 0) =
      ∑ w, ∑ k, if par k = some c ∧ IsDescendant par w k then μ w else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : par k = some c
    · simp only [hk, true_and, if_true, subtreeMass]
    · simp [hk]
  have e2 : μ c = ∑ w, if w = c then μ w else 0 := by simp
  rw [e1, e2, ← Finset.sum_add_distrib, subtreeMass]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hex : ∃ k, par k = some c ∧ IsDescendant par w k
  · obtain ⟨k, hk, hw⟩ := hex
    have hne : w ≠ c := by
      rintro rfl
      exact absurd (le_of_isDescendant h hw) (not_le.2 (h _ _ hk))
    rw [Finset.sum_eq_single k, if_neg hne, if_pos ⟨hk, hw⟩, if_pos (hw.tail hk), zero_add]
    · intro b _ hb
      exact if_neg fun hh => hb (eq_of_isDescendant_of_parent_eq h hh.2 hw hh.1 hk)
    · simp
  · rw [Finset.sum_eq_zero fun k _ => if_neg fun hh => hex ⟨k, hh⟩, add_zero]
    by_cases e : w = c
    · subst e; simp [ReflTransGen.refl]
    · rw [if_neg e]; split_ifs; exacts [hμ w, le_rfl]

theorem exists_isDescendant_le_weight (h : ∀ v u, par v = some u → u < v) {μ : Fin n → ℝ} {ε : ℝ}
    (hs : ∀ v, ε ≤ μ v ∨ ∃ c c', c ≠ c' ∧ par c = some v ∧ par c' = some v) (v : Fin n) :
    ∃ w, IsDescendant par w v ∧ ε ≤ μ w := by
  induction v using WellFoundedGT.induction with
  | ind v ih =>
    rcases hs v with h1 | ⟨c, _, _, hc, _⟩
    · exact ⟨v, .refl, h1⟩
    · obtain ⟨w, hw, hε⟩ := ih c (h _ _ hc)
      exact ⟨w, hw.tail hc, hε⟩

theorem subtreeMass_add_le_of_isDescendant (h : ∀ v u, par v = some u → u < v) {μ : Fin n → ℝ} (hμ : ∀ v, 0 ≤ μ v) {ε : ℝ}
    (hs : ∀ v, ε ≤ μ v ∨ ∃ c c', c ≠ c' ∧ par c = some v ∧ par c' = some v) {c m : Fin n}
    (hb : IsDescendant par c m) (hne : c ≠ m) : subtreeMass par μ c + ε ≤ subtreeMass par μ m := by
  classical
  obtain ⟨w, hw, hw', hε⟩ : ∃ w, IsDescendant par w m ∧ ¬ IsDescendant par w c ∧ ε ≤ μ w := by
    rcases hs m with h1 | ⟨k, k', hkk, hk, hk'⟩
    · exact ⟨m, .refl, fun hh => hne (le_antisymm (le_of_isDescendant h hh) (le_of_isDescendant h hb)), h1⟩
    · rcases eq_or_exists_child_of_isDescendant hb with e | ⟨j, hj, hcj⟩
      · exact absurd e hne
      · obtain ⟨k, hk, hkj⟩ : ∃ k, par k = some m ∧ k ≠ j := by
          by_cases e : k = j
          · exact ⟨k', hk', fun e' => hkk (e.trans e'.symm)⟩
          · exact ⟨k, hk, e⟩
        obtain ⟨w, hw, hε⟩ := exists_isDescendant_le_weight h hs k
        exact ⟨w, hw.tail hk, fun hh => hkj (eq_of_isDescendant_of_parent_eq h hw (hh.trans hcj) hk hj), hε⟩
  have e2 : μ w = ∑ x, if x = w then μ x else 0 := by simp
  refine le_trans (add_le_add le_rfl hε) ?_
  rw [e2, subtreeMass, subtreeMass, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases e : x = w
  · subst e; simp [hw, hw']
  · by_cases hx : IsDescendant par x c
    · simp [e, hx, hx.trans hb]
    · simp only [e, hx, if_false, add_zero]; split_ifs; exacts [hμ x, le_rfl]

end MonopoleEquations.RescaledTreeConvergence
