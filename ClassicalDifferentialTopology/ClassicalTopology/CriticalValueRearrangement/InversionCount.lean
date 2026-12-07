import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

open Set

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.Inversion

variable {α : Type*} {S : Set α}

open ClassicalTopology in
def inversionSet (hS : S.Finite) (v : α → ℝ) (k : α → ℕ) : Finset (α × α) :=
  (hS.toFinset ×ˢ hS.toFinset).filter fun xy => v xy.1 < v xy.2 ∧ k xy.2 < k xy.1

def inversionCount (hS : S.Finite) (v : α → ℝ) (k : α → ℕ) : ℕ := (inversionSet hS v k).card

variable {hS : S.Finite} {v : α → ℝ} {k : α → ℕ}

lemma mem_inversionSet {x y : α} : (x, y) ∈ inversionSet hS v k ↔ x ∈ S ∧ y ∈ S ∧ v x < v y ∧ k y < k x := by
  classical
  simp only [inversionSet, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset]
  tauto

theorem le_of_inversionCount_eq_zero (h : inversionCount hS v k = 0) {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : v x < v y) : k x ≤ k y := by
  by_contra hk
  have hmem : (x, y) ∈ inversionSet hS v k := mem_inversionSet.2 ⟨hx, hy, hxy, not_le.1 hk⟩
  rw [inversionCount, Finset.card_eq_zero] at h
  rw [h] at hmem
  exact Finset.notMem_empty _ hmem

theorem exists_adjacent_inversion (h : inversionCount hS v k ≠ 0) :
    ∃ x ∈ S, ∃ y ∈ S, v x < v y ∧ k y < k x ∧ ∀ z ∈ S, ¬ (v x < v z ∧ v z < v y) := by
  have hne : (inversionSet hS v k).Nonempty := Finset.card_ne_zero.1 h
  obtain ⟨⟨x, y⟩, hmem, hmin⟩ := (inversionSet hS v k).exists_min_image (fun xy => v xy.2 - v xy.1) hne
  obtain ⟨hx, hy, hxy, hk⟩ := mem_inversionSet.1 hmem
  refine ⟨x, hx, y, hy, hxy, hk, fun z hz ⟨h1, h2⟩ => ?_⟩
  rcases lt_or_ge (k z) (k x) with hzx | hzx
  · have := hmin (x, z) (mem_inversionSet.2 ⟨hx, hz, h1, hzx⟩)
    simp only at this; linarith
  · have := hmin (z, y) (mem_inversionSet.2 ⟨hz, hy, h2, lt_of_lt_of_le hk hzx⟩)
    simp only at this; linarith

theorem inversionCount_swap_add_one (hv : InjOn v S) {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : v x < v y)
    (hk : k y < k x) (hadj : ∀ z ∈ S, ¬ (v x < v z ∧ v z < v y)) {v' : α → ℝ}
    (hv' : ∀ z ∈ S, z ≠ x → z ≠ y → v' z = v z) (hyx : v' y < v' x)
    (hgap : ∀ z ∈ S, z ≠ x → z ≠ y → (v z < v x → v z < v' y ∧ v z < v' x) ∧ (v y < v z → v' x < v z ∧ v' y < v z)) :
    inversionCount hS v' k + 1 = inversionCount hS v k := by
  classical
  have hne : x ≠ y := fun h => by rw [h] at hxy; exact lt_irrefl _ hxy
  have dich : ∀ z ∈ S, z ≠ x → z ≠ y → v z < v x ∨ v y < v z := by
    intro z hz hzx hzy
    rcases lt_trichotomy (v z) (v x) with h | h | h
    · exact Or.inl h
    · exact absurd (hv hz hx h) hzx
    · rcases lt_trichotomy (v z) (v y) with h' | h' | h'
      · exact absurd ⟨h, h'⟩ (hadj z hz)
      · exact absurd (hv hz hy h') hzy
      · exact Or.inr h'
  have cmp : ∀ z ∈ S, z ≠ x → z ≠ y → ∀ c, (c = x ∨ c = y) →
      ((v' z < v' c ↔ v z < v c) ∧ (v' c < v' z ↔ v c < v z)) := by
    intro z hz hzx hzy c hc
    have hvz := hv' z hz hzx hzy
    rcases dich z hz hzx hzy with h | h
    · have h2 := (hgap z hz hzx hzy).1 h
      have hzy' : v z < v y := h.trans hxy
      rcases hc with rfl | rfl
      · refine ⟨⟨fun _ => h, fun _ => by rw [hvz]; exact h2.2⟩, ⟨fun h' => ?_, fun h' => absurd h (not_lt.2 h'.le)⟩⟩
        rw [hvz] at h'; exact absurd h2.2 (not_lt.2 h'.le)
      · refine ⟨⟨fun _ => hzy', fun _ => by rw [hvz]; exact h2.1⟩, ⟨fun h' => ?_, fun h' => absurd hzy' (not_lt.2 h'.le)⟩⟩
        rw [hvz] at h'; exact absurd h2.1 (not_lt.2 h'.le)
    · have h2 := (hgap z hz hzx hzy).2 h
      have hxz : v x < v z := hxy.trans h
      rcases hc with rfl | rfl
      · refine ⟨⟨fun h' => ?_, fun h' => absurd hxz (not_lt.2 h'.le)⟩, ⟨fun _ => hxz, fun _ => by rw [hvz]; exact h2.1⟩⟩
        rw [hvz] at h'; exact absurd h2.1 (not_lt.2 h'.le)
      · refine ⟨⟨fun h' => ?_, fun h' => absurd h (not_lt.2 h'.le)⟩, ⟨fun _ => h, fun _ => by rw [hvz]; exact h2.2⟩⟩
        rw [hvz] at h'; exact absurd h2.2 (not_lt.2 h'.le)
  have rel_iff : ∀ z ∈ S, ∀ w ∈ S, (z, w) ≠ (x, y) →
      ((v' z < v' w ∧ k w < k z) ↔ (v z < v w ∧ k w < k z)) := by
    intro z hz w hw hne'
    by_cases hz' : z = x ∨ z = y
    · by_cases hw' : w = x ∨ w = y
      · rcases hz' with rfl | rfl <;> rcases hw' with rfl | rfl
        · simp
        · exact absurd rfl hne'
        · constructor
          · rintro ⟨-, h⟩; exact absurd hk (not_lt.2 h.le)
          · rintro ⟨h, -⟩; exact absurd hxy (not_lt.2 h.le)
        · simp
      · push Not at hw'
        exact and_congr_left' (cmp w hw hw'.1 hw'.2 z hz').2
    · push Not at hz'
      by_cases hw' : w = x ∨ w = y
      · exact and_congr_left' (cmp z hz hz'.1 hz'.2 w hw').1
      · push Not at hw'
        rw [hv' z hz hz'.1 hz'.2, hv' w hw hw'.1 hw'.2]
  have key : inversionSet hS v' k = (inversionSet hS v k).erase (x, y) := by
    ext ⟨z, w⟩
    simp only [Finset.mem_erase, mem_inversionSet]
    constructor
    · rintro ⟨hz, hw, h1, h2⟩
      have hne' : (z, w) ≠ (x, y) := by
        rintro ⟨⟩; exact absurd h1 (not_lt.2 hyx.le)
      exact ⟨hne', hz, hw, (rel_iff z hz w hw hne').1 ⟨h1, h2⟩⟩
    · rintro ⟨hne', hz, hw, h1, h2⟩
      exact ⟨hz, hw, (rel_iff z hz w hw hne').2 ⟨h1, h2⟩⟩
  rw [inversionCount, inversionCount, key, Finset.card_erase_of_mem (mem_inversionSet.2 ⟨hx, hy, hxy, hk⟩)]
  have : 0 < (inversionSet hS v k).card := Finset.card_pos.2 ⟨_, mem_inversionSet.2 ⟨hx, hy, hxy, hk⟩⟩
  omega

theorem exists_isolating_interval (hS : S.Finite) (hv : InjOn v S) (h01 : ∀ z ∈ S, v z ∈ Ioo (0 : ℝ) 1) {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (hadj : ∀ z ∈ S, ¬ (v x < v z ∧ v z < v y)) :
    ∃ a₀ b₀ : ℝ, 0 < a₀ ∧ a₀ < v x ∧ v y < b₀ ∧ b₀ < 1 ∧ ∀ z ∈ S, v z ∈ Ioo a₀ b₀ → z = x ∨ z = y := by
  classical
  set below : Finset ℝ := insert 0 ((hS.toFinset.filter fun z => v z < v x).image v) with hbelow
  set above : Finset ℝ := insert 1 ((hS.toFinset.filter fun z => v y < v z).image v) with habove
  have hbne : below.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hane : above.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  set m := below.max' hbne with hm
  set m' := above.min' hane with hm'
  have hm_lt : m < v x := by
    have : ∀ r ∈ below, r < v x := by
      intro r hr
      rw [hbelow, Finset.mem_insert] at hr
      rcases hr with rfl | hr
      · exact (h01 x hx).1
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hr
        exact (Finset.mem_filter.1 hz).2
    exact this m (Finset.max'_mem _ _)
  have hm'_gt : v y < m' := by
    have : ∀ r ∈ above, v y < r := by
      intro r hr
      rw [habove, Finset.mem_insert] at hr
      rcases hr with rfl | hr
      · exact (h01 y hy).2
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hr
        exact (Finset.mem_filter.1 hz).2
    exact this m' (Finset.min'_mem _ _)
  have hm0 : 0 ≤ m := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hm'1 : m' ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  refine ⟨(m + v x) / 2, (v y + m') / 2, by linarith, by linarith, by linarith, by linarith, fun z hz hzI => ?_⟩
  by_contra hne
  push Not at hne
  rcases lt_trichotomy (v z) (v x) with h | h | h
  · have : v z ≤ m := Finset.le_max' _ _ (by
      rw [hbelow, Finset.mem_insert]; right
      exact Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨hS.mem_toFinset.2 hz, h⟩, rfl⟩)
    linarith [hzI.1]
  · exact hne.1 (hv hz hx h)
  · rcases lt_trichotomy (v z) (v y) with h' | h' | h'
    · exact hadj z hz ⟨h, h'⟩
    · exact hne.2 (hv hz hy h')
    · have : m' ≤ v z := Finset.min'_le _ _ (by
        rw [habove, Finset.mem_insert]; right
        exact Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨hS.mem_toFinset.2 hz, h'⟩, rfl⟩)
      linarith [hzI.2]

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.Inversion
