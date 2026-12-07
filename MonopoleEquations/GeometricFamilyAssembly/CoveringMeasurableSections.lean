import Mathlib
open Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FrameCarryingCovering

variable {α Y : Type*} [MeasurableSpace α]

def HasMeasurableSections (ψ : α → Y) (B : Set α) : Prop :=
  ∀ R ⊆ B, MeasurableSet R → ∃ D ⊆ R, MeasurableSet D ∧ InjOn ψ D ∧ ψ '' R ⊆ ψ '' D

open Classical in
def chosenSection (ψ : α → Y) (B : Set α) (hS : HasMeasurableSections ψ B) (R : Set α) : Set α :=
  if h : R ⊆ B ∧ MeasurableSet R then Classical.choose (hS R h.1 h.2) else ∅

theorem chosenSection_subset_measurable_injOn {ψ : α → Y} {B : Set α} (hS : HasMeasurableSections ψ B) {R : Set α} (h1 : R ⊆ B)
    (h2 : MeasurableSet R) : chosenSection ψ B hS R ⊆ R ∧ MeasurableSet (chosenSection ψ B hS R) ∧
      InjOn ψ (chosenSection ψ B hS R) ∧ ψ '' R ⊆ ψ '' chosenSection ψ B hS R := by
  have h : R ⊆ B ∧ MeasurableSet R := ⟨h1, h2⟩
  rw [chosenSection, dif_pos h]
  obtain ⟨hD, hm⟩ := Classical.choose_spec (hS R h.1 h.2)
  exact ⟨hD, hm⟩

noncomputable def remainderAfterSections (ψ : α → Y) (B : Set α) (hS : HasMeasurableSections ψ B) : ℕ → Set α
  | 0 => B
  | i + 1 => remainderAfterSections ψ B hS i \ chosenSection ψ B hS (remainderAfterSections ψ B hS i)

theorem remainderAfterSections_subset_measurableSet {ψ : α → Y} {B : Set α} (hB : MeasurableSet B) (hS : HasMeasurableSections ψ B) :
    ∀ i, remainderAfterSections ψ B hS i ⊆ B ∧ MeasurableSet (remainderAfterSections ψ B hS i)
  | 0 => ⟨subset_rfl, hB⟩
  | i + 1 => by
    obtain ⟨h1, h2⟩ := remainderAfterSections_subset_measurableSet hB hS i
    obtain ⟨_, h4, _, _⟩ := chosenSection_subset_measurable_injOn hS h1 h2
    exact ⟨sdiff_subset.trans h1, h2.diff h4⟩

theorem remainderAfterSections_antitone {ψ : α → Y} {B : Set α} (hS : HasMeasurableSections ψ B) {i j : ℕ} (hij : i ≤ j) :
    remainderAfterSections ψ B hS j ⊆ remainderAfterSections ψ B hS i := by
  induction hij with
  | refl => exact subset_rfl
  | step _ ih => exact sdiff_subset.trans ih

theorem exists_injOn_cover_of_encard_fiber_le {ψ : α → Y} {B : Set α} (hB : MeasurableSet B) (hS : HasMeasurableSections ψ B) (n : ℕ)
    (hm : ∀ y, (B ∩ ψ ⁻¹' {y}).encard ≤ n) :
    ∃ D : ℕ → Set α, (∀ j, D j ⊆ B ∧ MeasurableSet (D j) ∧ InjOn ψ (D j)) ∧
      B ⊆ ⋃ j ∈ Finset.range n, D j := by
  set R := remainderAfterSections ψ B hS
  set D : ℕ → Set α := fun j => chosenSection ψ B hS (R j)
  have hR := remainderAfterSections_subset_measurableSet hB hS
  have hD : ∀ j, D j ⊆ R j ∧ MeasurableSet (D j) ∧ InjOn ψ (D j) ∧ ψ '' R j ⊆ ψ '' D j :=
    fun j => chosenSection_subset_measurable_injOn hS (hR j).1 (hR j).2
  refine ⟨D, fun j => ⟨(hD j).1.trans (hR j).1, (hD j).2.1, (hD j).2.2.1⟩, ?_⟩
  intro x hx
  by_contra hcon
  simp only [mem_iUnion, Finset.mem_range, not_exists] at hcon
  have hxR : ∀ i ≤ n, x ∈ R i := by
    intro i
    induction i with
    | zero => intro _; exact hx
    | succ i ih =>
      intro hi
      exact ⟨ih (by omega), fun h => hcon i (by omega) h⟩
  have hy : ∀ j, ∃ y, j < n → y ∈ D j ∧ ψ y = ψ x := by
    intro j
    by_cases hj : j < n
    · have : ψ x ∈ ψ '' R j := ⟨x, hxR j hj.le, rfl⟩
      obtain ⟨y, hy1, hy2⟩ := (hD j).2.2.2 this
      exact ⟨y, fun _ => ⟨hy1, hy2⟩⟩
    · exact ⟨x, fun h => absurd h hj⟩
  choose y hy using hy
  have hyD : ∀ j, j < n → y j ∈ D j := fun j hj => (hy j hj).1
  have hyψ : ∀ j, j < n → ψ (y j) = ψ x := fun j hj => (hy j hj).2
  have hdisj : ∀ j k, j < k → ∀ z ∈ D j, z ∉ D k := by
    intro j k hjk z hz hz'
    have h1 : z ∈ R (j + 1) := remainderAfterSections_antitone hS (Nat.succ_le_of_lt hjk) ((hD k).1 hz')
    exact h1.2 hz
  let g : Fin (n + 1) → α := fun i => if h : (i : ℕ) < n then y i else x
  have hg : Function.Injective g := by
    intro a b hab
    simp only [g] at hab
    apply Fin.ext
    by_cases ha : (a : ℕ) < n <;> by_cases hb : (b : ℕ) < n
    · rw [dif_pos ha, dif_pos hb] at hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hdisj _ _ h _ (hyD _ ha) (hab ▸ hyD _ hb)
      · exact hdisj _ _ h _ (hyD _ hb) (hab ▸ hyD _ ha)
    · rw [dif_pos ha, dif_neg hb] at hab
      exact absurd (hab ▸ hyD _ ha) (hcon _ ha)
    · rw [dif_neg ha, dif_pos hb] at hab
      exact absurd (hab.symm ▸ hyD _ hb) (hcon _ hb)
    · omega
  have hsub : range g ⊆ B ∩ ψ ⁻¹' {ψ x} := by
    rintro _ ⟨i, rfl⟩
    simp only [g]
    split_ifs with h
    · exact ⟨(hD _).1.trans (hR _).1 (hyD _ h), hyψ _ h⟩
    · exact ⟨hx, rfl⟩
  have h1 := (encard_le_encard hsub).trans (hm (ψ x))
  have h2 := hg.encard_range.trans h1
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h2
  norm_cast at h2
  omega

theorem exists_measure_le_mul_of_subset_biUnion {μ : Measure α} (D : ℕ → Set α) {B : Set α} {n : ℕ} (hn : 0 < n)
    (hB : B ⊆ ⋃ j ∈ Finset.range n, D j) : ∃ j, μ B ≤ n * μ (D j) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.range n) (fun j => μ (D j))
    ⟨0, Finset.mem_range.2 hn⟩
  refine ⟨j, ?_⟩
  calc μ B ≤ μ (⋃ j ∈ Finset.range n, D j) := measure_mono hB
    _ ≤ ∑ k ∈ Finset.range n, μ (D k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, μ (D j) := Finset.sum_le_sum hj
    _ = n * μ (D j) := by simp

end FrameCarryingCovering
end MonopoleEquations
