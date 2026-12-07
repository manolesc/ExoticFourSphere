import MonopoleEquations.NeckMetricEstimates.IsSmoothNearCalculus
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations

open IsSmoothNearCalculus

variable {ι E A B D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
  [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem HasUniformDerivBounds.bilinear {k : ℕ} {S : ι → Set E} {w w' : ι → ℝ} {g : ι → E → A} {h : ι → E → B}
    (L : A →L[ℝ] B →L[ℝ] D) (hg : HasUniformDerivBounds k S w g) (hh : HasUniformDerivBounds k S w' h) :
    HasUniformDerivBounds k S (fun i => w i * w' i) fun i x => L (g i x) (h i x) := by
  obtain ⟨h1, C, hC, h2⟩ := hg
  obtain ⟨h1', C', hC', h2'⟩ := hh
  refine ⟨fun i x hx => isSmoothNear_bilinear (h1 i x hx) (h1' i x hx) L, ‖L‖ * 2 ^ k * (C * C'),
    by positivity, fun i x hx j hj => ?_⟩
  obtain ⟨U, hUo, hxU, hU⟩ := exists_isOpen_contDiffOn_of_isSmoothNear (h1 i x hx)
  obtain ⟨U', hUo', hxU', hU'⟩ := exists_isOpen_contDiffOn_of_isSmoothNear (h1' i x hx)
  have hV := hUo.inter hUo'
  have e := L.norm_iteratedFDerivWithin_le_of_bilinear (hU.mono inter_subset_left)
    (hU'.mono inter_subset_right) hV.uniqueDiffOn ⟨hxU, hxU'⟩ (natCast_le_infty j)
  rw [iteratedFDerivWithin_of_isOpen j hV ⟨hxU, hxU'⟩] at e
  simp only [iteratedFDerivWithin_of_isOpen _ hV ⟨hxU, hxU'⟩] at e
  have p0 : 0 ≤ C * w i := (norm_nonneg _).trans (h2 i x hx 0 (Nat.zero_le _))
  have p0' : 0 ≤ C' * w' i := (norm_nonneg _).trans (h2' i x hx 0 (Nat.zero_le _))
  have hs : ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * ‖iteratedFDeriv ℝ m (g i) x‖ *
      ‖iteratedFDeriv ℝ (j - m) (h i) x‖ ≤ 2 ^ j * ((C * w i) * (C' * w' i)) := by
    calc _ ≤ ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * ((C * w i) * (C' * w' i)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmj : m ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul (h2 i x hx m (hmj.trans hj)) (h2' i x hx (j - m) ((Nat.sub_le _ _).trans hj))
            (norm_nonneg _) p0
      _ = 2 ^ j * ((C * w i) * (C' * w' i)) := by
          rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose j
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
  calc _ ≤ _ := e
    _ ≤ ‖L‖ * (2 ^ j * ((C * w i) * (C' * w' i))) := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ ≤ ‖L‖ * (2 ^ k * ((C * w i) * (C' * w' i))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2j (mul_nonneg p0 p0'))
          (norm_nonneg _)
    _ = ‖L‖ * 2 ^ k * (C * C') * (w i * w' i) := by ring

theorem HasUniformDerivBounds.succ_iff {k : ℕ} {S : ι → Set E} {w : ι → ℝ} (g : ι → E → A) :
    HasUniformDerivBounds (k + 1) S w g ↔ HasUniformDerivBounds 0 S w g ∧ HasUniformDerivBounds k S w fun i => fderiv ℝ (g i) := by
  constructor
  · rintro ⟨h1, C, hC, h2⟩
    refine ⟨⟨h1, C, hC, fun i x hx j hj => h2 i x hx j (hj.trans (Nat.zero_le _))⟩,
      fun i x hx => isSmoothNear_fderiv (h1 i x hx), C, hC, fun i x hx j hj => ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact h2 i x hx (j + 1) (Nat.succ_le_succ hj)
  · rintro ⟨⟨h1, C, hC, h2⟩, -, C', hC', h2'⟩
    refine ⟨h1, C + C', add_nonneg hC hC', fun i x hx j hj => ?_⟩
    have p0 : 0 ≤ C * w i := (norm_nonneg _).trans (h2 i x hx 0 le_rfl)
    have p0' : 0 ≤ C' * w i := (norm_nonneg _).trans (h2' i x hx 0 (Nat.zero_le _))
    rw [add_mul]
    rcases j with _ | m
    · linarith [h2 i x hx 0 le_rfl]
    · rw [← norm_iteratedFDeriv_fderiv]
      linarith [h2' i x hx m (Nat.le_of_succ_le_succ hj)]

end MonopoleEquations
