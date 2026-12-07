import MonopoleEquations.QuotientGluingModel.FaceRotationInverses
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient Filter
noncomputable section
namespace MonopoleEquations.FaceFoldingNormalization
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

theorem exp_neg_half_depth_add_eq_div (r : ℝ) : Real.exp (-g.depth / 2 - -r) = g.expNegDepth / Real.exp (-g.depth / 2 - r) := by
  rw [GluingData.expNegDepth, ← Real.exp_sub]; congr 1; ring

theorem fromNormalized_horizontalGluingMap (p : ComplexTwoSpace) : g.fromNormalized .horizontalNegDeck (horizontalGluingMap p) = g.normalizedHorizontalGluingMap (g.fromNormalized .horizontal p) := by
  have hq := expNegDepth_ne_zero g
  refine Prod.ext ?_ rfl
  simp only [GluingData.fromNormalized, horizontalGluingMap, GluingData.normalizedHorizontalGluingMap, map_mul, conj_ofReal]
  rcases eq_or_ne p.1 0 with h | h
  · simp [h]
  · have : conj p.1 ≠ 0 := (map_ne_zero _).mpr h
    field_simp

theorem fromNormalized_verticalGluingMap (p : ComplexTwoSpace) (h2 : p.2 ≠ 0) : g.fromNormalized .vertical (verticalGluingMap p) = g.normalizedVerticalGluingMap (g.fromNormalized .verticalInvDeck p) := by
  refine Prod.ext ?_ rfl
  simp only [GluingData.fromNormalized, verticalGluingMap, GluingData.normalizedVerticalGluingMap, neckProfileAtZero_one_sub_inv _ h2, exp_neg_half_depth_add_eq_div]
  have hE : ((Real.exp (-g.depth / 2 - neckProfileAtInfinity p.2) : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, ofReal_eq_zero]; exact (Real.exp_pos _).ne'
  push_cast
  rcases eq_or_ne p.1 0 with h | h
  · simp [h]
  · field_simp

theorem fromNormalized_verticalFoldingMap (D : TubeFace) (hD : D = .verticalDeck ∨ D = .verticalInv) (p : ComplexTwoSpace) : g.fromNormalized D (verticalFoldingMap p) = g.normalizedVerticalFoldingMap (g.fromNormalized D p) := by
  have hE : ((Real.exp (-g.depth / 2 - neckProfileAtZero p.2) : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, ofReal_eq_zero]; exact (Real.exp_pos _).ne'
  rcases hD with rfl | rfl <;>
  · refine Prod.ext ?_ rfl
    simp only [GluingData.fromNormalized, verticalFoldingMap, GluingData.normalizedVerticalFoldingMap, neckProfileAtZero_one_sub_conj, exp_neg_half_depth_add_eq_div, map_mul, conj_ofReal]
    push_cast
    rcases eq_or_ne p.1 0 with h | h
    · simp [h]
    · have : conj p.1 ≠ 0 := (map_ne_zero _).mpr h
      field_simp

theorem fromNormalized_horizontalDeck_of_near_one (hP : g.CutoffProfileProperties) (p : ComplexTwoSpace) (h : ‖p.2 - 1‖ ≤ cutoffRadius) :
    g.fromNormalized .horizontalDeck p = (-(p.1 * g.expNegDepth ^ 3 / localCoordAtOne p.2), p.2) := by
  simp only [GluingData.fromNormalized, hP.cutoffOneSub_eq_neg_localCoordAtOne _ h, div_neg]

end MonopoleEquations.FaceFoldingNormalization
