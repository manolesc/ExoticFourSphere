import MonopoleEquations.ControlledCharts.VerticalFaceDepthBounds
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DepthFaceBounds
open MonopoleEquations.BubbleGluing

theorem tubeLogWeight_bounds_verticalInvDeck (g : GluingData) (hL : 0 < g.depth) (c : ConstantChoice) (p : ComplexTwoSpace) (hS : p ∈ g.tubeStrip .verticalInvDeck 50) :
    (g.fromNormalized .verticalInvDeck p).1 ≠ 0 ∧ (g.fromNormalized .verticalInvDeck p).2 = p.2 ∧ (∀ a, g.depth / 10 - 3 ≤ tubeLogWeight a .verticalInvDeck (g.fromNormalized .verticalInvDeck p)) ∧
    |2 * tubeLogWeight c.initialDepth .verticalInvDeck (g.fromNormalized .verticalInvDeck p) + c.triangularEndDepthSum .verticalInvDeck (g.fromNormalized .verticalInvDeck p).2 - 2 * g.depth + 2 * faceMultiplicity .verticalInvDeck * logNorm p.1| ≤
      2 * |c.initialDepth| + 12 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  have e1 := (h6 1).1
  have e2 := (h6 2).1
  have hr0 : 0 < g.heightUnit := by unfold GluingData.heightUnit; linarith
  have hLr : g.depth = 1000 * g.heightUnit := by unfold GluingData.heightUnit; ring
  have hlr : ∀ z, logNorm z = g.scaledLogNorm z * g.heightUnit := fun z => by unfold GluingData.scaledLogNorm; field_simp
  have hne : (g.fromNormalized .verticalInvDeck p).1 ≠ 0 ∧ (g.fromNormalized .verticalInvDeck p).2 = p.2 ∧
      logNorm (g.fromNormalized .verticalInvDeck p).1 = logNorm p.1 - g.depth / 2 - neckProfileAtInfinity p.2 := by
    have hx : ((Real.exp (-g.depth / 2 - neckProfileAtInfinity p.2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    simp only [GluingData.fromNormalized]
    refine ⟨mul_ne_zero h1 hx, trivial, ?_⟩
    rw [logNorm_mul_ofReal h1 (Real.exp_pos _), Real.log_exp]; ring
  have hraw : ∀ a, tubeLogWeight a .verticalInvDeck (g.fromNormalized .verticalInvDeck p) =
      2 * (-(logNorm (g.fromNormalized .verticalInvDeck p).1) + -smoothRamp a (-logNorm (localCoordAtOne (g.fromNormalized .verticalInvDeck p).2)) / 2) := by
    intro a; simp [tubeLogWeight, rampedDepthCorrection, faceMultiplicity, isVertical, endDepth]
  have hlt : c.triangularEndDepthSum .verticalInvDeck p.2 = smoothRamp c.initialDepth (-logNorm (transitionAtInfinity p.2)) + smoothRamp c.initialDepth (-logNorm (localCoordAtOne p.2)) := by
    simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, cornerInTriangle, endDepth, isVertical, Fin.sum_univ_three]
  have hmD : faceMultiplicity .verticalInvDeck = 2 := by simp [faceMultiplicity, isVertical]
  have e1' : -1 < 3 * (g.scaledLogNorm (transitionAtInfinity p.2) + 2000 / 3) / 4 + g.scaledLogNorm p.1 := by simpa [neighborLogRadius, GluingData.neighborOffset] using e1
  have e2' : -1 < g.scaledLogNorm p.1 / 2 + 3 * (g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3) / 8 := by simpa [neighborLogRadius, GluingData.neighborOffset] using e2
  obtain ⟨hn1, hn2, hn3⟩ := hne
  refine ⟨hn1, hn2, fun a => ?_, ?_⟩
  · rw [hraw, hn3, hn2, neckProfileAtInfinity, hLr, hlr p.1, hlr (localCoordAtOne p.2), hlr (transitionAtInfinity p.2)]
    have := vertical_depth_lower_bound (s := a) hr0 h4 h5 e1' e2'
    linarith
  · rw [hraw, hn3, hn2, hlt, hmD, neckProfileAtInfinity, smoothRamp_eq_ramp_four, smoothRamp_eq_ramp_four]
    have t1 := abs_smoothRamp_sub_smoothRamp_le 4 c.initialDepth (-logNorm (localCoordAtOne p.2))
    have t2 := abs_smoothRamp_sub_smoothRamp_le c.initialDepth 4 (-logNorm (transitionAtInfinity p.2))
    rw [abs_four] at t1 t2
    rw [abs_le] at t1 t2 ⊢
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]

theorem tubeLogWeight_bounds_horizontal_faces (g : GluingData) (hL : 0 < g.depth) (c : ConstantChoice) (D : TubeFace) (hD : D = .horizontal ∨ D = .horizontalNegDeck) (p : ComplexTwoSpace)
    (hS : p ∈ g.tubeStrip D 50) :
    (g.fromNormalized D p).1 ≠ 0 ∧ (g.fromNormalized D p).2 = p.2 ∧ (∀ a, g.depth / 10 - 3 ≤ tubeLogWeight a D (g.fromNormalized D p)) ∧
    2 * tubeLogWeight c.initialDepth D (g.fromNormalized D p) + c.triangularEndDepthSum D (g.fromNormalized D p).2 - 2 * g.depth + 2 * faceMultiplicity D * logNorm p.1 = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  have e1 := (h6 1).1
  have hr0 : 0 < g.heightUnit := by unfold GluingData.heightUnit; linarith
  have hLr : g.depth = 1000 * g.heightUnit := by unfold GluingData.heightUnit; ring
  have hlr : ∀ z, logNorm z = g.scaledLogNorm z * g.heightUnit := fun z => by unfold GluingData.scaledLogNorm; field_simp
  have hne : (g.fromNormalized D p).1 ≠ 0 ∧ (g.fromNormalized D p).2 = p.2 ∧ logNorm (g.fromNormalized D p).1 = logNorm p.1 - g.depth := by
    have hx : ((g.expNegDepth : ℝ) : ℂ) ≠ 0 := by unfold GluingData.expNegDepth; exact_mod_cast (Real.exp_pos _).ne'
    rcases hD with rfl | rfl <;> simp only [GluingData.fromNormalized] <;>
      refine ⟨mul_ne_zero h1 hx, trivial, ?_⟩ <;>
      rw [GluingData.expNegDepth, logNorm_mul_ofReal h1 (Real.exp_pos _), Real.log_exp] <;> ring
  have hraw : ∀ a, tubeLogWeight a D (g.fromNormalized D p) = -(logNorm (g.fromNormalized D p).1) + -smoothRamp a (2 * logNorm (g.fromNormalized D p).2) / 2 := by
    intro a; rcases hD with rfl | rfl <;> simp [tubeLogWeight, rampedDepthCorrection, faceMultiplicity, isVertical, endDepth]
  have hlt : c.triangularEndDepthSum D p.2 = smoothRamp c.initialDepth (2 * logNorm p.2) := by
    rcases hD with rfl | rfl <;> simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, cornerInTriangle, endDepth, isVertical, Fin.sum_univ_three]
  have hmD : faceMultiplicity D = 1 := by rcases hD with rfl | rfl <;> simp [faceMultiplicity, isVertical]
  have e1' : -1 < 3 * (1000 / 3 - g.scaledLogNorm p.2) / 4 + g.scaledLogNorm p.1 / 4 := by
    rcases hD with rfl | rfl <;> simpa [neighborLogRadius, GluingData.neighborOffset] using e1
  obtain ⟨hn1, hn2, hn3⟩ := hne
  refine ⟨hn1, hn2, fun a => ?_, ?_⟩
  · rw [hraw, hn3, hn2, hLr, hlr p.1, hlr p.2]
    have := horizontal_depth_lower_bound (s := a) hr0 h4 h5 e1'
    linarith
  · rw [hraw, hn3, hn2, hlt, hmD]; ring

end MonopoleEquations.DepthFaceBounds
