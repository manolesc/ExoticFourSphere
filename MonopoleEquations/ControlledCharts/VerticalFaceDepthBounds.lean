import MonopoleEquations.ControlledCharts.LogNormNearOneBounds
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DepthFaceBounds
open MonopoleEquations.BubbleGluing

theorem logNorm_mul_ofReal {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) : logNorm (z * (r : ℂ)) = logNorm z + Real.log r := by
  unfold logNorm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Real.log_mul (norm_ne_zero_iff.2 hz) hr.ne']

theorem smoothRamp_eq_ramp_four (x : ℝ) : smoothRampFromFour x = smoothRamp 4 x := rfl

theorem abs_four : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)

theorem vertical_depth_lower_bound {r0 ρ α β s : ℝ} (hr : 0 < r0) (hρ1 : -1 < ρ) (hρ : ρ < 50)
    (ha : -1 < 3 * (α + 2000 / 3) / 4 + ρ) (hb : -1 < ρ / 2 + 3 * (β + 2000 / 3) / 8) :
    1000 * r0 / 10 - 3 ≤
      2 * (-(ρ * r0 - 1000 * r0 / 2 - (smoothRampFromFour (-(β * r0)) - smoothRampFromFour (-(α * r0))) / 4) + -smoothRamp s (-(β * r0)) / 2) := by
  have p1 := abs_smoothRamp_sub_max_le 4 (-(β * r0))
  have p2 := smoothRamp_le_max_zero 4 (-(α * r0))
  have p3 := smoothRamp_le_max_zero s (-(β * r0))
  have m1 : max (-(β * r0)) 0 ≤ 2008 / 3 * r0 + 4 / 3 * (ρ * r0) := by
    apply max_le
    · have := mul_le_mul_of_nonneg_left (show -β ≤ 2008 / 3 + 4 * ρ / 3 by linarith) hr.le
      linarith
    · have := mul_le_mul_of_nonneg_left (show 0 ≤ 2008 / 3 + 4 * ρ / 3 by linarith) hr.le
      linarith
  have m2 : max (-(α * r0)) 0 ≤ 668 * r0 + 4 / 3 * (ρ * r0) := by
    apply max_le
    · have := mul_le_mul_of_nonneg_left (show -α ≤ 668 + 4 * ρ / 3 by linarith) hr.le
      linarith
    · have := mul_le_mul_of_nonneg_left (show 0 ≤ 668 + 4 * ρ / 3 by linarith) hr.le
      linarith
  have h50 := mul_lt_mul_of_pos_left hρ hr
  rw [smoothRamp_eq_ramp_four, smoothRamp_eq_ramp_four]
  rw [abs_le, abs_four] at p1
  linarith [p1.1, p1.2]

theorem horizontal_depth_lower_bound {r0 ρ γ s : ℝ} (hr : 0 < r0) (hρ1 : -1 < ρ) (hρ : ρ < 50)
    (h1 : -1 < 3 * (1000 / 3 - γ) / 4 + ρ / 4) :
    1000 * r0 / 10 - 3 ≤ -(ρ * r0 - 1000 * r0) + -smoothRamp s (2 * (γ * r0)) / 2 := by
  have p3 := smoothRamp_le_max_zero s (2 * (γ * r0))
  have m1 : max (2 * (γ * r0)) 0 ≤ 2008 / 3 * r0 + 2 / 3 * (ρ * r0) := by
    apply max_le
    · have := mul_le_mul_of_nonneg_left (show γ ≤ 1004 / 3 + ρ / 3 by linarith) hr.le
      linarith
    · have := mul_le_mul_of_nonneg_left (show 0 ≤ 1004 / 3 + ρ / 3 by linarith) hr.le
      linarith
  have h50 := mul_lt_mul_of_pos_left hρ hr
  linarith

theorem horizontal_depth_lower_bound_with_shift {r0 ρ γ P s : ℝ} (hr : 0 < r0) (hρ1 : -1 < ρ) (hρ : ρ < 50)
    (h0 : -1 < 3 * (γ + 1000 / 3) / 4 + ρ / 4) (h1 : -1 < 3 * (1000 / 3 - γ) / 4 + ρ / 4)
    (hP : P ≤ 2 + max (-(γ * r0)) 0) :
    1000 * r0 / 10 - 3 ≤ -(ρ * r0 - 1000 * r0 + P) + -smoothRamp s (2 * (γ * r0)) / 2 := by
  have p3 := smoothRamp_le_max_zero s (2 * (γ * r0))
  have m1 : max (2 * (γ * r0)) 0 ≤ 2008 / 3 * r0 + 2 / 3 * (ρ * r0) := by
    apply max_le
    · have := mul_le_mul_of_nonneg_left (show γ ≤ 1004 / 3 + ρ / 3 by linarith) hr.le
      linarith
    · have := mul_le_mul_of_nonneg_left (show 0 ≤ 1004 / 3 + ρ / 3 by linarith) hr.le
      linarith
  have m2 : max (-(γ * r0)) 0 ≤ 1004 / 3 * r0 + 1 / 3 * (ρ * r0) := by
    apply max_le
    · have := mul_le_mul_of_nonneg_left (show -γ ≤ 1004 / 3 + ρ / 3 by linarith) hr.le
      linarith
    · have := mul_le_mul_of_nonneg_left (show 0 ≤ 1004 / 3 + ρ / 3 by linarith) hr.le
      linarith
  have h50 := mul_lt_mul_of_pos_left hρ hr
  linarith

theorem tubeLogWeight_bounds_vertical_faces (g : GluingData) (hL : 0 < g.depth) (c : ConstantChoice) (D : TubeFace) (hD : D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv) (p : ComplexTwoSpace)
    (hS : p ∈ g.tubeStrip D 50) :
    (g.fromNormalized D p).1 ≠ 0 ∧ (g.fromNormalized D p).2 = p.2 ∧ (∀ a, g.depth / 10 - 3 ≤ tubeLogWeight a D (g.fromNormalized D p)) ∧
    |2 * tubeLogWeight c.initialDepth D (g.fromNormalized D p) + c.triangularEndDepthSum D (g.fromNormalized D p).2 - 2 * g.depth + 2 * faceMultiplicity D * logNorm p.1| ≤ 2 * |c.initialDepth| + 12 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  have e0 := (h6 0).1
  have e2 := (h6 2).1
  have hr0 : 0 < g.heightUnit := by unfold GluingData.heightUnit; linarith
  have hLr : g.depth = 1000 * g.heightUnit := by unfold GluingData.heightUnit; ring
  have hlr : ∀ z, logNorm z = g.scaledLogNorm z * g.heightUnit := fun z => by unfold GluingData.scaledLogNorm; field_simp
  have hne : (g.fromNormalized D p).1 ≠ 0 ∧ (g.fromNormalized D p).2 = p.2 ∧ logNorm (g.fromNormalized D p).1 = logNorm p.1 - g.depth / 2 - neckProfileAtZero p.2 := by
    have hx : ((Real.exp (-g.depth / 2 - neckProfileAtZero p.2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    rcases hD with rfl | rfl | rfl <;> simp only [GluingData.fromNormalized] <;>
      refine ⟨mul_ne_zero h1 hx, trivial, ?_⟩ <;> rw [logNorm_mul_ofReal h1 (Real.exp_pos _), Real.log_exp] <;> ring
  have hraw : ∀ a, tubeLogWeight a D (g.fromNormalized D p) = 2 * (-(logNorm (g.fromNormalized D p).1) + -smoothRamp a (-logNorm (localCoordAtOne (g.fromNormalized D p).2)) / 2) := by
    intro a; rcases hD with rfl | rfl | rfl <;> simp [tubeLogWeight, rampedDepthCorrection, faceMultiplicity, isVertical, endDepth]
  have hlt : c.triangularEndDepthSum D p.2 = smoothRamp c.initialDepth (-logNorm (transitionAtZero p.2)) + smoothRamp c.initialDepth (-logNorm (localCoordAtOne p.2)) := by
    rcases hD with rfl | rfl | rfl <;> simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, cornerInTriangle, endDepth, isVertical, Fin.sum_univ_three]
  have hmD : faceMultiplicity D = 2 := by rcases hD with rfl | rfl | rfl <;> simp [faceMultiplicity, isVertical]
  have e0' : -1 < 3 * (g.scaledLogNorm (transitionAtZero p.2) + 2000 / 3) / 4 + g.scaledLogNorm p.1 := by
    rcases hD with rfl | rfl | rfl <;> simpa [neighborLogRadius, GluingData.neighborOffset] using e0
  have e2' : -1 < g.scaledLogNorm p.1 / 2 + 3 * (g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3) / 8 := by
    rcases hD with rfl | rfl | rfl <;> simpa [neighborLogRadius, GluingData.neighborOffset] using e2
  obtain ⟨hn1, hn2, hn3⟩ := hne
  refine ⟨hn1, hn2, fun a => ?_, ?_⟩
  · rw [hraw, hn3, hn2, neckProfileAtZero, hLr, hlr p.1, hlr (localCoordAtOne p.2), hlr (transitionAtZero p.2)]
    have := vertical_depth_lower_bound (s := a) hr0 h4 h5 e0' e2'
    linarith
  · rw [hraw, hn3, hn2, hlt, hmD, neckProfileAtZero, smoothRamp_eq_ramp_four, smoothRamp_eq_ramp_four]
    have t1 := abs_smoothRamp_sub_smoothRamp_le 4 c.initialDepth (-logNorm (localCoordAtOne p.2))
    have t2 := abs_smoothRamp_sub_smoothRamp_le c.initialDepth 4 (-logNorm (transitionAtZero p.2))
    rw [abs_four] at t1 t2
    rw [abs_le] at t1 t2 ⊢
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]

end MonopoleEquations.DepthFaceBounds
