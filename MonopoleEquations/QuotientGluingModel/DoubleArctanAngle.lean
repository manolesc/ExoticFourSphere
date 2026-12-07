import MonopoleEquations.QuotientGluingModel.CutoffHorizontalCoord
open scoped ComplexConjugate Real Topology
open Set Complex FourManifoldQuotient Metric
noncomputable section
namespace MonopoleEquations.BubbleCollarCurves
open MonopoleEquations.BubbleGluing

section
variable (g : GluingData)
def scaledCenteredCoord (s : ℝ) : ℝ := g.expNegDepth * (2 * s - 1)
def doubleArctanAngle (s : ℝ) : ℝ := 2 * Real.arctan (scaledCenteredCoord g s / 2)
def angleInterpToThree (s : ℝ) : ℝ := angleExpNegDepth g + s * (3 - angleExpNegDepth g)
def angleInterpFromThree (s : ℝ) : ℝ := 3 + s * (4 * π - angleExpNegDepth g - 3)

theorem abs_scaledCenteredCoord_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : |scaledCenteredCoord g s| ≤ g.expNegDepth := by
  unfold scaledCenteredCoord; have := expNegDepth_pos g
  rw [abs_le]; constructor <;> nlinarith

theorem abs_doubleArctanAngle_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : |doubleArctanAngle g s| ≤ angleExpNegDepth g := by
  have h := abs_scaledCenteredCoord_le g h0 h1
  unfold doubleArctanAngle angleExpNegDepth
  rw [abs_le] at h ⊢
  constructor
  · have := Real.arctan_strictMono.monotone (show -g.expNegDepth / 2 ≤ scaledCenteredCoord g s / 2 by linarith)
    rw [neg_div, Real.arctan_neg] at this; linarith
  · have := Real.arctan_strictMono.monotone (show scaledCenteredCoord g s / 2 ≤ g.expNegDepth / 2 by linarith); linarith

theorem exp_doubleArctanAngle_mul_I (s : ℝ) : exp ((doubleArctanAngle g s : ℂ) * I) = (2 + scaledCenteredCoord g s * I) / (2 - scaledCenteredCoord g s * I) :=
  exp_two_arctan_half_mul_I _

theorem doubleArctanAngle_zero : doubleArctanAngle g 0 = -angleExpNegDepth g := by
  unfold doubleArctanAngle scaledCenteredCoord angleExpNegDepth; rw [show g.expNegDepth * (2 * 0 - 1) / 2 = -(g.expNegDepth / 2) by ring, Real.arctan_neg]; ring

theorem doubleArctanAngle_one : doubleArctanAngle g 1 = angleExpNegDepth g := by
  unfold doubleArctanAngle scaledCenteredCoord angleExpNegDepth; rw [show g.expNegDepth * (2 * 1 - 1) / 2 = g.expNegDepth / 2 by ring]

theorem scaledCenteredCoord_zero : scaledCenteredCoord g 0 = -g.expNegDepth := by unfold scaledCenteredCoord; ring
theorem scaledCenteredCoord_one : scaledCenteredCoord g 1 = g.expNegDepth := by unfold scaledCenteredCoord; ring
theorem angleInterpToThree_zero : angleInterpToThree g 0 = angleExpNegDepth g := by unfold angleInterpToThree; ring
theorem angleInterpToThree_one : angleInterpToThree g 1 = 3 := by unfold angleInterpToThree; ring
theorem angleInterpFromThree_zero : angleInterpFromThree g 0 = 3 := by unfold angleInterpFromThree; ring
theorem angleInterpFromThree_one : angleInterpFromThree g 1 = -angleExpNegDepth g + 4 * π := by unfold angleInterpFromThree; ring

theorem angleInterpToThree_bounds (hP : g.CutoffProfileProperties) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : angleExpNegDepth g ≤ angleInterpToThree g s ∧ angleInterpToThree g s ≤ 3 := by
  have := angleExpNegDepth_lt_one hP; unfold angleInterpToThree; constructor <;> nlinarith

theorem angleInterpFromThree_bounds (hP : g.CutoffProfileProperties) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    3 ≤ angleInterpFromThree g s ∧ angleInterpFromThree g s ≤ 4 * π - angleExpNegDepth g := by
  have := angleExpNegDepth_lt_one hP; have := Real.pi_gt_three; unfold angleInterpFromThree; constructor <;> nlinarith
end

section
variable {g : GluingData} (C : FixedCurveCollar g)

theorem collarMapReAlongCurve_doubleArctanAngle_eq_zero (hP : g.CutoffProfileProperties) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : collarMapReAlongCurve C (doubleArctanAngle g s) = 0 := by
  have h := abs_doubleArctanAngle_le g h0 h1; have := angleExpNegDepth_lt_one hP; have := Real.pi_gt_three
  rw [abs_le] at h
  apply collarMapReAlongCurve_eq_of_areaCoord; rw [areaCoord_zero, angularTwist_eq_zero g (by linarith) (by linarith)]; ring

theorem collarMapReAlongCurve_bounds_of_le_three (hP : g.CutoffProfileProperties) {v : ℝ} (h1 : angleExpNegDepth g ≤ v) (h2 : v ≤ 3) :
    -(g.depth / 2) ≤ collarMapReAlongCurve C v ∧ collarMapReAlongCurve C v ≤ 0 := by
  have := angleExpNegDepth_lt_one hP; have := Real.pi_gt_three; have := angleExpNegDepth_pos g
  have hm := g.twists.monotone_angularTwist
  have a0 : g.twists.angularTwist (angleExpNegDepth g) = 0 := angularTwist_eq_zero g (by linarith) (by linarith)
  have a1 : g.twists.angularTwist 3 = 1 := angularTwist_eq_one g (by norm_num) (by linarith)
  have b0 := hm h1; have b1 := hm h2
  constructor
  · apply le_collarMapReAlongCurve_of_areaCoord; rw [areaCoord_neg_half_depth]; linarith
  · apply collarMapReAlongCurve_le_of_areaCoord; rw [areaCoord_zero]; linarith

theorem collarMapReAlongCurve_bounds_of_three_le (hP : g.CutoffProfileProperties) {v : ℝ} (h1 : 3 ≤ v) (h2 : v ≤ 4 * π - angleExpNegDepth g) :
    -g.depth ≤ collarMapReAlongCurve C v ∧ collarMapReAlongCurve C v ≤ -(g.depth / 2) := by
  have := angleExpNegDepth_lt_one hP; have := Real.pi_gt_three; have := angleExpNegDepth_pos g
  have hm := g.twists.monotone_angularTwist
  have a1 : g.twists.angularTwist 3 = 1 := angularTwist_eq_one g (by norm_num) (by linarith)
  have a2 : g.twists.angularTwist (-angleExpNegDepth g + 4 * π) = 2 := angularTwist_add_four_pi_eq_two g (by linarith) (by linarith)
  have b0 := hm h1; have b1 := hm (show v ≤ -angleExpNegDepth g + 4 * π by linarith)
  constructor
  · apply le_collarMapReAlongCurve_of_areaCoord; rw [areaCoord_neg_depth]; linarith
  · apply collarMapReAlongCurve_le_of_areaCoord; rw [areaCoord_neg_half_depth]; linarith

theorem collarMapReAlongCurve_eq_neg_half_depth {v : ℝ} (h1 : 14 / 5 ≤ v) (h2 : v ≤ 2 * π + 2) : collarMapReAlongCurve C v = -(g.depth / 2) := by
  apply collarMapReAlongCurve_eq_of_areaCoord; rw [areaCoord_neg_half_depth, angularTwist_eq_one g h1 h2]; ring

theorem exp_ne_one_and_neighborOffset_nonneg (hP : g.CutoffProfileProperties) {a v : ℝ} (ha1 : -(g.depth / 2) ≤ a) (ha2 : a ≤ g.depth / 2)
    (hc : Real.cos v ≤ cosAngleExpNegDepth g ∨ 3 ≤ Real.exp a) :
    exp ((a : ℂ) + (v : ℂ) * I) ≠ 1 ∧ ∀ j, 0 ≤ g.neighborOffset .horizontalDeck j (exp ((a : ℂ) + (v : ℂ) * I)) := by
  set w := exp ((a : ℂ) + (v : ℂ) * I) with hw
  have hr := heightUnit_pos hP
  have hlr : g.scaledLogNorm w = a / g.heightUnit := scaledLogNorm_exp a v
  have hnw : ‖w‖ = Real.exp a := by rw [hw, Complex.norm_exp]; simp
  have hre : w.re = Real.exp a * Real.cos v := by
    rw [hw, Complex.exp_re]; simp
  have hX : w + 1 = 0 ∨ g.expNegDepth ≤ ‖localCoordAtOne w‖ := by
    by_cases h1 : w + 1 = 0
    · exact Or.inl h1
    · right; apply expNegDepth_le_norm_localCoordAtOne g (expNegDepth_lt_one hP).le w h1
      rcases hc with hc | hc
      · left; rw [hre, hnw]; exact mul_le_mul_of_nonneg_left hc (Real.exp_pos a).le
      · right; rw [hnw]; exact hc
  have hX' : -1000 ≤ g.scaledLogNorm (localCoordAtOne w) := by
    apply neg_thousand_le_scaledLogNorm hP
    rcases hX with h | h
    · left; unfold localCoordAtOne; rw [h, div_zero]
    · right; exact h
  refine ⟨fun h1 => ?_, fun j => ?_⟩
  · rcases hX with h | h
    · rw [h1] at h; norm_num at h
    · rw [h1] at h; unfold localCoordAtOne at h; norm_num at h; linarith [expNegDepth_pos g]
  · have e1 : a / g.heightUnit = 1000 * a / g.depth := by
      unfold GluingData.heightUnit; have := hP.depth_ge; field_simp
    have hL := hP.depth_ge
    fin_cases j
    · simp only [GluingData.neighborOffset, Fin.zero_eta, Matrix.cons_val_zero]; rw [hlr, e1]
      rw [div_add' _ _ _ (by linarith), le_div_iff₀ (by linarith)]; linarith
    · simp only [GluingData.neighborOffset, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hlr, e1]
      rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith
    · simp only [GluingData.neighborOffset, Fin.reduceFinMk, Matrix.cons_val]; linarith
end

end MonopoleEquations.BubbleCollarCurves
