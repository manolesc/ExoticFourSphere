import MonopoleEquations.RoundFourSphere.SegmentTransportSmoothness
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SimilarityTransformedPotential
variable {r s : ℕ} {c : ℝ → RealFourSpace} {q : ℝ → ℍ} {v : TwoChartConnection r s}

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

def outsideUnitBall : Set RealFourSpace := {y | 1 < ‖y‖}
theorem isOpen_outsideUnitBall : IsOpen outsideUnitBall := isOpen_lt continuous_const continuous_norm

theorem norm_quaternionAffineMap_sub_lt (H : IsSmallSmoothPath c q) (t : ℝ) (y : RealFourSpace) :
    ‖quaternionAffineMap (c t) (q t) y - y‖ < 1 / 4 + ‖y‖ / 4 := by
  have e : toQuaternion (quaternionAffineMap (c t) (q t) y - y) = toQuaternion (c t) + (q t - 1) * toQuaternion y := by
    simp only [quaternionAffineMap, toQuaternion_sub, toQuaternion_add, toQuaternion_leftRightMulCLM, star_one, mul_one, sub_mul, one_mul]; abel
  rw [← norm_toQuaternion, e]
  have hb := H.norm_lt_quarter t
  calc ‖toQuaternion (c t) + (q t - 1) * toQuaternion y‖ ≤ ‖toQuaternion (c t)‖ + ‖q t - 1‖ * ‖toQuaternion y‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ < 1 / 4 + ‖y‖ / 4 := by
        rw [norm_toQuaternion, norm_toQuaternion]; nlinarith [norm_nonneg y, hb.1, hb.2]

theorem half_lt_norm_quaternionAffineMap_add_smul_sub (H : IsSmallSmoothPath c q) (t : ℝ) {y : RealFourSpace} (hy : y ∈ outsideUnitBall) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    1 / 2 < ‖quaternionAffineMap (c t) (q t) y + σ • (y - quaternionAffineMap (c t) (q t) y)‖ := by
  set m := quaternionAffineMap (c t) (q t) y
  have e : m + σ • (y - m) = y + (1 - σ) • (m - y) := by module
  rw [e]
  have h1 := norm_quaternionAffineMap_sub_lt H t y
  have hy' : 1 < ‖y‖ := hy
  have h2 : ‖(1 - σ) • (m - y)‖ ≤ ‖m - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hσ.2])]
    nlinarith [norm_nonneg (m - y), hσ.1]
  have h3 : ‖y‖ ≤ ‖y + (1 - σ) • (m - y)‖ + ‖(1 - σ) • (m - y)‖ := by
    simpa using norm_add_le (y + (1 - σ) • (m - y)) (-((1 - σ) • (m - y)))
  linarith

theorem quaternionAffineMap_add_smul_sub_ne_zero (H : IsSmallSmoothPath c q) (t : ℝ) {y : RealFourSpace} (hy : y ∈ outsideUnitBall) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    quaternionAffineMap (c t) (q t) y + σ • (y - quaternionAffineMap (c t) (q t) y) ≠ 0 := by
  intro h; have := half_lt_norm_quaternionAffineMap_add_smul_sub H t hy hσ; rw [h, norm_zero] at this; norm_num at this

theorem quaternionAffineMap_ne_zero (H : IsSmallSmoothPath c q) (t : ℝ) {y : RealFourSpace} (hy : y ∈ outsideUnitBall) : quaternionAffineMap (c t) (q t) y ≠ 0 := by
  have := quaternionAffineMap_add_smul_sub_ne_zero H t hy (σ := 0) ⟨le_rfl, zero_le_one⟩; simpa using this

theorem segment_quaternionAffineMap_subset_compl_zero (H : IsSmallSmoothPath c q) (t : ℝ) {y : RealFourSpace} (hy : y ∈ outsideUnitBall) :
    segment ℝ (quaternionAffineMap (c t) (q t) y) y ⊆ {0}ᶜ := by
  rw [segment_eq_image']; rintro _ ⟨σ, hσ, rfl⟩; exact quaternionAffineMap_add_smul_sub_ne_zero H t hy hσ

theorem inversionChartSegment_quaternionNegInv (t : ℝ) {y : RealFourSpace} (hy : y ≠ 0) (τ : ℝ) :
    inversionChartSegment c q (τ, t, quaternionNegInv y) = quaternionNegInv (quaternionAffineMap (c t) (q t) y + τ • (y - quaternionAffineMap (c t) (q t) y)) := by
  apply toQuaternion_injective
  have hY := toQuaternion_ne_zero hy
  have hd : segmentDenominator c q (τ, t, quaternionNegInv y) * toQuaternion y =
      toQuaternion (quaternionAffineMap (c t) (q t) y + τ • (y - quaternionAffineMap (c t) (q t) y)) := by
    have hYY : (toQuaternion y)⁻¹ * toQuaternion y = 1 := inv_mul_cancel₀ hY
    calc segmentDenominator c q (τ, t, quaternionNegInv y) * toQuaternion y = τ • toQuaternion y + (1 - τ) • (q t * toQuaternion y) +
          (1 - τ) • (toQuaternion (c t) * ((toQuaternion y)⁻¹ * toQuaternion y)) := by
          simp only [segmentDenominator, toQuaternion_quaternionNegInv, Algebra.smul_def, map_sub, map_one]; noncomm_ring
      _ = _ := by
          rw [hYY, mul_one]
          simp only [quaternionAffineMap, toQuaternion_add, toQuaternion_smul, toQuaternion_sub, toQuaternion_leftRightMulCLM, star_one, mul_one,
            Algebra.smul_def, map_sub, map_one]
          noncomm_ring
  simp only [inversionChartSegment, toQuaternion_ofQuaternion, toQuaternion_quaternionNegInv]
  rw [← hd, mul_inv_rev, neg_mul]

theorem inversionChartEndpoint_eq (t : ℝ) {w : RealFourSpace} (hw : w ≠ 0) : inversionChartEndpoint c q (t, w) = quaternionNegInv (quaternionAffineMap (c t) (q t) (quaternionNegInv w)) := by
  have := inversionChartSegment_quaternionNegInv (c := c) (q := q) t (quaternionNegInv_ne_zero hw) 0
  rw [quaternionNegInv_quaternionNegInv] at this
  simpa [inversionChartEndpoint] using this

end SimilarityTransformedPotential
end MonopoleEquations
