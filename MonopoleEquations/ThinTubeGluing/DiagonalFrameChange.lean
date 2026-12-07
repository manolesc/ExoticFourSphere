import MonopoleEquations.ThinTubeGluing.RotatedComplexPowers
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set Filter Complex
noncomputable section
namespace MonopoleEquations
namespace RotatedPowerFrameChange
open PlanarFieldEquations DeckPeriodicTubeSolutions FieldPullbackCovariance

theorem conformalCoordChange_rotatedThreeHalvesPow (β : ℝ) : ConformalCoordChange {u | u * Complex.exp (-β * Complex.I) ∈ slitPlane} branchedCoverMetric puncturedPlane (warpedMetric 0) (rotatedThreeHalvesPow β) (rotatedHalfArg β) :=
  WarpedFrameAndMetricProperties.branchedCoverMetricProperties_holds.2.2.2 β

def diagonalFrameChange (β : ℝ) (y : RealFourSpace) : SpinGaugeMonoid 2 2 := diagonalGaugeElement (quaternionExpJ (-(rotatedHalfArg β (planeComplexCoord y)) / 2)) (quaternionExpJ (rotatedHalfArg β (planeComplexCoord y) / 2))

theorem rotatedHalfPlane_subset_preimage_slitPlane (β : ℝ) : rotatedHalfPlane β ⊆ {u | u * Complex.exp (-β * Complex.I) ∈ slitPlane} := fun _ hu => mul_exp_neg_mem_slitPlane_of_mem_rotatedHalfPlane hu

theorem rotatedSlitPlane_subset_puncturedPlane (β : ℝ) : rotatedSlitPlane β ⊆ puncturedPlane := by
  intro w hw h0
  have h0' : w = 0 := h0
  have := Complex.slitPlane_ne_zero hw
  simp [h0'] at this

theorem contDiffOn_diagonalFrameChange (β : ℝ) : ContDiffOn ℝ ∞ (diagonalFrameChange β) (planeComplexCoord ⁻¹' rotatedHalfPlane β) := by
  have ha : ContDiffOn ℝ ∞ (fun y => rotatedHalfArg β (planeComplexCoord y)) (planeComplexCoord ⁻¹' rotatedHalfPlane β) :=
    ((conformalCoordChange_rotatedThreeHalvesPow β).contDiffOn_arg.mono (rotatedHalfPlane_subset_preimage_slitPlane β)).comp contDiff_complexCoord.contDiffOn fun y hy => hy
  exact QuasiChartPullback.contDiffOn_diagonalGaugeElement (contDiff_quaternionExpJ.comp_contDiffOn (ha.neg.div_const 2))
    (contDiff_quaternionExpJ.comp_contDiffOn (ha.div_const 2))

theorem diagonalFrameChange_mem_unitary (β : ℝ) (y : RealFourSpace) : diagonalFrameChange β y ∈ unitary (SpinGaugeMonoid 2 2) :=
  QuasiChartPullback.diagonalGaugeElement_mem_unitary (norm_quaternionExpJ_half WarpedFrameAndMetricProperties.frameChangeActionProperties_holds _).2 (norm_quaternionExpJ_half WarpedFrameAndMetricProperties.frameChangeActionProperties_holds _).1

theorem isTransition_fiberwiseExtension_rotatedThreeHalvesPow (β : ℝ) : IsTransition branchedCoverMetric.orthonormalFrame (planeComplexCoord ⁻¹' rotatedHalfPlane β) (warpedMetric 0).orthonormalFrame (planeComplexCoord ⁻¹' rotatedSlitPlane β) (fiberwiseExtension (rotatedThreeHalvesPow β)) (diagonalFrameChange β) := by
  have T0 := FieldPullbackCovariance.isTransition_fiberwiseExtension (conformalCoordChange_rotatedThreeHalvesPow β) WarpedFrameAndMetricProperties.warpedFrameFormulas_holds WarpedFrameAndMetricProperties.frameChangeActionProperties_holds (h := 1) (one_mem _)
  have T1 := (Fact.out : TransitionGroupoidLaws).isTransition_of_subset T0 ((isOpen_rotatedHalfPlane β).preimage contDiff_complexCoord.continuous)
    (preimage_mono (rotatedHalfPlane_subset_preimage_slitPlane β))
  have T2 := isTransition_of_subset_target T1 ((isOpen_rotatedSlitPlane β).preimage contDiff_complexCoord.continuous)
    (preimage_mono (rotatedSlitPlane_subset_puncturedPlane β)) (fun y hy => by
      simp only [mem_preimage, complexCoord_fiberwiseExtension]; exact rotatedThreeHalvesPow_mem_rotatedSlitPlane hy)
  exact isTransition_of_frameChange_eq T2 (fun y => rfl) (fun y => rfl) (contDiffOn_diagonalFrameChange β) (fun y _ => diagonalFrameChange_mem_unitary β y)

theorem fiberwiseExtension_fiberwiseExtension {f g : ℂ → ℂ} {z : RealFourSpace} (h : f (g (planeComplexCoord z)) = planeComplexCoord z) : fiberwiseExtension f (fiberwiseExtension g z) = z := by
  rw [fiberwiseExtension_apply f, complexCoord_fiberwiseExtension, h]
  ext i; fin_cases i <;> simp [fiberwiseExtension_apply, planeComplexCoord]

theorem contDiffOn_fiberwiseExtension_rotatedTwoThirdsPow (β : ℝ) : ContDiffOn ℝ ∞ (fiberwiseExtension (rotatedTwoThirdsPow β)) (planeComplexCoord ⁻¹' rotatedSlitPlane β) := by
  have h1 : ContDiffOn ℝ ∞ (fun x => rotatedTwoThirdsPow β (planeComplexCoord x)) (planeComplexCoord ⁻¹' rotatedSlitPlane β) :=
    (contDiffOn_rotatedTwoThirdsPow β).comp contDiff_complexCoord.contDiffOn fun x hx => hx
  have h2 : ContDiffOn ℝ ∞ (fun x => complexCoordLiftCLM (rotatedTwoThirdsPow β (planeComplexCoord x))) (planeComplexCoord ⁻¹' rotatedSlitPlane β) :=
    complexCoordLiftCLM.contDiff.comp_contDiffOn h1
  have : fiberwiseExtension (rotatedTwoThirdsPow β) = fun x => complexCoordLiftCLM (rotatedTwoThirdsPow β (planeComplexCoord x)) + fiberProjection x := by funext x; simp [fiberwiseExtension, complexCoordLiftCLM_apply]
  rw [this]; exact h2.add fiberProjection.contDiff.contDiffOn

theorem fiberwiseExtension_twoThirdsPow_threeHalvesPow {β : ℝ} {y : RealFourSpace} (hy : planeComplexCoord y ∈ rotatedHalfPlane β) : fiberwiseExtension (rotatedTwoThirdsPow β) (fiberwiseExtension (rotatedThreeHalvesPow β) y) = y := fiberwiseExtension_fiberwiseExtension (rotatedTwoThirdsPow_rotatedThreeHalvesPow hy)
theorem fiberwiseExtension_threeHalvesPow_twoThirdsPow {β : ℝ} {z : RealFourSpace} (hz : planeComplexCoord z ∈ rotatedSlitPlane β) : fiberwiseExtension (rotatedThreeHalvesPow β) (fiberwiseExtension (rotatedTwoThirdsPow β) z) = z := fiberwiseExtension_fiberwiseExtension (rotatedThreeHalvesPow_rotatedTwoThirdsPow hz)

theorem norm_rotatedThreeHalvesPow (β : ℝ) (u : ℂ) : ‖rotatedThreeHalvesPow β u‖ = ‖u‖ ^ (3 / 2 : ℝ) := by
  have h1 : ‖Complex.exp (3 / 2 * β * Complex.I)‖ = 1 := by
    have : (3 / 2 * β * Complex.I : ℂ) = ((3 / 2 * β : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖Complex.exp (-β * Complex.I)‖ = 1 := by
    have : (-β * Complex.I : ℂ) = ((-β : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [rotatedThreeHalvesPow, norm_mul, h1, one_mul, (WarpedFrameAndMetricProperties.branchedCoverMetricProperties_holds.2.1 _).1, norm_mul, h2, mul_one]

theorem mul_exp_neg_arg_mul_I_eq_norm {u : ℂ} (hu : u ≠ 0) : u * Complex.exp (-(arg u : ℂ) * Complex.I) = (‖u‖ : ℂ) := by
  nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I u]
  rw [mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, mul_one]

theorem mem_rotatedHalfPlane_arg {u : ℂ} (hu : u ≠ 0) : u ∈ rotatedHalfPlane (arg u) := by
  show 0 < (u * Complex.exp (-(arg u : ℂ) * Complex.I)).re
  rw [mul_exp_neg_arg_mul_I_eq_norm hu, Complex.ofReal_re]; exact norm_pos_iff.2 hu

theorem rotatedHalfArg_arg {u : ℂ} (hu : u ≠ 0) : rotatedHalfArg (arg u) u = arg u / 2 := by
  rw [rotatedHalfArg, mul_exp_neg_arg_mul_I_eq_norm hu, Complex.arg_ofReal_of_nonneg (norm_nonneg _), add_zero]

theorem rotatedThreeHalvesPow_arg {u : ℂ} (hu : u ≠ 0) : rotatedThreeHalvesPow (arg u) u = threeHalvesPow u := by
  have hr : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hu
  rw [rotatedThreeHalvesPow, mul_exp_neg_arg_mul_I_eq_norm hu, threeHalvesPow, threeHalvesPow, Complex.cpow_def_of_ne_zero hr, Complex.cpow_def_of_ne_zero hu,
    ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_log (norm_nonneg _)]
  simp only [Complex.log]
  ring

theorem exists_int_rotatedHalfArg_sub_arg_eq_mul_pi_div_two (β : ℝ) {u : ℂ} (hu : u ≠ 0) :
    ∃ m : ℤ, rotatedHalfArg β u / 2 - arg u / 2 / 2 = m * (Real.pi / 2) := by
  have hc : Complex.exp (-β * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h1 := Complex.arg_mul_coe_angle hu hc
  have e : (-β * Complex.I : ℂ) = ((-β : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod] at h1
  rw [← e] at h1
  have h2 : ((arg (u * Complex.exp (-β * Complex.I)) : ℝ) : Real.Angle) = ((arg u - β : ℝ) : Real.Angle) := by
    rw [h1, sub_eq_add_neg, Real.Angle.coe_add]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h2
  refine ⟨k, ?_⟩
  rw [rotatedHalfArg]
  linarith

end RotatedPowerFrameChange
end MonopoleEquations
