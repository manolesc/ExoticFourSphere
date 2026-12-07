import MonopoleEquations.RadialAndCylinderGauges.FieldSymmetryActionAlgebra
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace DefectDensityGaugeInvariance
open PlanarFieldEquations

theorem contDiff_fieldSymmetryAction [Fact FrameChangeActionProperties] : ContDiff ℝ ∞ (fieldSymmetryAction : SpinGaugeMonoid 2 2 → FieldSpace →L[ℝ] FieldSpace) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h

theorem contDiff_quaternionExpJ : ContDiff ℝ ∞ quaternionExpJ := by
  have : quaternionExpJ = fun α => Real.cos α • (1 : ℍ) + Real.sin α • quaternionMk 0 0 1 0 := by
    funext α; ext <;> simp [quaternionExpJ]
  rw [this]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem contDiff_fieldSymmetryAction_rotationLift_torusExp [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] (b : ℝ) (y : Fin 4 → ℝ) :
    ContDiff ℝ ∞ (fun w : ℂ => fieldSymmetryAction (rotationLift (b * w.im) (torusExp y w.im))) := by
  have htor : ContDiff ℝ ∞ (torusExp y) := ((Fact.out : TypeClassificationProperties).2.2.2.2.2.1 y).1
  have him : ContDiff ℝ ∞ (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  refine contDiff_fieldSymmetryAction.comp ?_
  unfold rotationLift
  exact (contDiff_quaternionExpJ.comp ((him.const_smul b).neg.div_const 2)).prodMk
    ((contDiff_quaternionExpJ.comp ((him.const_smul b).div_const 2)).prodMk (htor.comp him))

theorem expBoundedOnLeftHalfPlane_of_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {a s s' : ℝ} {C : ℕ → ℝ} {f : ℂ → A}
    (hs : s ≤ s') (h : ExpBoundedOnLeftHalfPlane a s' C f) : ExpBoundedOnLeftHalfPlane a s C f := fun j w hw => h j w (hw.trans hs)

theorem sub_referenceConfiguration_exp_eq_of_re_le [Fact FrameChangeActionProperties] [Fact GaugeActionCoordFormulas] [Fact CylinderCoverProperties] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact BranchedCylinderCoverProperties]
    {y : Fin 4 → ℝ} {c cU' : ℂ → FieldSpace} (hTg : IsSmoothUnitaryGauge Set.univ (torusExpIm y)) (hY : ContDiff ℝ ∞ (toCylinderFrameOfBranched cU'))
    (hcY : toCylinderFrame c = planarGaugeAction (cylinderMetric 0) (torusExpIm y) (toCylinderFrameOfBranched cU')) (w : ℂ) (hw : w.re ≤ -1) :
    (c - referenceConfiguration 0 y) (Complex.exp w) = fieldSymmetryAction (rotationLift (-(1 / 3) * w.im) (torusExp y w.im)) (cU' (expTwoThirds w)) := by
  have hd := toCylinderFrame_sub_referenceConfiguration_of_re_le hTg hY hcY w hw
  have hu1 := rotationLift_one_mem_unitary (-w.im)
  have hu2 := rotationLift_mem_unitary 0 (torusExp_mem_unitary y w.im)
  have hu3 := rotationLift_one_mem_unitary (2 / 3 * w.im)
  rw [Pi.sub_apply, ← fieldSymmetryAction_rotationLift_neg_cancel w.im (c _), ← fieldSymmetryAction_rotationLift_neg_cancel w.im (referenceConfiguration 0 y _), ← map_sub]
  change fieldSymmetryAction (rotationLift (-w.im) 1) (toCylinderFrame c w - toCylinderFrame (referenceConfiguration 0 y) w) = _
  rw [hd]
  change fieldSymmetryAction (rotationLift (-w.im) 1) (fieldSymmetryAction (rotationLift 0 (torusExp y w.im)) (fieldSymmetryAction (rotationLift (2 / 3 * w.im) 1) (cU' (expTwoThirds w)))) = _
  rw [← fieldSymmetryAction_mul hu2 hu3, ← fieldSymmetryAction_mul hu1 (mul_mem hu2 hu3), ← rotationLift_add_mul, ← rotationLift_add_mul]
  congr 3 <;> [ring; simp]

theorem exists_scaledDerivBigONearOrigin_sub_referenceConfiguration [Fact FrameChangeActionProperties] [Fact GaugeActionCoordFormulas] [Fact CylinderCoverProperties] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact BranchedCylinderCoverProperties]
    [Fact TypeClassificationProperties] [Fact ScaledDerivBigOCalculus] [Fact ScaledDerivBigOIffExpBound] [Fact LeftHalfPlaneExpBoundCalculus]
    {y : Fin 4 → ℝ} {c cU' : ℂ → FieldSpace} (hTg : IsSmoothUnitaryGauge Set.univ (torusExpIm y)) (hcU' : ContDiff ℝ ∞ cU')
    (hY : ContDiff ℝ ∞ (toCylinderFrameOfBranched cU')) (hcY : toCylinderFrame c = planarGaugeAction (cylinderMetric 0) (torusExpIm y) (toCylinderFrameOfBranched cU'))
    (hv : ContDiffOn ℝ ∞ (c - referenceConfiguration 0 y) puncturedPlane) : ∃ ρ > 0, ScaledDerivBigONearOrigin 0 ρ (c - referenceConfiguration 0 y) := by
  have hpb : ∀ r : ℝ, puncturedDisc r ⊆ puncturedPlane := fun r z hz => hz.2
  have hT1 : ScaledDerivBigONearOrigin 0 1 cU' := ((Fact.out : ScaledDerivBigOCalculus) FieldSpace FieldSpace FieldSpace 1 one_pos).2.2.2.1 cU' hcU'.contDiffOn |>.1
  obtain ⟨C0, hC0⟩ := ((Fact.out : ScaledDerivBigOIffExpBound) FieldSpace 0 1 cU' one_pos hcU'.contDiffOn).1 hT1
  rw [Real.log_one] at hC0
  have hF0 : ContDiffOn ℝ ∞ (fun w => cU' (Complex.exp w)) {w : ℂ | w.re < 1} :=
    (hcU'.comp Complex.contDiff_exp).contDiffOn
  obtain ⟨D, hD⟩ := ((Fact.out : LeftHalfPlaneExpBoundCalculus) FieldSpace FieldSpace FieldSpace 0 1 one_pos).1 0 0 _ C0 hF0 hC0 |>.2.2.2.2.2.2 (2 / 3)
    (by norm_num)
  have hg : (fun w : ℂ => cU' (Complex.exp (((2 / 3 : ℝ) : ℂ) * w))) = fun w => cU' (expTwoThirds w) := by
    funext w; simp [expTwoThirds]
  rw [hg, zero_mul, zero_div] at hD
  have hD' : ExpBoundedOnLeftHalfPlane 0 (-2) D (fun w => cU' (expTwoThirds w)) := expBoundedOnLeftHalfPlane_of_le (by norm_num) hD
  obtain ⟨C1, hC1⟩ := ((Fact.out : LeftHalfPlaneExpBoundCalculus) (FieldSpace →L[ℝ] FieldSpace) FieldSpace FieldSpace (-2) (-1) (by norm_num)).2.2.2.1 (-(1 / 3)) y
  have hR := (contDiff_fieldSymmetryAction_rotationLift_torusExp (-(1 / 3)) y).contDiffOn (s := {w : ℂ | w.re < -1})
  have hgs : ContDiffOn ℝ ∞ (fun w => cU' (expTwoThirds w)) {w : ℂ | w.re < -1} :=
    (hcU'.comp (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffOn
  obtain ⟨C2, hC2⟩ := ((Fact.out : LeftHalfPlaneExpBoundCalculus) (FieldSpace →L[ℝ] FieldSpace) FieldSpace FieldSpace (-2) (-1) (by norm_num)).1 0 0 _ C1 hR hC1
    |>.2.2.2.2.1 (ContinuousLinearMap.id ℝ (FieldSpace →L[ℝ] FieldSpace)) _ D hgs hD'
  rw [add_zero] at hC2
  have hG : ContDiffOn ℝ ∞ (fun w : ℂ => fieldSymmetryAction (rotationLift (-(1 / 3) * w.im) (torusExp y w.im)) (cU' (expTwoThirds w)))
      {w : ℂ | w.re < -1} := by
    have hexpU : ContDiff ℝ ∞ expTwoThirds := Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    exact ((contDiff_fieldSymmetryAction_rotationLift_torusExp (-(1 / 3)) y).clm_apply (hcU'.comp hexpU)).contDiffOn
  have hEq : Set.EqOn (fun w : ℂ => fieldSymmetryAction (rotationLift (-(1 / 3) * w.im) (torusExp y w.im)) (cU' (expTwoThirds w)))
      (fun w => (c - referenceConfiguration 0 y) (Complex.exp w)) {w : ℂ | w.re < -1} := fun w hw =>
    (sub_referenceConfiguration_exp_eq_of_re_le hTg hY hcY w (le_of_lt hw)).symm
  have hC3 := ((Fact.out : LeftHalfPlaneExpBoundCalculus) FieldSpace FieldSpace FieldSpace (-2) (-1) (by norm_num)).1 0 0 _ C2 hG hC2 |>.2.2.2.2.2.1 _ hEq
  refine ⟨Real.exp (-2), Real.exp_pos _, ?_⟩
  refine ((Fact.out : ScaledDerivBigOIffExpBound) FieldSpace 0 (Real.exp (-2)) (c - referenceConfiguration 0 y) (Real.exp_pos _)
    (hv.mono (hpb _))).2 ⟨C2, ?_⟩
  rw [Real.log_exp]; exact hC3

end DefectDensityGaugeInvariance
end MonopoleEquations
