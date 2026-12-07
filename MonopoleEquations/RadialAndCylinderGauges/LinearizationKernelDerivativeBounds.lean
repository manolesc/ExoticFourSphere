import MonopoleEquations.RadialAndCylinderGauges.ExponentialSymmetryEquivariance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace BranchedLinearizationKernel

lemma contDiff_fieldSymmetryAction [Fact FrameChangeActionProperties] : ContDiff ℝ ∞ (fieldSymmetryAction : SpinGaugeMonoid 2 2 → _) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hX, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hX

lemma scaledDerivBigONearOrigin_of_toCylinderFrame_eq [Fact LeftHalfPlaneExpBoundCalculus] [Fact ScaledDerivBigOIffExpBound] [Fact ScaledDerivBigOCalculus] [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] (y : Fin 4 → ℝ)
    (v v' : ℂ → FieldSpace) (hv : ContDiff ℝ ∞ v) (hv' : ContDiffOn ℝ ∞ v' puncturedPlane)
    (hf : toCylinderFrame v' = fun w => fieldSymmetryAction (1, 1, torusExpIm y w) (toCylinderFrameOfBranched v w)) : ScaledDerivBigONearOrigin 0 1 v' := by
  obtain ⟨hmainA, -, -, hact, -⟩ := (Fact.out : LeftHalfPlaneExpBoundCalculus) (FieldSpace →L[ℝ] FieldSpace) FieldSpace FieldSpace 0 1 zero_lt_one
  obtain ⟨hmainV, -⟩ := (Fact.out : LeftHalfPlaneExpBoundCalculus) FieldSpace FieldSpace FieldSpace 0 1 zero_lt_one
  obtain ⟨-, -, -, hball, -⟩ := (Fact.out : ScaledDerivBigOCalculus) FieldSpace FieldSpace FieldSpace 1 one_pos
  have hexp_sm : ContDiff ℝ ∞ fun w : ℂ => v (Complex.exp w) := hv.comp Complex.contDiff_exp
  have hT : ScaledDerivBigONearOrigin 0 1 v := (hball v hv.contDiffOn).1
  obtain ⟨C0, hC0⟩ := ((Fact.out : ScaledDerivBigOIffExpBound) FieldSpace 0 1 v one_pos hv.contDiffOn).1 hT
  rw [Real.log_one] at hC0
  obtain ⟨C1, hC1⟩ := (hmainV 0 0 _ C0 hexp_sm.contDiffOn hC0).2.2.2.2.2.2 (2 / 3) (by norm_num)
  simp only [zero_mul, zero_div] at hC1
  have hVsm : ContDiff ℝ ∞ fun w : ℂ => v (Complex.exp (((2 / 3 : ℝ) : ℂ) * w)) :=
    hv.comp (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  obtain ⟨C2, hC2⟩ := hact (-1 / 3) y
  have hAsm : ContDiff ℝ ∞ fun w : ℂ => fieldSymmetryAction (rotationLift ((-1 / 3) * w.im) (torusExp y w.im)) :=
    contDiff_fieldSymmetryAction.comp (contDiff_rotationLift_torusExp_im _ _)
  obtain ⟨C3, hC3⟩ := (hmainA 0 0 _ C2 hAsm.contDiffOn hC2).2.2.2.2.1
    (ContinuousLinearMap.id ℝ (FieldSpace →L[ℝ] FieldSpace)) _ C1 hVsm.contDiffOn hC1
  have h00 : (0 : ℝ) + 0 = 0 := add_zero 0
  rw [h00] at hC3
  have hpb : ContDiffOn ℝ ∞ v' (puncturedDisc (2 * 1)) := hv'.mono (fun z hz => hz.2)
  refine ((Fact.out : ScaledDerivBigOIffExpBound) FieldSpace 0 1 v' one_pos hpb).2 ⟨C3, ?_⟩
  rw [Real.log_one]
  have : (fun w => v' (Complex.exp w)) = fun w => (ContinuousLinearMap.id ℝ (FieldSpace →L[ℝ] FieldSpace))
      (fieldSymmetryAction (rotationLift ((-1 / 3) * w.im) (torusExp y w.im))) (v (Complex.exp (((2 / 3 : ℝ) : ℂ) * w))) := by
    funext w; rw [apply_exp_eq_fieldSymmetryAction_rotationLift y v v' hf w]; rfl
  rw [this]
  exact hC3

end BranchedLinearizationKernel
end MonopoleEquations
