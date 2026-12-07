import MonopoleEquations.ControlledCharts.BasePotentialIncrement
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledChartPotentialBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem isSmoothNear_const_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E} (a : ℝ)
    (hf : IsSmoothNear f x) : IsSmoothNear (fun y => a * f y) x := by
  filter_upwards [hf] with y hy using contDiffAt_const.mul hy

theorem abs_inner_apply_self_le (T : RealFourSpace →L[ℝ] RealFourSpace) (v : RealFourSpace) : |⟪T v, v⟫| ≤ ‖T‖ * ‖v‖ ^ 2 := by
  calc |⟪T v, v⟫| ≤ ‖T v‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖T‖ * ‖v‖ * ‖v‖ := by gcongr; exact T.le_opNorm v
    _ = _ := by ring

section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus]

theorem complexSecondDeriv_const_add (K : ℝ) (g : RealFourSpace → ℝ) (x : RealFourSpace) (hg : IsSmoothNear g x) :
    complexSecondDeriv (fun y => K + g y) x = complexSecondDeriv g x := by
  have h1 := ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_add_sub (isSmoothNear_const K x) hg).1
  have h2 : complexSecondDeriv (fun _ : RealFourSpace => K) x = 0 := by
    have := (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_const_add_linear K 0 x
    simpa using this
  rw [h1, h2, zero_add]

theorem abs_inner_complexSecondDeriv_le {g : RealFourSpace → ℝ} {x : RealFourSpace} (hg : IsSmoothNear g x) (C : ℝ) (h2 : ‖iteratedFDeriv ℝ 2 g x‖ ≤ C) (v : RealFourSpace) :
    |⟪complexSecondDeriv g x v, v⟫| ≤ C * ‖v‖ ^ 2 :=
  (abs_inner_apply_self_le _ v).trans (by gcongr; exact ((Fact.out : ComplexSecondDerivCalculus).norm_complexSecondDeriv_le hg).trans h2)

theorem scaledChartDepth_eq (c : ConstantChoice) (D : TubeFace) (p : ComplexTwoSpace) (α β : ℝ) : scaledChartDepth c D p α β = fun y =>
    (tubeLogWeight c.initialDepth D p - faceMultiplicity D * rampedDepthCorrection c.initialDepth D p.2) + ((-(faceMultiplicity D * α)) • firstCoordinateCLM) y +
      faceMultiplicity D * rampedDepthCorrection c.initialDepth D (p.2 + β * (realFourSpaceToComplexPair y).2) := by
  funext y; simp only [scaledChartDepth, firstCoordinateCLM_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]; ring

theorem isSmoothNear_scaledChartDepth (c : ConstantChoice) (D : TubeFace) (p : ComplexTwoSpace) (α β : ℝ) (x : RealFourSpace)
    (hG : IsSmoothNear (fun y => rampedDepthCorrection c.initialDepth D (p.2 + β * (realFourSpaceToComplexPair y).2)) x) : IsSmoothNear (scaledChartDepth c D p α β) x := by
  rw [scaledChartDepth_eq]
  refine isSmoothNear_add (isSmoothNear_of_contDiff (contDiff_const.add (ContinuousLinearMap.contDiff _)) x) (isSmoothNear_const_mul _ hG)

theorem hasFDerivAt_scaledChartDepth (c : ConstantChoice) (D : TubeFace) (p : ComplexTwoSpace) (α β : ℝ) (x : RealFourSpace)
    (hG : IsSmoothNear (fun y => rampedDepthCorrection c.initialDepth D (p.2 + β * (realFourSpaceToComplexPair y).2)) x) :
    HasFDerivAt (scaledChartDepth c D p α β) ((-(faceMultiplicity D * α)) • firstCoordinateCLM +
      faceMultiplicity D • fderiv ℝ (fun y => rampedDepthCorrection c.initialDepth D (p.2 + β * (realFourSpaceToComplexPair y).2)) x) x := by
  rw [scaledChartDepth_eq]
  have hd := (hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have := ((hasFDerivAt_const (tubeLogWeight c.initialDepth D p - faceMultiplicity D * rampedDepthCorrection c.initialDepth D p.2) x).add
    ((-(faceMultiplicity D * α)) • firstCoordinateCLM).hasFDerivAt).add (hd.const_mul (faceMultiplicity D))
  exact this.congr_fderiv (by rw [zero_add])

theorem complexSecondDeriv_scaledChartDepth (c : ConstantChoice) (D : TubeFace) (p : ComplexTwoSpace) (α β : ℝ) (x : RealFourSpace)
    (hG : IsSmoothNear (fun y => rampedDepthCorrection c.initialDepth D (p.2 + β * (realFourSpaceToComplexPair y).2)) x) :
    complexSecondDeriv (scaledChartDepth c D p α β) x = faceMultiplicity D • complexSecondDeriv (fun y => rampedDepthCorrection c.initialDepth D (p.2 + β * (realFourSpaceToComplexPair y).2)) x := by
  rw [scaledChartDepth_eq]
  have h1 : IsSmoothNear (fun y : RealFourSpace => (tubeLogWeight c.initialDepth D p - faceMultiplicity D * rampedDepthCorrection c.initialDepth D p.2) + ((-(faceMultiplicity D * α)) • firstCoordinateCLM) y) x :=
    isSmoothNear_of_contDiff (contDiff_const.add (ContinuousLinearMap.contDiff _)) x
  rw [((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_add_sub h1 (isSmoothNear_const_mul (faceMultiplicity D) hG)).1, (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_const_add_linear,
    (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_const_mul _ hG, zero_add]

end
end MonopoleEquations.ScaledChartPotentialBounds
