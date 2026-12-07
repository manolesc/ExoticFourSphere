import MonopoleEquations.TimeFunctionCharts.BubbleGluingConditions
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndpointChartDeckInjectivity
open MonopoleEquations.BubbleGluing

@[simp] theorem angleShift_apply_zero (a b : ℝ) (x : RealFourSpace) : TubeModelGeometry.angleShift a b x 0 = x 0 := by simp [TubeModelGeometry.angleShift]
@[simp] theorem angleShift_apply_one (a b : ℝ) (x : RealFourSpace) : TubeModelGeometry.angleShift a b x 1 = x 1 + a := by simp [TubeModelGeometry.angleShift]
@[simp] theorem angleShift_apply_two (a b : ℝ) (x : RealFourSpace) : TubeModelGeometry.angleShift a b x 2 = x 2 := by simp [TubeModelGeometry.angleShift]
@[simp] theorem angleShift_apply_three (a b : ℝ) (x : RealFourSpace) : TubeModelGeometry.angleShift a b x 3 = x 3 + b := by simp [TubeModelGeometry.angleShift]
@[simp] theorem negPlaneInvolution_apply_zero (x : RealFourSpace) : TubeModelGeometry.negPlaneInvolution x 0 = -x 0 := by simp [TubeModelGeometry.negPlaneInvolution]
@[simp] theorem negPlaneInvolution_apply_one (x : RealFourSpace) : TubeModelGeometry.negPlaneInvolution x 1 = x 1 := by simp [TubeModelGeometry.negPlaneInvolution]
@[simp] theorem negPlaneInvolution_apply_two (x : RealFourSpace) : TubeModelGeometry.negPlaneInvolution x 2 = -x 2 := by simp [TubeModelGeometry.negPlaneInvolution]
@[simp] theorem negPlaneInvolution_apply_three (x : RealFourSpace) : TubeModelGeometry.negPlaneInvolution x 3 = x 3 := by simp [TubeModelGeometry.negPlaneInvolution]

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (p : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace p) = p := by
  ext <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem geometricChart_apply_of_ne_zero (a : DeformationData) (s : ℝ) (x : RealFourSpace) (i : Fin 4) (hi : i ≠ 0) : a.pathGeometricChart s x i = x i := by
  fin_cases i <;> simp_all [DeformationData.pathGeometricChart, geometricChart]

theorem torusLattice_zero_zero (g : GluingData) : g.torusLattice 0 0 = 0 := by simp [GluingData.torusLattice]

theorem eq_of_mem_chartCuspComplement_of_height_eq {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hκ : 1 ≤ a.constantData.kappa * √a.depth) (hy : 0 ≤ a.constantData.widthExponent (DeformationData.widthParameter 1))
    {x x' : RealFourSpace} (hx : x ∈ chartCuspComplement a.constantData.gluing) (hx' : x' ∈ chartCuspComplement a.constantData.gluing) (hah : BubblingData.height (a.pathGeometricChart 1 x) = BubblingData.height (a.pathGeometricChart 1 x'))
    (h1 : x 1 = x' 1) (hz : secondComplexCoordinate x = secondComplexCoordinate x') : x = x' := by
  obtain ⟨_, _, hd⟩ := ok.depth_estimate a.stepFunctions a.constantData.kappa hκ (by linarith [ok.constant_bounds.2.2.2.2.2.2.2.2.2])
  obtain ⟨⟨Ti, -, hTi⟩, -⟩ := hd _ hy
  have hz2 : x 2 = x' 2 := congrArg Complex.re hz
  have hz3 : x 3 = x' 3 := congrArg Complex.im hz
  have hΘ : a.pathGeometricChart 1 x = a.pathGeometricChart 1 x' := by
    ext i
    by_cases hi : i = 0
    · subst hi; simpa [BubblingData.height] using hah
    · rw [geometricChart_apply_of_ne_zero a 1 x i hi, geometricChart_apply_of_ne_zero a 1 x' i hi]
      fin_cases i <;> simp_all
  rw [← (hTi x hx).1, ← (hTi x' hx').1]
  exact congrArg Ti hΘ

end MonopoleEquations.EndpointChartDeckInjectivity
