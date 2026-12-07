import MonopoleEquations.CollarDepthCharts.LogConformalDepthContinuity
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogConformalDepthChart
open MonopoleEquations.BubbleGluing

theorem complexStructureSign_one [Fact OrthogonalComplexStructureFacts] : complexStructureSign 1 = 1 := by
  have h : ‖complexStructure (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))‖ = 1 := by
    rw [(Fact.out : OrthogonalComplexStructureFacts).norm_complexStructure]; simp
  simp only [complexStructureSign, ContinuousLinearMap.one_apply, real_inner_self_eq_norm_sq, h]; norm_num

theorem carriesFrameFunctionAt_geometricChart [Fact OrthogonalComplexStructureFacts] (a : DeformationData) (hT : DepthMapProperties a) (hsmooth : SmoothnessCondition a) (s : ℝ) (x : RealFourSpace) (hx : x ∈ a.domainAwayFromTube) :
    CarriesFrameFunctionAt (a.pulledBackFrame s) (a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) (a.pulledBackLogVolumeRatio s) (a.constantData.logVolumeRatioOfSchedule (DeformationData.widthParameter s) (a.schedule s)) (a.pathGeometricChart s) 1 x := by
  refine ⟨((hT s).1 x hx).2.1, ?_⟩
  filter_upwards [(hsmooth.2.2.2 s x hx).1] with y hy
  rw [hy]; exact ⟨(Fact.out : OrthogonalComplexStructureFacts).isOrientedOrthogonalNormalizingIf_one True, complexStructureSign_one, rfl⟩

theorem eventually_nhds_apply_of_continuousOn_inverse {Θ Ti : RealFourSpace → RealFourSpace} {Z : Set RealFourSpace} {x : RealFourSpace} (hZ : IsOpen Z) (hTi : ContinuousOn Ti Z)
    (hx : Θ x ∈ Z) (hinv : ∀ y ∈ Z, Θ (Ti y) = y) (hTx : Ti (Θ x) = x) {P : RealFourSpace → Prop}
    (hP : ∀ᶠ y in 𝓝 x, P (Θ y)) : ∀ᶠ y' in 𝓝 (Θ x), P y' := by
  have hc : Tendsto Ti (𝓝 (Θ x)) (𝓝 x) := by
    have := (hTi.continuousAt (hZ.mem_nhds hx)).tendsto
    rwa [hTx] at this
  filter_upwards [hc.eventually hP, hZ.mem_nhds hx] with y' h1 h2
  rwa [hinv y' h2] at h1

theorem kappa_le_of_isAdmissible (a : DeformationData) (C₁ : ℝ) (hadm : a.IsAdmissible C₁) : a.constantData.kappa ≤ 1 / 10 ^ 6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := hadm.constant_bounds
  linarith

theorem yy_widthParameter_nonneg (a : DeformationData) (hS : ScheduleProperties a) (s : ℝ) : 0 ≤ a.constantData.widthExponent (DeformationData.widthParameter s) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hSs⟩ := hS
  exact (hSs s).1

theorem eventually_nhds_geometricChart (a : DeformationData) (C₁ : ℝ) (hadm : a.IsAdmissible C₁) (hS : ScheduleProperties a) (hk1 : 1 ≤ a.constantData.kappa * √a.constantData.gluing.depth) (s : ℝ)
    (x : RealFourSpace) (hx : secondComplexCoordinate x ∈ a.constantData.gluing.cuspComplement) {P : RealFourSpace → Prop} (hP : ∀ᶠ y in 𝓝 x, P (a.pathGeometricChart s y)) :
    ∀ᶠ y' in 𝓝 (a.pathGeometricChart s x), P y' := by
  obtain ⟨hZo, -, hrest⟩ := hadm.depth_estimate a.stepFunctions a.constantData.kappa hk1 (kappa_le_of_isAdmissible a C₁ hadm)
  obtain ⟨⟨Ti, hTi, hinv⟩, hpt⟩ := hrest (a.constantData.widthExponent (DeformationData.widthParameter s)) (yy_widthParameter_nonneg a hS s)
  have hxZ : x ∈ chartCuspComplement a.constantData.gluing := hx
  have hΘZ : a.pathGeometricChart s x ∈ chartCuspComplement a.constantData.gluing := by
    show secondComplexCoordinate (a.pathGeometricChart s x) ∈ a.constantData.gluing.cuspComplement
    rw [show secondComplexCoordinate (a.pathGeometricChart s x) = secondComplexCoordinate x from (hpt x hxZ).1]; exact hx
  exact eventually_nhds_apply_of_continuousOn_inverse hZo hTi.continuousOn hΘZ (fun y hy => (hinv y hy).2.1) (hinv x hxZ).1 hP

theorem geometricChart_eq_logConformalDepthMap (a : DeformationData) (C₁ : ℝ) (hadm : a.IsAdmissible C₁) (hS : ScheduleProperties a) (hk1 : 1 ≤ a.constantData.kappa * √a.constantData.gluing.depth) (s : ℝ)
    (y : RealFourSpace) (hy : secondComplexCoordinate y ∈ a.constantData.gluing.cuspComplement)
    (hc : logConformalFactor a.constantData.constants a.constantData.gluing y ≤ a.constantData.gluing.depth / 10 ^ 7 ∨ a.constantData.kappa * a.constantData.gluing.depth ≤ a.constantData.constants.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate y)) :
    a.pathGeometricChart s y = logConformalDepthMap a.constantData.constants a.constantData.gluing y := by
  obtain ⟨-, -, hrest⟩ := hadm.depth_estimate a.stepFunctions a.constantData.kappa hk1 (kappa_le_of_isAdmissible a C₁ hadm)
  obtain ⟨-, hpt⟩ := hrest (a.constantData.widthExponent (DeformationData.widthParameter s)) (yy_widthParameter_nonneg a hS s)
  obtain ⟨-, -, -, -, -, -, hdep, -⟩ := hpt y hy
  simp only [DeformationData.pathGeometricChart, geometricChart, logConformalDepthMap, hdep hc]

theorem continuousAt_logConformalFactor (a : DeformationData) (C₁ : ℝ) (hadm : a.IsAdmissible C₁) (x : RealFourSpace) (hx : secondComplexCoordinate x ∈ a.constantData.gluing.cuspComplement) :
    ContinuousAt (logConformalFactor a.constantData.constants a.constantData.gluing) x := by
  have hh : ContinuousAt (BubbleGluing.piecewiseDepth a.constantData.constants a.constantData.gluing) (secondComplexCoordinate x) :=
    (hadm.lowest_order_estimate.2.2.1.continuousOn).continuousAt (hadm.baseGeometry.isOpen_cuspComplement.mem_nhds hx)
  have h1 : ContinuousAt (fun y => BubbleGluing.piecewiseDepth a.constantData.constants a.constantData.gluing (secondComplexCoordinate y)) x := hh.comp continuous_secondComplexCoord.continuousAt
  have h2 : Continuous fun y : RealFourSpace => y 0 := by fun_prop
  exact h1.sub h2.continuousAt

theorem continuousAt_depth_secondComplexCoord (a : DeformationData) (C₁ : ℝ) (hadm : a.IsAdmissible C₁) (x : RealFourSpace) (hx : secondComplexCoordinate x ∈ a.constantData.gluing.cuspComplement) :
    ContinuousAt (fun y => a.constantData.baseData.depth (secondComplexCoordinate y)) x :=
  ((hadm.baseGeometry.contDiffOn_depth_contDiff_length_coeff.1.continuousOn).continuousAt (hadm.baseGeometry.isOpen_cuspComplement.mem_nhds hx)).comp continuous_secondComplexCoord.continuousAt

end MonopoleEquations.LogConformalDepthChart
