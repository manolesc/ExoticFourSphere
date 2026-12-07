import MonopoleEquations.CollarDepthCharts.GeometricChartLogConformal
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogConformalDepthChart
open MonopoleEquations.BubbleGluing

theorem carriesFrameFunctionAtPoint_frameOfSchedule (K : BubblingData) (p : ℝ) (sg : ℝ → ℝ) (e' : Frame) (f' : RealFourSpace → ℝ) (φ : RealFourSpace → RealFourSpace) (σ : ℝ) (y : RealFourSpace)
    (h : CarriesFrameFunctionAtPoint (K.frame p (sg (BubblingData.height y))) e' (K.logVolumeRatio p (sg (BubblingData.height y))) f' φ σ y) :
    IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (K.frameOfSchedule p sg) e' φ y) True ∧ complexStructureSign (frameChangeDerivative (K.frameOfSchedule p sg) e' φ y) = σ ∧ K.logVolumeRatioOfSchedule p sg y = f' (φ y) := by
  have e1 : frameChangeDerivative (K.frameOfSchedule p sg) e' φ y = frameChangeDerivative (K.frame p (sg (BubblingData.height y))) e' φ y := by simp only [frameChangeDerivative, BubblingData.frameOfSchedule]
  have e2 : K.logVolumeRatioOfSchedule p sg y = K.logVolumeRatio p (sg (BubblingData.height y)) y := by simp only [BubblingData.logVolumeRatioOfSchedule]
  obtain ⟨h1, h2, h3⟩ := h
  rw [e1, e2]; exact ⟨h1, h2, h3⟩

theorem height_logConformalDepthMap (c : ConstantChoice) (g : GluingData) (y : RealFourSpace) : BubblingData.height (logConformalDepthMap c g y) = c.lengthOffset + logConformalFactor c g y := by
  simp [BubblingData.height, logConformalDepthMap]

theorem carriesFrameFunctionAt_comp_logConformalDepthMap [Fact OrthogonalComplexStructureFacts] [Fact CarriesFrameFunctionProperties] (a : DeformationData) (C₁ : ℝ) (hadm : a.IsAdmissible C₁) (hS : ScheduleProperties a)
    (hT : DepthMapProperties a) (hsmooth : SmoothnessCondition a) (hk1 : 1 ≤ a.constantData.kappa * √a.constantData.gluing.depth) (s : ℝ) (x : RealFourSpace) (hx : x ∈ a.domainAwayFromTube)
    (ψ : RealFourSpace → RealFourSpace) (e' : Frame) (f' : RealFourSpace → ℝ) (σ : ℝ) (Q : RealFourSpace → Prop)
    (hQ : ∀ y ∈ a.constantData.gluingRegion (DeformationData.widthParameter s), Q y → IsSmoothNear ψ y ∧ CarriesFrameFunctionAtPoint (a.constantData.frame (DeformationData.widthParameter s) (a.schedule s (BubblingData.height y))) e'
      (a.constantData.logVolumeRatio (DeformationData.widthParameter s) (a.schedule s (BubblingData.height y))) f' ψ σ y)
    (hev : ∀ᶠ y in 𝓝 x, y ∈ a.domainAwayFromTube ∧ Q (logConformalDepthMap a.constantData.constants a.constantData.gluing y) ∧ a.pathGeometricChart s y = logConformalDepthMap a.constantData.constants a.constantData.gluing y) :
    CarriesFrameFunctionAt (a.pulledBackFrame s) e' (a.pulledBackLogVolumeRatio s) f' (ψ ∘ logConformalDepthMap a.constantData.constants a.constantData.gluing) σ x := by
  have hxZ : secondComplexCoordinate x ∈ a.constantData.gluing.cuspComplement := hx.1.1
  have hP : ∀ᶠ y in 𝓝 x, a.pathGeometricChart s y ∈ a.constantData.gluingRegion (DeformationData.widthParameter s) ∧ Q (a.pathGeometricChart s y) := by
    filter_upwards [hev] with y ⟨hyU, hyQ, hyΘ⟩
    exact ⟨((hT s).1 y hyU).1, hyΘ ▸ hyQ⟩
  have hP' := eventually_nhds_geometricChart a C₁ hadm hS hk1 s x hxZ (P := fun y => y ∈ a.constantData.gluingRegion (DeformationData.widthParameter s) ∧ Q y) hP
  have hx' := hP'.self_of_nhds
  have c2 : CarriesFrameFunctionAt (a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) e' (a.constantData.logVolumeRatioOfSchedule (DeformationData.widthParameter s) (a.schedule s)) f' ψ σ (a.pathGeometricChart s x) := by
    refine ⟨(hQ _ hx'.1 hx'.2).1, ?_⟩
    filter_upwards [hP'] with y' ⟨h1, h2⟩
    exact carriesFrameFunctionAtPoint_frameOfSchedule a.constantData _ _ _ _ _ _ _ (hQ y' h1 h2).2
  have hinv : ∀ᶠ y' in 𝓝 (a.pathGeometricChart s x), (a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s) y').IsInvertible := by
    filter_upwards [hP'] with y' h
    exact (hadm.geometricChartProperties.frame_isSmoothNear (DeformationData.widthParameter s) (a.schedule s (BubblingData.height y')) y' h.1).2.2
  have ct := (Fact.out : CarriesFrameFunctionProperties).trans (carriesFrameFunctionAt_geometricChart a hT hsmooth s x hx) c2 hinv
  rw [one_mul] at ct
  refine (Fact.out : CarriesFrameFunctionProperties).congr ct ?_
  filter_upwards [hev] with y ⟨_, _, hyΘ⟩
  simp only [Function.comp, hyΘ]

end MonopoleEquations.LogConformalDepthChart
