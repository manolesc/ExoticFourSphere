import MonopoleEquations.ControlledCharts.TubeAndCornerChartProperties
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FrameCarryingCovering
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts]

lemma realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ComplexTwoSpace) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  obtain ⟨L, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have := L.symm_apply_apply z
  rw [h1, h2] at this
  exact this

lemma complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  obtain ⟨L, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have := L.apply_symm_apply x
  rw [h1, h2] at this
  exact this

lemma continuous_realFourSpaceToComplexPair : Continuous realFourSpaceToComplexPair := by
  obtain ⟨L, -, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← h2]; exact L.symm.continuous

lemma continuous_complexPairToRealFourSpace : Continuous complexPairToRealFourSpace := by
  obtain ⟨L, h1, -⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← h1]; exact L.continuous

lemma tendsto_realFourSpaceToComplexPair (z : ComplexTwoSpace) : Tendsto realFourSpaceToComplexPair (𝓝 (complexPairToRealFourSpace z)) (𝓝 z) := by
  have := continuous_realFourSpaceToComplexPair.tendsto (complexPairToRealFourSpace z)
  rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this

lemma isSmoothNear_comp_realFourSpaceToComplexPair {g : ComplexTwoSpace → ℝ} {y : RealFourSpace} (h : IsSmoothNear g (realFourSpaceToComplexPair y)) : IsSmoothNear (g ∘ realFourSpaceToComplexPair) y := by
  obtain ⟨L, -, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have ht : Tendsto realFourSpaceToComplexPair (𝓝 y) (𝓝 (realFourSpaceToComplexPair y)) := continuous_realFourSpaceToComplexPair.tendsto y
  unfold IsSmoothNear at *
  filter_upwards [ht.eventually h] with z hz
  have : ContDiffAt ℝ ∞ realFourSpaceToComplexPair z := by rw [← h2]; exact L.symm.contDiff.contDiffAt
  exact hz.comp z this

lemma complexStructureSign_one : complexStructureSign (1 : RealFourSpace →L[ℝ] RealFourSpace) = 1 := by
  show ⟪complexStructure (EuclideanSpace.single 0 1), complexStructure (EuclideanSpace.single 0 1)⟫ = 1
  rw [real_inner_self_eq_norm_sq, (Fact.out : OrthogonalComplexStructureFacts).norm_complexStructure]
  simp

end

section
variable [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus]

lemma fderiv_complexStructure_of_isHolomorphicWithSignAt {Φ : ComplexTwoSpace → ComplexTwoSpace} {σ : ℝ} {q : ComplexTwoSpace} (h : IsHolomorphicWithSignAt Φ σ q) :
    (σ = 1 ∧ ∀ v, fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace q) (complexStructure v) = complexStructure (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace q) v)) ∨
    (σ = -1 ∧ ∀ v, fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace q) (complexStructure v) = -complexStructure (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace q) v)) := by
  rcases h with ⟨hs, han, -⟩ | ⟨hs, Ψ, hΨ, han, -⟩
  · left
    refine ⟨hs, ?_⟩
    have han' : AnalyticAt ℂ Φ (realFourSpaceToComplexPair (complexPairToRealFourSpace q)) := by rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace]
    exact ((Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt (Φ := Φ) (x := complexPairToRealFourSpace q) han').2.1.self_of_nhds
  · right
    refine ⟨hs, ?_⟩
    have han' : AnalyticAt ℂ Ψ (realFourSpaceToComplexPair (complexPairToRealFourSpace q)) := by rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace]
    have h1 := ((Fact.out : HolomorphicMapCalculus).smooth_antilinear_conjComp_of_analyticAt (Φ := Ψ) (x := complexPairToRealFourSpace q) han').2.1.self_of_nhds
    have heq : realMapOfComplexPairMap Φ =ᶠ[𝓝 (complexPairToRealFourSpace q)] realMapOfComplexPairMap (conjComplexPair ∘ Ψ) := by
      filter_upwards [(tendsto_realFourSpaceToComplexPair q).eventually hΨ] with z hz
      show complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair z)) = complexPairToRealFourSpace ((conjComplexPair ∘ Ψ) (realFourSpaceToComplexPair z))
      rw [hz]
    rw [heq.fderiv_eq]
    exact h1

end

end MonopoleEquations.FrameCarryingCovering
