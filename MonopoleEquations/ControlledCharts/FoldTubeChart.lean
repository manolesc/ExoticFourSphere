import MonopoleEquations.ControlledCharts.GluedFrameCarrying
open scoped ContDiff Topology Real RealInnerProductSpace Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldChartGluing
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

lemma tendsto_realFourSpaceToComplexPair (z : ComplexTwoSpace) : Tendsto realFourSpaceToComplexPair (𝓝 (complexPairToRealFourSpace z)) (𝓝 z) := by
  have := continuous_realFourSpaceToComplexPair.tendsto (complexPairToRealFourSpace z)
  rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this

lemma contDiffAt_realFourSpaceToComplexPair (y : RealFourSpace) : ContDiffAt ℝ ∞ realFourSpaceToComplexPair y := by
  obtain ⟨L, -, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← h2]; exact L.symm.contDiff.contDiffAt

lemma contDiffAt_complexPairToRealFourSpace (z : ComplexTwoSpace) : ContDiffAt ℝ ∞ complexPairToRealFourSpace z := by
  obtain ⟨L, h1, -⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← h1]; exact L.contDiff.contDiffAt

lemma realMapOfComplexPairMap_apply (Φ : ComplexTwoSpace → ComplexTwoSpace) (z : ComplexTwoSpace) : realMapOfComplexPairMap Φ (complexPairToRealFourSpace z) = complexPairToRealFourSpace (Φ z) := by
  simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]

lemma tubeChartInv_tubeChart {k : Parameters} {D : TubeFace} (hinj : InjOn (tubeChart k D) (tubeDomain k D)) {p : ComplexTwoSpace} (hp : p ∈ tubeDomain k D) :
    tubeChartInv k D (tubeChart k D p) = p := by
  have h : ∃ p' ∈ tubeDomain k D, tubeChart k D p' = tubeChart k D p := ⟨p, hp, rfl⟩
  unfold tubeChartInv
  rw [dif_pos h]
  exact hinj h.choose_spec.1 hp h.choose_spec.2

lemma eventually_tubeChart_tubeChartInv_and_isSmoothNear {k : Parameters} {D : TubeFace} (hinj : InjOn (tubeChart k D) (tubeDomain k D)) (hopen : IsOpen (tubeDomain k D))
    {P : ComplexTwoSpace} (hP : P ∈ tubeDomain k D) (hl : IsSmoothLocalDiffeomorphAt (tubeChart k D) P) :
    (∀ᶠ u in 𝓝 (tubeChart k D P), tubeChartInv k D u ∈ tubeDomain k D ∧ tubeChart k D (tubeChartInv k D u) = u) ∧
    IsSmoothNear (realMapOfComplexPairMap (tubeChartInv k D)) (complexPairToRealFourSpace (tubeChart k D P)) := by
  set ℓ := hl.localInverse
  have hcont : ContinuousAt ℓ (tubeChart k D P) := hl.localInverse_contMDiffAt.continuousAt
  have hℓP : ℓ (tubeChart k D P) = P := hl.localInverse_left_inv hl.localInverse_mem_target
  have h1 : ∀ᶠ u in 𝓝 (tubeChart k D P), ℓ u ∈ tubeDomain k D :=
    hcont.preimage_mem_nhds (by rw [hℓP]; exact hopen.mem_nhds hP)
  have h2 : ∀ᶠ u in 𝓝 (tubeChart k D P), tubeChart k D (ℓ u) = u := hl.localInverse_eventuallyEq_right
  have h3 : ∀ᶠ u in 𝓝 (tubeChart k D P), u ∈ ℓ.source :=
    hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source
  have key : ∀ᶠ u in 𝓝 (tubeChart k D P), tubeChartInv k D u = ℓ u ∧ ℓ u ∈ tubeDomain k D ∧ tubeChart k D (ℓ u) = u ∧
      u ∈ ℓ.source := by
    filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
    refine ⟨?_, hu1, hu2, hu3⟩
    have := tubeChartInv_tubeChart hinj hu1
    rw [hu2] at this
    exact this
  constructor
  · filter_upwards [key] with u hu
    rw [hu.1]
    exact ⟨hu.2.1, hu.2.2.1⟩
  · have key2 := key.eventually_nhds
    unfold IsSmoothNear
    filter_upwards [(tendsto_realFourSpaceToComplexPair (tubeChart k D P)).eventually key2] with y hy
    have hcd : ContDiffAt ℝ ∞ ℓ (realFourSpaceToComplexPair y) := by
      have := hl.localInverse_contMDiffOn.contMDiffAt
        (hl.localInverse_open_source.mem_nhds hy.self_of_nhds.2.2.2)
      exact contMDiffAt_iff_contDiffAt.mp this
    have heq : realMapOfComplexPairMap (tubeChartInv k D) =ᶠ[𝓝 y] complexPairToRealFourSpace ∘ ℓ ∘ realFourSpaceToComplexPair := by
      filter_upwards [(continuous_realFourSpaceToComplexPair.tendsto y).eventually hy] with z hz
      show complexPairToRealFourSpace (tubeChartInv k D (realFourSpaceToComplexPair z)) = complexPairToRealFourSpace (ℓ (realFourSpaceToComplexPair z))
      rw [hz.1]
    exact ((contDiffAt_complexPairToRealFourSpace _).comp y (hcd.comp y (contDiffAt_realFourSpaceToComplexPair y))).congr_of_eventuallyEq heq

end
end MonopoleEquations.FoldChartGluing
