import MonopoleEquations.NeckMetricEstimates.SmoothnessOfFrame
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SmoothParameterDependence
open MonopoleEquations.BubbleGluing

theorem contDiffAt_frame_and_logVolumeRatio [Fact ProfileJetBounds] [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB c : ℝ}
    (hH : K.StandingHypotheses D CB) (hA : K.UniformlyPositive c) {Z : TwoParameterSpace} (hZ : Z.2 ∈ K.gluingRegion Z.1.1) :
    ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.frame Z.1.1 Z.1.2 Z.2) Z ∧
      ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.logVolumeRatio Z.1.1 Z.1.2 Z.2) Z := by
  have hO : ∀ᶠ Z' : TwoParameterSpace in 𝓝 Z, Z'.2 ∈ K.gluingRegion Z'.1.1 :=
    ((isOpen_setOf_mem_gluingRegion hH hA).preimage (contDiff_fst_fst.continuous.prodMk continuous_snd)).mem_nhds hZ
  have hgood : ∀ᶠ Z' in 𝓝 Z, (realFourSpaceToComplexPair Z'.2).2 ∈ K.gluing.cuspComplement ∧ K.IsAdmissibleHeightDepth Z'.1.1 (BubblingData.height Z'.2) (K.baseDepth Z'.2) := by
    filter_upwards [hO] with Z' h using ⟨h.1, (hA.2 _ Z'.1.2 _ h).1.2.2.2⟩
  have hPt := (hA.2 Z.1.1 Z.1.2 Z.2 hZ).1
  have hL := (hA.2 Z.1.1 Z.1.2 Z.2 hZ).2
  obtain ⟨⟨ph, -, -, hPrim⟩, hinv, -⟩ := (Fact.out : CoframeSpec) K Z.1.1 Z.1.2 Z.2 hH.1 hPt
  have hz := hZ.1
  have hR := hPt.2.2.2
  refine ⟨contDiffAt_frame hH hz hR hgood hPrim.2.2 hinv hL.1, contDiffAt_logVolumeRatio hH hz hR hgood hPrim.2.2 ?_⟩
  rcases hL.2.2 with h | h
  · exact Or.inl h.1
  · exact Or.inr h

end MonopoleEquations.SmoothParameterDependence

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.SmoothParameterDependence

theorem frameSmoothAndDeckInvariant_holds [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] [Fact StandingHypothesesConsequences] [Fact ProfileJetBounds] [Fact CovariantUnderBaseDataChange] [Fact FibreDataCarrySpec] :
    FrameSmoothAndDeckInvariant := by
  intro K D CB c hH hA
  refine ⟨isOpen_setOf_mem_gluingRegion hH hA, ?_, fun p σ j k m x hx => ⟨deckTranslation_mem_gluingRegion hH hx, carriesFrameFunctionAtPoint_deckTranslation hH hA hx⟩,
    fun p σ σ' x hx hb => carriesFrameFunctionAtPoint_id_of_le_baseDepth hH hA hx hb⟩
  intro p σ x hx
  have hO : ∀ᶠ Z : TwoParameterSpace in 𝓝 ((p, σ), x), Z.2 ∈ K.gluingRegion Z.1.1 :=
    ((isOpen_setOf_mem_gluingRegion hH hA).preimage (contDiff_fst_fst.continuous.prodMk continuous_snd)).mem_nhds hx
  refine ⟨?_, ?_, frame_isInvertible hH.1 (hA.2 p σ x hx).1 (hA.2 p σ x hx).2⟩
  · filter_upwards [hO] with Z hZ using (contDiffAt_frame_and_logVolumeRatio hH hA hZ).1
  · filter_upwards [hO] with Z hZ using (contDiffAt_frame_and_logVolumeRatio hH hA hZ).2

instance instFactBubblingPotentialSmooth
    [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] [Fact StandingHypothesesConsequences] [Fact ProfileJetBounds] [Fact CovariantUnderBaseDataChange] [Fact FibreDataCarrySpec] :
    Fact FrameSmoothAndDeckInvariant := ⟨frameSmoothAndDeckInvariant_holds⟩

end MonopoleEquations.BubbleGluing
