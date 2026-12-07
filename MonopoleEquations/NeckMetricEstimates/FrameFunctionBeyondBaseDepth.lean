import MonopoleEquations.NeckMetricEstimates.DeckTranslationFrameFunction
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SmoothParameterDependence
open MonopoleEquations.BubbleGluing

theorem carriesFrameFunctionAtPoint_id_of_le_baseDepth [Fact StandingHypothesesConsequences] [Fact FibreDataCarrySpec] [Fact CovariantUnderBaseDataChange] [Fact CoframeSpec] {K : BubblingData} {D : ℝ × ℝ → ℂ}
    {CB c : ℝ} (hH : K.StandingHypotheses D CB) (hA : K.UniformlyPositive c) {p σ σ' : ℝ} {x : RealFourSpace} (hx : x ∈ K.gluingRegion p)
    (hb : CB ≤ K.baseDepth x) : CarriesFrameFunctionAtPoint (K.frame p σ) (K.frame p σ') (K.logVolumeRatio p σ) (K.logVolumeRatio p σ') id 1 x := by
  obtain ⟨j, k, H⟩ := exists_cuspBaseData_of_standingHypotheses hH hx.1 hb
  obtain ⟨ζ, hζ, hev, hBC⟩ := H σ
  obtain ⟨ζ', hζ', hev', hBC'⟩ := H σ'
  have hPt := (hA.2 p σ x hx).1
  have hPt' := (hA.2 p σ' x hx).1
  have hL := (hA.2 p σ x hx).2
  have hN := hH.1
  have hbe : ContinuousAt K.baseData.depth (realFourSpaceToComplexPair x).2 := hPt.2.1.self_of_nhds.continuousAt
  have hne : K.baseData.depth (realFourSpaceToComplexPair x).2 ≠ 0 := by
    have h1 := hH.2.2.2.1
    have h2 : CB ≤ K.baseData.depth (realFourSpaceToComplexPair x).2 := hb
    exact ne_of_gt (by linarith)
  have hR := carriesHolomorphicallyAt_cuspBaseData (w := fun y => conj (K.gluing.twistedBaseCoord (y - K.gluing.torusLattice j k))) hζ hζ' hbe hne hev hev'
  have c1 := withBaseData_isUniformlyPositive_iff_and_carries_id (c := c) hN ((isRegularPoint_withBaseData_iff K p σ x).2 hPt) (isRegularPoint_cuspBaseData_of_carries hPt hBC) hBC
  have c2 := withBaseData_isUniformlyPositive_iff_and_carries_id (c := c) hN (isRegularPoint_cuspBaseData_of_carries hPt hBC) (isRegularPoint_cuspBaseData_of_carries hPt' hBC') hR
  have hBC'r := ((Fact.out : FibreDataCarrySpec).2.2.2.1 _ _ _ hPt'.1 hBC').2
  have c3 := withBaseData_isUniformlyPositive_iff_and_carries_id (c := c) hN (isRegularPoint_cuspBaseData_of_carries hPt' hBC') ((isRegularPoint_withBaseData_iff K p σ' x).2 hPt') hBC'r
  have L2 := c1.1.1 hL
  have L3 := c2.1.1 L2
  have i2 := frame_isInvertible (K := K.withBaseData (cuspBaseData K ζ K.baseData.depth) K.baseData.depth) (σ := 0) hN (isRegularPoint_cuspBaseData_of_carries hPt hBC) L2
  have i3 := frame_isInvertible (K := K.withBaseData (cuspBaseData K ζ' K.baseData.depth) K.baseData.depth) (σ := 0) hN (isRegularPoint_cuspBaseData_of_carries hPt' hBC') L3
  exact carriesFrameFunctionAtPoint_id_trans (carriesFrameFunctionAtPoint_id_trans (c1.2 hL) (c2.2 L2) i2) (c3.2 L3) i3

end MonopoleEquations.SmoothParameterDependence
