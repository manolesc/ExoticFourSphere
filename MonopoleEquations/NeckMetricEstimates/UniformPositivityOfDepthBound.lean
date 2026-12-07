import MonopoleEquations.NeckMetricEstimates.BaseDataCoordinateIdentities
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.UniformPositivityByDepth
open MonopoleEquations.BubbleGluing MonopoleEquations.SmoothParameterDependence

theorem le_depth_div_three_of_standingHypotheses {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (h : K.StandingHypotheses D CB) : CB ≤ K.gluing.depth / 3 := by
  obtain ⟨hn, -, -, hCB, h1000, -, -, -⟩ := h
  obtain ⟨hA, hκ, hκ1, -, hlarge⟩ := hn
  have hs0 : 0 ≤ √K.gluing.depth := Real.sqrt_nonneg _
  have hks : K.kappa * √K.gluing.depth ≤ 1 / 10 ^ 6 * √K.gluing.depth := mul_le_mul_of_nonneg_right hκ1 hs0
  have hsbig : 10 ^ 8 ≤ √K.gluing.depth := by linarith
  have hL : 0 ≤ K.gluing.depth := by
    by_contra hneg
    have := Real.sqrt_eq_zero_of_nonpos (not_le.mp hneg).le
    linarith
  have hss : √K.gluing.depth * √K.gluing.depth = K.gluing.depth := Real.mul_self_sqrt hL
  have hCBs : CB ≤ √K.gluing.depth := by linarith
  nlinarith

theorem isUniformlyPositive_of_le_baseDepth [Fact FibreDataCarrySpec] [Fact CovariantUnderBaseDataChange] [Fact StandingHypothesesConsequences] {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB c : ℝ}
    (hK : K.StandingHypotheses D CB)
    (hc : ∀ (ζ : ℂ → ℂ) (b : ℂ → ℝ) p x, (K.withBaseData (cuspBaseData K ζ b) b).IsRegularPoint p 0 x →
      (∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, b y = -2 * (ζ y).re) →
      (K.withBaseData (cuspBaseData K ζ b) b).shiftedHeight x < 11 / 20 * (K.withBaseData (cuspBaseData K ζ b) b).widthAt p x →
      (K.withBaseData (cuspBaseData K ζ b) b).IsUniformlyPositive p 0 x c)
    {p σ : ℝ} {x : RealFourSpace} (hx : x ∈ K.gluingRegion p) (hbe : CB ≤ K.baseDepth x) : K.IsUniformlyPositive p σ x c := by
  have hH := (Fact.out : StandingHypothesesConsequences) K D CB hK
  obtain ⟨-, -, -, hreg, hb13, -⟩ := hH.1 _ hx.1
  have hPt := hH.2 p σ x hx
  have hCB1 : (1 : ℝ) ≤ CB := hK.2.2.2.1
  have hbe' : CB ≤ K.baseData.depth (realFourSpaceToComplexPair x).2 := hbe
  obtain ⟨j, k, hjk⟩ := hb13 (by intro h0; linarith)
  obtain ⟨ζ, -, hζ, hcar⟩ := hK.2.2.2.2.2.2.2.exists_cusp_coord_of_le_depth σ j k _ hjk hbe'
  have hcar' : CarriesHolomorphicallyAt (K.baseData.baseData σ) (cuspBaseData K ζ K.baseData.depth) id (realFourSpaceToComplexPair x).2 := hcar
  have hreg' := ((Fact.out : FibreDataCarrySpec).2.2.2.1 _ _ _ (hreg σ) hcar').1
  have hPt' : (K.withBaseData (cuspBaseData K ζ K.baseData.depth) K.baseData.depth).IsRegularPoint p 0 x := ⟨hreg', hPt.2.1, hPt.2.2.1, hPt.2.2.2⟩
  have hlow := hc ζ K.baseData.depth p x hPt' (hζ.mono fun y hy => hy.1) hx.2.2
  have hcov := (Fact.out : CovariantUnderBaseDataChange) K (K.baseData.baseData σ) (cuspBaseData K ζ K.baseData.depth) K.baseData.depth K.baseData.depth id p x 0 c hK.1 hPt
    (by rw [baseMapLift_id_apply]; exact hPt') hcar' (Eventually.of_forall fun y => rfl)
  have h2 := hcov.2.1
  rw [baseMapLift_add_complexPairToRealFourSpace_zero, baseMapLift_id_apply] at h2
  exact h2.mpr hlow

end MonopoleEquations.UniformPositivityByDepth
