import MonopoleEquations.NeckMetricEstimates.CuspBaseData
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SmoothParameterDependence
open MonopoleEquations.BubbleGluing

theorem frame_isInvertible [Fact CoframeSpec] {K : BubblingData} {p σ : ℝ} {x : RealFourSpace} {c : ℝ} (hN : K.NumericalHypotheses) (hPt : K.IsRegularPoint p σ x)
    (hL : K.IsUniformlyPositive p σ x c) : (K.frame p σ x).IsInvertible :=
  (frameOfMetricCalculus_holds.isInvertible_frameOfMetric ((Fact.out : CoframeSpec) K p σ x hN hPt).2.1 hL.1.1).1

theorem realFourSpaceToComplexPair_add (x y : RealFourSpace) : realFourSpaceToComplexPair (x + y) = realFourSpaceToComplexPair x + realFourSpaceToComplexPair y := by
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [realFourSpaceToComplexPair]

theorem snd_realFourSpaceToComplexPair_deckTranslation (K : BubblingData) (j k m : ℤ) (x : RealFourSpace) : (realFourSpaceToComplexPair (K.deckTranslation j k m x)).2 = (realFourSpaceToComplexPair x).2 + K.gluing.torusLattice j k := by
  simp [BubblingData.deckTranslation, realFourSpaceToComplexPair_add, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem height_deckTranslation (K : BubblingData) (j k m : ℤ) (x : RealFourSpace) : BubblingData.height (K.deckTranslation j k m x) = BubblingData.height x := by
  simp [BubblingData.deckTranslation, BubblingData.height, complexPairToRealFourSpace]

theorem deckTranslation_eq (K : BubblingData) (j k m : ℤ) : K.deckTranslation j k m =
    fun y => BubblingData.baseMapLift (fun w => w + K.gluing.torusLattice j k) y + complexPairToRealFourSpace (((2 * π * (m : ℝ) : ℝ) : ℂ) * Complex.I, 0) := by
  funext y
  apply (complexPairToRealFourSpace_realFourSpaceToComplexPair _).symm.trans
  rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair (BubblingData.baseMapLift _ y + _)]
  congr 1
  simp only [BubblingData.deckTranslation, BubblingData.baseMapLift, realFourSpaceToComplexPair_add, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace] <;> ring

theorem height_comp_baseMapLift (φ : ℂ → ℂ) (x : RealFourSpace) : BubblingData.height (BubblingData.baseMapLift φ x) = BubblingData.height x := height_baseMapLift φ x

end MonopoleEquations.SmoothParameterDependence
