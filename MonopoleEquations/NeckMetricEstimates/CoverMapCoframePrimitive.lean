import MonopoleEquations.NeckMetricEstimates.TriangularCoordChange
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace CoverMap

theorem scalars_withBaseData_eq_of_height_eq (K : BubblingData) (D D' : HolomorphicFibreData) (b b' : ℂ → ℝ) {y y' : RealFourSpace} (ha : BubblingData.height y' = BubblingData.height y)
    (hb : b' (realFourSpaceToComplexPair y').2 = b (realFourSpaceToComplexPair y).2) (q : ℝ) :
    (K.withBaseData D' b').baseDepth y' = (K.withBaseData D b).baseDepth y ∧ (K.withBaseData D' b').widthAt q y' = (K.withBaseData D b).widthAt q y ∧
    (K.withBaseData D' b').shiftedHeight y' = (K.withBaseData D b).shiftedHeight y ∧ (K.withBaseData D' b').widthCutoff q y' = (K.withBaseData D b).widthCutoff q y ∧
    (K.withBaseData D' b').interpolationWeight q y' = (K.withBaseData D b).interpolationWeight q y := by
  have h0 : (K.withBaseData D' b').baseDepth y' = (K.withBaseData D b).baseDepth y := hb
  have h1 : (K.withBaseData D' b').widthAt q y' = (K.withBaseData D b).widthAt q y := by
    simp only [BubblingData.widthAt, h0]; rfl
  have h2 : (K.withBaseData D' b').shiftedHeight y' = (K.withBaseData D b).shiftedHeight y := by
    simp only [BubblingData.shiftedHeight, ha, h0]
  have h3 : (K.withBaseData D' b').widthCutoff q y' = (K.withBaseData D b).widthCutoff q y := by
    simp only [BubblingData.widthCutoff, h1, h2]
  have h4 : (K.withBaseData D' b').interpolationWeight q y' = (K.withBaseData D b).interpolationWeight q y := by
    simp only [BubblingData.interpolationWeight, BubblingData.neckCutoff, BubblingData.oppositeHeight, h0, h1, ha]; rfl
  exact ⟨h0, h1, h2, h3, h4⟩

theorem isRegularPoint_coverMap_of_baseMapLift (K : BubblingData) (D' : HolomorphicFibreData) (b' : ℂ → ℝ) (φ : ℂ → ℂ) (a p : ℝ) (x : RealFourSpace)
    (h : (K.withBaseData D' b').IsRegularPoint p 0 (BubblingData.baseMapLift φ x)) : (K.withBaseData D' b').IsRegularPoint p 0 (coverMap φ a x) := by
  have e1 : (realFourSpaceToComplexPair (coverMap φ a x)).2 = (realFourSpaceToComplexPair (BubblingData.baseMapLift φ x)).2 := by rw [realFourSpaceToComplexPair_coverMap_snd, realFourSpaceToComplexPair_baseMapLift_snd]
  have e2 : BubblingData.height (coverMap φ a x) = BubblingData.height (BubblingData.baseMapLift φ x) := by rw [height_coverMap, height_baseMapLift]
  unfold BubblingData.IsRegularPoint BubblingData.baseDepth at *
  rw [e1, e2]; exact h

def coframePrimitive (ph Z : ℂ → ℂ) (y : RealFourSpace) : RealFourSpace := complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2, Z (realFourSpaceToComplexPair y).2)

theorem realFourSpaceToComplexPair_coframePrimitive (ph Z : ℂ → ℂ) (y : RealFourSpace) : realFourSpaceToComplexPair (coframePrimitive ph Z y) = ((realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2, Z (realFourSpaceToComplexPair y).2) := by
  simp [coframePrimitive, realFourSpaceToComplexPair_complexPairToRealFourSpace]

end CoverMap
end MonopoleEquations.BubbleGluing
