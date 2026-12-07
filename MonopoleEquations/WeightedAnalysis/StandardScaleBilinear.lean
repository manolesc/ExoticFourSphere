import MonopoleEquations.WeightedAnalysis.WeightedBilinearBounds
import MonopoleEquations.WeightedAnalysis.SectionBilinear

noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane

theorem standardScaleBilinearBounds [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] : StandardScaleBilinearBounds := by
  intro W _ _ _ σ s hs W' _ _ _ σ' s' hs' W'' _ _ _ σ'' s'' hs'' β
  have hG : ScaleFunctionsProperties := Fact.out
  have hJ : ScaledJetCalculus := Fact.out
  have hT : ScaledDerivBoundedCalculus := Fact.out
  have hL : ScaledJetPointwiseBound := Fact.out
  refine ⟨fun p hβ he => ⟨WeightedSectionBilinear.sectionBilinear hT hβ he, WeightedSectionBilinear.sectionBilinear_represents hT hβ he⟩, fun Q hQ hβ m j hm hj => ?_⟩
  obtain ⟨K, hK⟩ := hβ.scaledJetNormSq_le j
  have hK' : ∀ z ∈ originComplement, scaledJetNormSq j β z ≤ K * slowWeight z ^ (14 : ℝ) := fun z hz =>
    (hK z hz).trans_eq (by norm_num)
  have hK0 : 0 ≤ K := WeightedSectionBilinear.nonneg_of_scaledJetNormSq_le_mul_slowWeight hG hK'
  obtain ⟨C, hC0, hC⟩ := WeightedSectionBilinear.exists_inner_bilinear_le_high_left hJ hG hT hL hs hs' hs'' hm hj
  obtain ⟨C', hC0', hC'⟩ := WeightedSectionBilinear.exists_inner_bilinear_le_high_right hJ hG hT hL hs hs' hs'' hm hj
  exact ⟨WeightedSectionBilinear.isBoundedBilinear_of_inner_le s s' s'' Q m j j (C * K) (mul_nonneg hC0 hK0)
      (hC β K Q hβ.contDiffOn hK' hQ),
    WeightedSectionBilinear.isBoundedBilinear_of_inner_le s s' s'' Q j m j (C' * K) (mul_nonneg hC0' hK0)
      (hC' β K Q hβ.contDiffOn hK' hQ)⟩

instance instFactStandardBilinearEstimates
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] : Fact StandardScaleBilinearBounds := ⟨standardScaleBilinearBounds⟩

end MonopoleEquations
