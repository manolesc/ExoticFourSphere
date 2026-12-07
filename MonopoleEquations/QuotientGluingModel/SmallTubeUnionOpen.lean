import MonopoleEquations.QuotientGluingModel.TubeCompactRegion

open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations.TubeCompactness

def smallTubeUnion (k : Parameters) (m : ℝ) : Set ComplexTwoSpace :=
  ⋃ D : TubeFace, tubeChart k D '' {p | p ∈ tubeDomain k D ∧ relativeNormalSize k D p < m}

lemma continuousOn_norm_fst_div_sqrt_interpolatedNorm {k : Parameters} (B : BasicCutoffProperties) (hc0 : 0 < k.cutoffRadius) (hc4 : k.cutoffRadius < 1 / 4) :
    ContinuousOn (fun p : ComplexTwoSpace => ‖p.1‖ / Real.sqrt (k.interpolatedNorm p.2)) (verticalTubeDomain k) := by
  refine continuous_fst.norm.continuousOn.div
    ((B.continuous_interpolatedNorm k hc0 hc4).comp continuous_snd).sqrt.continuousOn ?_
  intro p hp
  exact (Real.sqrt_pos.2 (B.interpolatedNorm_pos k p.2 hc0 hc4 hp.2.2.2)).ne'

lemma continuous_norm_fst_mul_max_one_norm_snd (k : Parameters) : Continuous (fun p : ComplexTwoSpace => ‖p.1‖ * max 1 ‖p.2‖) :=
  continuous_fst.norm.mul (continuous_const.max continuous_snd.norm)

lemma isOpen_smallTubeUnion {k : Parameters} {m : ℝ} (S : IsOrderFourSymmetry) (A : GenericLocusSymmetries) (B : BasicCutoffProperties) (hc0 : 0 < k.cutoffRadius)
    (hc4 : k.cutoffRadius < 1 / 4)
    (hTV : IsOpen (verticalTubeDomain k) ∧ MapsTo (verticalTubeChart k) (verticalTubeDomain k) genericLocus ∧
      InjOn (verticalTubeChart k) (verticalTubeDomain k) ∧ ∀ p ∈ verticalTubeDomain k, IsSmoothLocalDiffeomorphAt (verticalTubeChart k) p)
    (hTH : IsOpen (horizontalTubeDomain k) ∧ MapsTo (horizontalTubeChart k) (horizontalTubeDomain k) genericLocus ∧
      InjOn (horizontalTubeChart k) (horizontalTubeDomain k) ∧ ∀ p ∈ horizontalTubeDomain k, IsSmoothLocalDiffeomorphAt (horizontalTubeChart k) p) : IsOpen (smallTubeUnion k m) := by
  set UV : Set ComplexTwoSpace := {p | p ∈ verticalTubeDomain k ∧ ‖p.1‖ / Real.sqrt (k.interpolatedNorm p.2) < m} with hUV
  set UH : Set ComplexTwoSpace := {p | p ∈ horizontalTubeDomain k ∧ ‖p.1‖ * max 1 ‖p.2‖ < m} with hUH
  have oV : IsOpen UV := (continuousOn_norm_fst_div_sqrt_interpolatedNorm B hc0 hc4).isOpen_inter_preimage hTV.1 isOpen_Iio
  have oH : IsOpen UH := (continuous_norm_fst_mul_max_one_norm_snd k).continuousOn.isOpen_inter_preimage hTH.1 isOpen_Iio
  have iV : IsOpen (verticalTubeChart k '' UV) := isOpen_image_of_isSmoothLocalDiffeomorphAt oV fun p hp => hTV.2.2.2 p hp.1
  have iH : IsOpen (horizontalTubeChart k '' UH) := isOpen_image_of_isSmoothLocalDiffeomorphAt oH fun p hp => hTH.2.2.2 p hp.1
  have sV : verticalTubeChart k '' UV ⊆ genericLocus := by rintro _ ⟨p, hp, rfl⟩; exact hTV.2.1 hp.1
  have sH : horizontalTubeChart k '' UH ⊆ genericLocus := by rintro _ ⟨p, hp, rfl⟩; exact hTH.2.1 hp.1
  have dl : ∀ u ∈ genericLocus, IsSmoothLocalDiffeomorphAt deckInvolution u := fun u hu => (A.isSmoothLocalDiffeomorphAt u hu).1
  have dV := isOpen_image_of_subset_genericLocus iV sV dl
  have dH := isOpen_image_of_subset_genericLocus iH sH dl
  have dsV := image_subset_genericLocus sV A.mapsTo_genericLocus.1
  have dsH := image_subset_genericLocus sH A.mapsTo_genericLocus.1
  refine isOpen_iUnion fun D => ?_
  cases D
  · exact iV
  · show IsOpen ((deckInvolution ∘ verticalTubeChart k) '' UV); rw [image_comp]; exact dV
  · show IsOpen ((negInversionSymmetry ∘ deckInvolution ∘ verticalTubeChart k) '' UV); rw [image_comp, image_comp]
    exact isOpen_image_of_subset_genericLocus dV dsV S.isSmoothLocalDiffeomorphAt
  · show IsOpen ((negInversionSymmetry ∘ verticalTubeChart k) '' UV); rw [image_comp]; exact isOpen_image_of_subset_genericLocus iV sV S.isSmoothLocalDiffeomorphAt
  · exact iH
  · show IsOpen ((deckInvolution ∘ horizontalTubeChart k) '' UH); rw [image_comp]; exact dH
  · show IsOpen ((negInversionSymmetry ∘ deckInvolution ∘ horizontalTubeChart k) '' UH); rw [image_comp, image_comp]
    exact isOpen_image_of_subset_genericLocus dH dsH S.isSmoothLocalDiffeomorphAt
  · show IsOpen ((negInversionSymmetry ∘ horizontalTubeChart k) '' UH); rw [image_comp]; exact isOpen_image_of_subset_genericLocus iH sH S.isSmoothLocalDiffeomorphAt

end MonopoleEquations.TubeCompactness
