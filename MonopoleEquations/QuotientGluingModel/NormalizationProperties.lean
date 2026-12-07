import MonopoleEquations.QuotientGluingModel.FromNormalizedFoldingLarge
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient Filter
noncomputable section

namespace MonopoleEquations.FaceFoldingNormalization
open MonopoleEquations.BubbleGluing

theorem fromNormalizedProperties_of_cutoffProfileProperties (g : GluingData) (hP : g.CutoffProfileProperties) : g.FromNormalizedProperties := by
  have hb : ∀ D, BijOn (g.fromNormalized D) {p : ComplexTwoSpace | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1}
      {p : ComplexTwoSpace | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} := fun D => by
    rw [fromNormalized_eq]; exact bijOn_mk_of_isSmoothWithInversePair (isSmoothWithInversePair_face g hP D)
  refine ⟨hb, ?_, ?_, ?_, fun p _ => fromNormalized_horizontalGluingMap g p, fun p _ h2 _ => fromNormalized_verticalGluingMap g p h2,
    fun p _ _ _ => ⟨fromNormalized_verticalFoldingMap g .verticalDeck (Or.inl rfl) p, fromNormalized_verticalFoldingMap g .verticalInv (Or.inr rfl) p⟩,
    fun p h1 hw => fromNormalized_horizontalNegFoldingMap_of_large g hP p h1 hw, fun p h => fromNormalized_horizontalNeg_of_near_one g hP p h, fun p h => fromNormalized_horizontalDeck_of_near_one g hP p h⟩
  · intro D p _ h1 h2
    rw [fromNormalized_eq]; exact isSmoothLocalDiffeomorphAt_mk (isSmoothWithInversePair_face g hP D) p ⟨h1, h2⟩
  · intro D p hp
    have := (coord_ne_zero_one_of_mem_tubeDomain g D _ hp.2.2).1
    rw [fromNormalized_apply] at this
    exact left_ne_zero_of_mul this
  · intro D p hp
    obtain ⟨p', hp', he⟩ := (hb D).surjOn (coord_ne_zero_one_of_mem_tubeDomain g D p hp)
    exact ⟨p', ⟨hp'.2.1, hp'.2.2, by rw [he]; exact hp⟩, he⟩

end MonopoleEquations.FaceFoldingNormalization

namespace MonopoleEquations.BubbleGluing

theorem normalizationPropertiesHold_of_parameterBoundsHold [Fact ParameterBoundsHold] : NormalizationPropertiesHold := fun g hg =>
  MonopoleEquations.FaceFoldingNormalization.fromNormalizedProperties_of_cutoffProfileProperties g ((Fact.out : ParameterBoundsHold) g hg)

instance instFactNormalizationPropertiesHold [Fact ParameterBoundsHold] : Fact NormalizationPropertiesHold := ⟨normalizationPropertiesHold_of_parameterBoundsHold⟩

end MonopoleEquations.BubbleGluing
