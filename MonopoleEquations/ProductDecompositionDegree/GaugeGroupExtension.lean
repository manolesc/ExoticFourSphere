import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeRestrictionLift

theorem exists_val_eq_map_of_range_eq_closure {H H' Γ Γ' A A' : Type} [TopologicalSpace H] [TopologicalSpace H']
    (ι : A → H) (ι' : A' → H') (G : Set A) (G' : Set A') (val : Γ → H) (val' : Γ' → H')
    (hr : range val = closure (ι '' G)) (hr' : range val' = closure (ι' '' G'))
    (f : H → H') (hf : Continuous f) (hG : ∀ w ∈ G, ∃ w' ∈ G', f (ι w) = ι' w') (g : Γ) :
    ∃ g', val' g' = f (val g) := by
  have hm : val g ∈ closure (ι '' G) := hr ▸ mem_range_self g
  have h1 : f (val g) ∈ closure (ι' '' G') := by
    refine closure_mono ?_ (image_closure_subset_closure_image hf (mem_image_of_mem f hm))
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨w', hw', he⟩ := hG w hw
    exact ⟨w', hw', he.symm⟩
  rw [← hr'] at h1
  exact h1

theorem apply_val_eq_of_eqOn_image {H Γ A Z : Type} [TopologicalSpace H] [TopologicalSpace Z] [T2Space Z]
    (ι : A → H) (G : Set A) (val : Γ → H) (hr : range val = closure (ι '' G))
    (φ ψ : H → Z) (hφ : Continuous φ) (hψ : Continuous ψ) (h : ∀ w ∈ G, φ (ι w) = ψ (ι w)) (γ : Γ) :
    φ (val γ) = ψ (val γ) := by
  have hm : val γ ∈ closure (ι '' G) := hr ▸ mem_range_self γ
  have hs : ι '' G ⊆ {x | φ x = ψ x} := by
    rintro _ ⟨w, hw, rfl⟩
    exact h w hw
  exact closure_minimal hs (isClosed_eq hφ hψ) hm

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {Q : QuaternionicRepresentation r s W} {σ : Fin s₁ → Fin s} {ι : V₁ →L[ℝ] V}
  {ρ : V →L[ℝ] V₁} {ι' : W →L[ℝ] V} {ρ' : V →L[ℝ] W} {b₀ : Fin s}
  {B : LiftedPrincipalBundle P 𝒜} {B₁ : LiftedPrincipalBundle P₁ 𝒜} {𝒟 : DeformationPath B} {𝒟₁ : DeformationPath B₁} {𝒮 : B.ScaledSystem} {𝒮₁ : B₁.ScaledSystem}

set_option maxHeartbeats 1600000 in
theorem exists_gauge_mem_restriction_eq [Fact PassiveBlockFibreAlgebra] [Fact SolutionsRestrictToSubrepresentation] [Fact BundlesRestrictAndExtend] (hpas : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀)
    (hres : IsRestriction σ B B₁) (M : CompatibleMetric B) (hg : 𝒟.IsGeometric 𝒮) (hg₁ : 𝒟₁.IsGeometric 𝒮₁)
    (pA : 𝒮.algebraScale.CompletedLevel (7 + 2) →L[ℝ] 𝒮₁.algebraScale.CompletedLevel (7 + 2))
    (hpA : ExtendsFibreMap 𝒮.algebraScale 𝒮₁.algebraScale (7 + 2) (7 + 2) (FibreAlgebra.restrict σ ι ρ) pA) :
    ∀ w ∈ 𝒮.gaugeGroup, ∃ w' ∈ 𝒮₁.gaugeGroup, pA (𝒮.algebraScale.toCompletedLevel (7 + 2) w) = 𝒮₁.algebraScale.toCompletedLevel (7 + 2) w' := by
  intro w hw
  have hRB := @Fact.out BundlesRestrictAndExtend _
  have hRS := @Fact.out SolutionsRestrictToSubrepresentation _
  have hPA := @Fact.out PassiveBlockFibreAlgebra _
  obtain ⟨g, hgg, hgw⟩ := (hg.mem_gaugeGroup_iff w).1 hw
  obtain ⟨M₁, hM₁⟩ := ((hRB (V' := V₁) (P' := P₁) (σ := σ) (ι := ι) (ρ := ρ) hpas.isQuaternionicUnitary.1 hpas.isQuaternionicUnitary.2.1 hpas.isSubrepresentation_base).2.2 B B₁ hres).1 M
  have hrs := hRS (V' := V₁) (P' := P₁) (σ := σ) (ι := ι) (ρ := ρ) hpas.isQuaternionicUnitary.1 hpas.isQuaternionicUnitary.2.1 hpas.isSubrepresentation_base M M₁ hres hM₁
  have hg1 : B₁.IsGaugeTransformation fun a x => GaugeAmbientAlgebra.restrict σ (g a x) := hrs.2.2.2.2.1 g hgg
  obtain ⟨v, hv, hpv⟩ := hpA w
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := hPA r s s₁ V V₁ W P P₁ σ ι ρ Q ι' ρ' b₀ hpas
  refine ⟨v, (hg₁.mem_gaugeGroup_iff v).2 ⟨_, hg1, fun a x hx => ?_⟩, hpv⟩
  refine (hv a hx).trans ?_
  show FibreAlgebra.restrict σ ι ρ (w.1 a x) = _
  rw [hgw a x hx]
  exact (h8 (g a x) (hgg.mem_unitary a x hx) 0).2.2

set_option maxHeartbeats 1600000 in
theorem exists_continuous_rightInverse_preserving_gauge [Fact PassiveBlockFibreAlgebra] [Fact SolutionsRestrictToSubrepresentation] [Fact BundlesRestrictAndExtend] [Fact CompletedSpaceExtensionExists] [Fact LocalOperatorsExist] [Fact BundleCocyclesOrthogonal]
    [Fact ContinuousExtensionProperties] (hpas : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀)
    (hres : IsRestriction σ B B₁) (M : CompatibleMetric B) (hg : 𝒟.IsGeometric 𝒮) (hg₁ : 𝒟₁.IsGeometric 𝒮₁)
    (pA : 𝒮.algebraScale.CompletedLevel (7 + 2) →L[ℝ] 𝒮₁.algebraScale.CompletedLevel (7 + 2))
    (hpA : ExtendsFibreMap 𝒮.algebraScale 𝒮₁.algebraScale (7 + 2) (7 + 2) (FibreAlgebra.restrict σ ι ρ) pA) :
    ∃ F : 𝒮₁.algebraScale.CompletedLevel (7 + 2) → 𝒮.algebraScale.CompletedLevel (7 + 2), Continuous F ∧ (∀ y, pA (F y) = y) ∧
      ∀ w ∈ 𝒮₁.gaugeGroup, ∃ w' ∈ 𝒮.gaugeGroup, F (𝒮₁.algebraScale.toCompletedLevel (7 + 2) w) = 𝒮.algebraScale.toCompletedLevel (7 + 2) w' := by
  have hRB := @Fact.out BundlesRestrictAndExtend _
  have hRS := @Fact.out SolutionsRestrictToSubrepresentation _
  have hPA := @Fact.out PassiveBlockFibreAlgebra _
  have hKV := @Fact.out BundleCocyclesOrthogonal _
  have hMk := @Fact.out LocalOperatorsExist _
  have hLE := @Fact.out CompletedSpaceExtensionExists _
  have hES := @Fact.out ContinuousExtensionProperties _
  have vA : B.fibreAlgebraCocycle.IsOrthogonalCocycle := (hKV X 𝒜 r s V P hpas.isQuaternionicUnitary.1 B).2.2.2.1
  have vA₁ : B₁.fibreAlgebraCocycle.IsOrthogonalCocycle := (hKV X 𝒜 r s₁ V₁ P₁ hpas.isQuaternionicUnitary.2.1 B₁).2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, L, w₀, hLres, htup, hB⟩ :=
    hPA r s s₁ V V₁ W P P₁ σ ι ρ Q ι' ρ' b₀ hpas
  obtain ⟨-, hHom, hw₀⟩ := hB X 𝒜 B B₁ hres
  obtain ⟨u₀, hu₀⟩ := (hMk X 𝒜 _ B.fibreAlgebraCocycle vA _ B.fibreAlgebraCocycle vA).2.1 (fun _ _ => w₀)
    ⟨fun _ => contDiffOn_const, fun a b x hx => (hw₀ a b x hx).symm⟩
  obtain ⟨T, hT⟩ := ((hLE X 𝒜 _ B₁.fibreAlgebraCocycle 𝒮₁.algebraScale vA₁ hg₁.algebraScale_isEquivalent).2 _ B.fibreAlgebraCocycle 𝒮.algebraScale vA hg.algebraScale_isEquivalent).1 L hHom
    (7 + 2) (7 + 2) le_rfl
  have hext : ∀ u v : B₁.fibreAlgebraCocycle.smoothSections, 𝒜.EqOnTargets u.1 v.1 → u = v := (hMk X 𝒜 _ B₁.fibreAlgebraCocycle vA₁ _ B₁.fibreAlgebraCocycle vA₁).1
  refine ⟨fun y => T y + 𝒮.algebraScale.toCompletedLevel (7 + 2) u₀, T.continuous.add continuous_const, ?_, ?_⟩
  · have hd : DenseRange (𝒮₁.algebraScale.toCompletedLevel (7 + 2)) := (hES _ 𝒮₁.algebraScale _ 𝒮₁.algebraScale (7 + 2) (7 + 2)).2.2.1
    have key : ∀ u : B₁.fibreAlgebraCocycle.smoothSections,
        pA (T (𝒮₁.algebraScale.toCompletedLevel (7 + 2) u) + 𝒮.algebraScale.toCompletedLevel (7 + 2) u₀) = 𝒮₁.algebraScale.toCompletedLevel (7 + 2) u := by
      intro u
      obtain ⟨v, hv, hTv⟩ := hT u
      obtain ⟨v', hv', hpv'⟩ := hpA (v + u₀)
      rw [hTv, ← map_add, hpv']
      congr 1
      refine hext _ _ fun a x hx => (hv' a hx).trans ?_
      show FibreAlgebra.restrict σ ι ρ (v.1 a x + u₀.1 a x) = u.1 a x
      rw [hv a hx, hu₀ a hx]
      exact hLres _
    have := hd.equalizer (pA.continuous.comp (T.continuous.add continuous_const)) continuous_id
      (funext fun u => key u)
    exact fun y => congrFun this y
  · intro w hw
    obtain ⟨g', hg', hgw⟩ := (hg₁.mem_gaugeGroup_iff w).1 hw
    obtain ⟨M₁, hM₁⟩ := ((hRB (V' := V₁) (P' := P₁) (σ := σ) (ι := ι) (ρ := ρ) hpas.isQuaternionicUnitary.1
      hpas.isQuaternionicUnitary.2.1 hpas.isSubrepresentation_base).2.2 B B₁ hres).1 M
    obtain ⟨g, hgg, hgr, hg1⟩ := (hRS (V' := V₁) (P' := P₁) (σ := σ) (ι := ι) (ρ := ρ) hpas.isQuaternionicUnitary.1
      hpas.isQuaternionicUnitary.2.1 hpas.isSubrepresentation_base M M₁ hres hM₁).2.2.2.2.2.1 g' hg'
    obtain ⟨v, hv, hTv⟩ := hT w
    refine ⟨v + u₀, (hg.mem_gaugeGroup_iff _).2 ⟨g, hgg, fun a x hx => ?_⟩, by
      show T _ + _ = _
      rw [hTv, map_add]⟩
    show v.1 a x + u₀.1 a x = P.gaugeToFibreAlgebra (g a x)
    rw [hv a hx, hu₀ a hx]
    show L (w.1 a x) + w₀ = _
    rw [hgw a x hx, ← hgr a x]
    exact htup _ (hgg.mem_unitary a x hx) (hg1 a x b₀ hpas.circleIndex_isCompl_range.1)

end GaugeRestrictionLift

set_option maxHeartbeats 1600000 in
theorem gaugeGroupExtension_holds [Fact PassiveBlockFibreAlgebra] [Fact SolutionsRestrictToSubrepresentation] [Fact BundlesRestrictAndExtend] [Fact CompletedSpaceExtensionExists] [Fact LocalOperatorsExist] [Fact BundleCocyclesOrthogonal]
    [Fact ContinuousExtensionProperties] : GaugeGroupSurjective := by
  intro X _ _ _ _ _ _ _ 𝒜 _ r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS Y hY
  have h1 := GaugeRestrictionLift.exists_gauge_mem_restriction_eq hS.isSplitWithCircleFactor hS.isRestriction_and_liftedTransition_eq.1 S.metric S.realization.isGeometric S.reducedRealization.isGeometric Y.algebraRestriction hY.algebraRestriction_extends
  obtain ⟨F, hF, hpF, hFG⟩ := GaugeRestrictionLift.exists_continuous_rightInverse_preserving_gauge hS.isSplitWithCircleFactor hS.isRestriction_and_liftedTransition_eq.1 S.metric S.realization.isGeometric S.reducedRealization.isGeometric Y.algebraRestriction hY.algebraRestriction_extends
  refine ⟨fun g => ?_, fun g₁ => ?_, ?_⟩
  · exact GaugeRestrictionLift.exists_val_eq_map_of_range_eq_closure _ _ _ _ _ _ S.realization.isLevelCompletion.range_eq_closure S.reducedRealization.isLevelCompletion.range_eq_closure Y.algebraRestriction Y.algebraRestriction.continuous h1 g
  · obtain ⟨g, hg⟩ := GaugeRestrictionLift.exists_val_eq_map_of_range_eq_closure _ _ _ _ _ _ S.reducedRealization.isLevelCompletion.range_eq_closure S.realization.isLevelCompletion.range_eq_closure F hF hFG g₁
    exact ⟨g, by rw [hg, hpF]⟩
  · intro Z _ _ φ ψ hφ hψ h γ
    refine GaugeRestrictionLift.apply_val_eq_of_eqOn_image _ _ _ S.realization.isLevelCompletion.range_eq_closure φ ψ hφ hψ (fun w hw => ?_) γ
    obtain ⟨g, hg, hgw⟩ := (S.realization.isGeometric.mem_gaugeGroup_iff w).1 hw
    have hm : S.algebraScale.toCompletedLevel (7 + 2) w ∈ range S.realization.groupToAlgebra :=
      S.realization.isLevelCompletion.range_eq_closure ▸ subset_closure (mem_image_of_mem _ hw)
    obtain ⟨γ', hγ'⟩ := hm
    have := h g w γ' hg hgw hγ'
    rwa [hγ'] at this

instance instFactGaugeGroupSurjective
    [Fact PassiveBlockFibreAlgebra] [Fact SolutionsRestrictToSubrepresentation] [Fact BundlesRestrictAndExtend] [Fact CompletedSpaceExtensionExists] [Fact LocalOperatorsExist] [Fact BundleCocyclesOrthogonal]
    [Fact ContinuousExtensionProperties] : Fact GaugeGroupSurjective := ⟨gaugeGroupExtension_holds⟩
end MonopoleEquations
