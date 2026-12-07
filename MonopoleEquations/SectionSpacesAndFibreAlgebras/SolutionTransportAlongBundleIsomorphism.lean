import MonopoleEquations.SectionSpacesAndFibreAlgebras.BundleIsomorphismGroupAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace BundleIsomorphismNaturality
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem gaugeTransform_mem_smoothSections [Fact WordValuesNaturalUnderIsomorphism] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (B₁ B₂ : B.EquivalentOffFinite)
    (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (H : IsBundleIsomorphism B₁.1 B₂.1 h) (t : ℝ) (c₁ : Configuration 𝒜 r s V)
    (hc₁ : (B₁.metric 𝒟.metric t).IsSmoothConfiguration c₁) (hcut₁ : c₁.matterField ∈ B₁.1.positiveActionCocycle.smoothSections) :
    ((B₁.metric 𝒟.metric t).applyGauge h c₁).matterField ∈ B₂.1.positiveActionCocycle.smoothSections := by
  have hsib : HasSameSpinTransitions B₁.1 B₂.1 := hasSameSpinTransitions_of_common_left B₁.2.1 B₂.2.1
  have hVN : WordValuesNaturalUnderIsomorphism := Fact.out
  have hs : B₂.1.positiveActionCocycle.IsSmoothSection ((B₁.metric 𝒟.metric t).applyGauge h c₁).matterField :=
    ((hVN r s V X P 𝒜 B₁.1 (B₁.metric 𝒟.metric t) hP B₂.1 hsib h H).1 c₁ hc₁).isSmoothSection
  refine ⟨hs, fun a x hx => ?_⟩
  show P.groupAction (h a x) (c₁.matterField a x) = 0
  rw [hcut₁.2 a x hx, map_zero]

theorem isSolution_of_isBundleIsomorphism [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact DeformationOperatorLocalCalculus] [Fact WordValuesNaturalUnderIsomorphism] [Fact SourcesAreSmoothSections] [Fact HasSmoothOperations]
    (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (hp : p.IsAdmissible B) (hxo : p.extension.IsAdmissible P)
    (B₁ B₂ : B.EquivalentOffFinite) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (H : IsBundleIsomorphism B₁.1 B₂.1 h) (t : ℝ) (c₁ c₂ : Configuration 𝒜 r s V)
    (γ γF : StandardInnerSpace p.numWords) (hs : (⟨t, c₁, γ, γF⟩ : StabilizedConfiguration 𝒜 r s V p.numWords).IsSolution (B₁.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation)
    (hA : 𝒜.EqOnTargets c₂.potential ((B₁.metric 𝒟.metric t).applyGauge h c₁).potential)
    (hΦ : 𝒜.EqOnTargets c₂.matterField ((B₁.metric 𝒟.metric t).applyGauge h c₁).matterField) (hcut : c₂.matterField ∈ B₂.1.positiveActionCocycle.smoothSections) :
    (⟨t, c₂, γ, γF⟩ : StabilizedConfiguration 𝒜 r s V p.numWords).IsSolution (B₂.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation ∧
      (⟨t, c₂, γ, γF⟩ : StabilizedConfiguration 𝒜 r s V p.numWords).normSq (B₂.metric 𝒟.metric) =
        (⟨t, c₁, γ, γF⟩ : StabilizedConfiguration 𝒜 r s V p.numWords).normSq (B₁.metric 𝒟.metric) ∧
      p.extension.blockSqNorms (B₂.metric 𝒟.metric t) c₂ = p.extension.blockSqNorms (B₁.metric 𝒟.metric t) c₁ ∧
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c₂.matterField a x‖ = ‖c₁.matterField a x‖ ∧
        ‖selfDualFieldStrength ((𝒟.metric t).frame a) (c₂.potential a) x‖ = ‖selfDualFieldStrength ((𝒟.metric t).frame a) (c₁.potential a) x‖) ∧
      𝒜.EqOnTargets (StabilizedConfiguration.stabilizedSection (⟨t, c₂, γ, γF⟩ : StabilizedConfiguration 𝒜 r s V p.numWords) (B₂.metric 𝒟.metric)).1
        (ThickenedTargetSpace.gaugeTransform P h (StabilizedConfiguration.stabilizedSection (⟨t, c₁, γ, γF⟩ : StabilizedConfiguration 𝒜 r s V p.numWords) (B₁.metric 𝒟.metric))).1 ∧
      ∀ b ε, MemThickenedRegion 𝒟 p b ε B₁ (⟨t, c₁, γ, γF⟩ : StabilizedConfiguration 𝒜 r s V p.numWords) →
        MemThickenedRegion 𝒟 p b ε B₂ (⟨t, c₂, γ, γF⟩ : StabilizedConfiguration 𝒜 r s V p.numWords) := by
  have hsib : HasSameSpinTransitions B₁.1 B₂.1 := hasSameSpinTransitions_of_common_left B₁.2.1 B₂.2.1
  have hVN : WordValuesNaturalUnderIsomorphism := Fact.out
  have hMA := @Fact.out HasSmoothOperations _
  have hOS : SourcesAreSmoothSections := Fact.out
  have hN := hVN r s V X P 𝒜 B₁.1 (B₁.metric 𝒟.metric t) hP B₂.1 hsib h H
  have hcfgN := hN.1
  have hvalN := hN.2.2.2
  have hc₁ : (B₁.metric 𝒟.metric t).IsSmoothConfiguration c₁ := hs.isSmoothConfiguration
  have hcut₁ : c₁.matterField ∈ B₁.1.positiveActionCocycle.smoothSections := hs.matterField_mem_smoothSections
  have hcg := hcfgN c₁ hc₁
  have hops := hMA (B₂.metric 𝒟.metric t) (𝒟.coupling t) hP
  have hc₂ : (B₂.metric 𝒟.metric t).IsSmoothConfiguration c₂ := ⟨hops.isConnection_congr hcg.isConnection hA, hcut.1⟩
  have hu : ∀ a, IsSmoothUnitaryOn (h a) (𝒜.chartTarget a) := H.1
  have he : ∀ a, ((𝒟.metric t).frame a).IsSmoothOn (𝒜.chartTarget a) := fun a => (𝒟.metric t).frame_isSmoothOn a
  have hA₁ : ∀ a, ContDiffOn ℝ ∞ (c₁.potential a) (𝒜.chartTarget a) := fun a => hc₁.isConnection.smooth a
  have hΦ₁ : ∀ a, ContDiffOn ℝ ∞ (c₁.matterField a) (𝒜.chartTarget a) := fun a => hc₁.isSmoothSection.1 a
  have hDΦ₁ : ∀ a, ContDiffOn ℝ ∞ (P.chiralOperator ((𝒟.metric t).frame a) (c₁.potential a) (c₁.matterField a)) (𝒜.chartTarget a) := fun a =>
    ((hMA (B₁.metric 𝒟.metric t) (𝒟.coupling t) hP).isSmoothSection_chiralOperator hc₁.isConnection hc₁.isSmoothSection).1 a
  have hAA : ∀ a, ∀ x ∈ 𝒜.chartTarget a, c₂.potential a x = gaugeTransform ((𝒟.metric t).frame a) (h a) (c₁.potential a) x :=
    fun a x hx => hA a hx
  have hΦΦ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, c₂.matterField a x = P.groupAction (h a x) (c₁.matterField a x) := fun a x hx => hΦ a hx
  have hF := fun a => selfDualFieldStrength_of_gaugeTransform (he a) (hu a) (hA₁ a) (hAA a)
  have hD := fun a => chiralOperator_of_gaugeTransform hP (he a) (hu a) (hA₁ a) (hΦ₁ a) (hDΦ₁ a) (hAA a) (hΦΦ a)
  have hge : (B₂.metric 𝒟.metric t).frame = (B₁.metric 𝒟.metric t).frame := rfl
  have hnrm : p.extension.blockSqNorms (B₂.metric 𝒟.metric t) c₂ = p.extension.blockSqNorms (B₁.metric 𝒟.metric t) c₁ :=
    blockSqNorms_congr_of_unitary hP hxo _ _ hge c₁ c₂ h (fun a => (hu a).mem_unitary) hΦΦ
  have hok : ∀ i, (p.word i).IsAdmissible B₁.1 := fun i =>
    ((hOS r s V X P 𝒜 B (𝒟.metric t) hP).2.1 (p.word i) (hp.2.1 i)).1 B₁.1 B₁.2.1
  have hval : ∀ i, 𝒜.EqOnTargets ((B₂.metric 𝒟.metric t).wordValue p.shift c₂ (p.word i))
      fun a x => P.positiveGaugeAction (h a x) ((B₁.metric 𝒟.metric t).wordValue p.shift c₁ (p.word i) a x) := fun i =>
    hvalN p.shift c₁ c₂ hp.1 ⟨hc₁, hcut₁⟩ ⟨hc₂, hcut⟩ hA hΦ (p.word i) (hok i)
  have hU : ∀ (γ' : StandardInnerSpace p.numWords) a, ∀ x ∈ 𝒜.chartTarget a,
      p.wordCombination (B₂.metric 𝒟.metric t) c₂ γ' a x = P.positiveGaugeAction (h a x) (p.wordCombination (B₁.metric 𝒟.metric t) c₁ γ' a x) := by
    intro γ' a x hx; unfold ThickeningChoice.wordCombination; rw [positiveGaugeAction_sum hP]
    exact Finset.sum_congr rfl fun i _ => by rw [hval i a hx]
  have hsol : (⟨t, c₂, γ, γF⟩ : StabilizedConfiguration 𝒜 r s V p.numWords).IsSolution (B₂.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation := by
    refine ⟨hc₂, hcut, fun a x hx => ?_, fun a x hx => ?_, fun j => ?_⟩
    · have e1 : selfDualFieldStrength ((𝒟.metric t).frame a) (c₁.potential a) x - P.scaledMomentMap (𝒟.coupling t)
          (p.extension.weightOperator (p.extension.blockSqNorms (B₁.metric 𝒟.metric t) c₁) (c₁.matterField a x)) (c₁.matterField a x) =
          𝒟.perturbation t a x + (p.wordCombination (B₁.metric 𝒟.metric t) c₁ γF a x).snd.snd := hs.curvature_eq a x hx
      show selfDualFieldStrength ((𝒟.metric t).frame a) (c₂.potential a) x - P.scaledMomentMap (𝒟.coupling t)
          (p.extension.weightOperator (p.extension.blockSqNorms (B₂.metric 𝒟.metric t) c₂) (c₂.matterField a x)) (c₂.matterField a x) =
          𝒟.perturbation t a x + (p.wordCombination (B₂.metric 𝒟.metric t) c₂ γF a x).snd.snd
      rw [hnrm, hΦΦ a x hx, weightOperator_groupAction hxo, momentMap_groupAction hP ((hu a).mem_unitary x hx), (hF a x hx).1, ← map_sub, e1,
        hU γF a x hx, map_add, 𝒟.adjointAction_perturbation_eq t a x _ ((hu a).mem_unitary x hx)]
      rfl
    · have e2 : P.chiralOperatorAdjoint ((𝒟.metric t).frame a) (c₁.potential a) (P.chiralOperator ((𝒟.metric t).frame a) (c₁.potential a) (c₁.matterField a)) x =
          (p.wordCombination (B₁.metric 𝒟.metric t) c₁ γ a x).fst := hs.chiralOperatorAdjoint_chiralOperator_eq a x hx
      show P.chiralOperatorAdjoint ((𝒟.metric t).frame a) (c₂.potential a) (P.chiralOperator ((𝒟.metric t).frame a) (c₂.potential a) (c₂.matterField a)) x =
          (p.wordCombination (B₂.metric 𝒟.metric t) c₂ γ a x).fst
      rw [(hD a x hx).2, hU γ a x hx, e2]; rfl
    · show γF (p.constraintIndex j) = p.extension.constraint (p.extension.blockSqNorms (B₂.metric 𝒟.metric t) c₂) j
      rw [hnrm]; exact hs.curvatureParameter_eq_constraint j
  have hnsq : (⟨t, c₂, γ, γF⟩ : StabilizedConfiguration 𝒜 r s V p.numWords).normSq (B₂.metric 𝒟.metric) =
      (⟨t, c₁, γ, γF⟩ : StabilizedConfiguration 𝒜 r s V p.numWords).normSq (B₁.metric 𝒟.metric) := by
    show (B₂.metric 𝒟.metric t).frameGeometry.integral (fun a x =>
        ⟪𝒜.indicatorTarget (fun a => P.chiralOperator ((𝒟.metric t).frame a) (c₂.potential a) (c₂.matterField a)) a x,
          𝒜.indicatorTarget (fun a => P.chiralOperator ((𝒟.metric t).frame a) (c₂.potential a) (c₂.matterField a)) a x⟫) + ⟪γ, γ⟫ + ⟪γF, γF⟫ =
      (B₁.metric 𝒟.metric t).frameGeometry.integral (fun a x =>
        ⟪𝒜.indicatorTarget (fun a => P.chiralOperator ((𝒟.metric t).frame a) (c₁.potential a) (c₁.matterField a)) a x,
          𝒜.indicatorTarget (fun a => P.chiralOperator ((𝒟.metric t).frame a) (c₁.potential a) (c₁.matterField a)) a x⟫) + ⟪γ, γ⟫ + ⟪γF, γF⟫
    congr 2
    exact integral_congr_of_frame_eq hge fun a x hx => by
      simp only [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx]
      rw [(hD a x hx).1, inner_groupAction_of_mem_unitary hP ((hu a).mem_unitary x hx)]
  have hnorm : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c₂.matterField a x‖ = ‖c₁.matterField a x‖ ∧
      ‖selfDualFieldStrength ((𝒟.metric t).frame a) (c₂.potential a) x‖ = ‖selfDualFieldStrength ((𝒟.metric t).frame a) (c₁.potential a) x‖ :=
    fun a x hx => ⟨by rw [hΦΦ a x hx, norm_groupAction_of_mem_unitary hP ((hu a).mem_unitary x hx)], (hF a x hx).2.2⟩
  have hsec : 𝒜.EqOnTargets (StabilizedConfiguration.stabilizedSection (⟨t, c₂, γ, γF⟩ : StabilizedConfiguration 𝒜 r s V p.numWords) (B₂.metric 𝒟.metric)).1
      (ThickenedTargetSpace.gaugeTransform P h (StabilizedConfiguration.stabilizedSection (⟨t, c₁, γ, γF⟩ : StabilizedConfiguration 𝒜 r s V p.numWords) (B₁.metric 𝒟.metric))).1 := by
    intro a x hx
    show 𝒜.indicatorTarget (fun a => P.chiralOperator ((𝒟.metric t).frame a) (c₂.potential a) (c₂.matterField a)) a x =
      P.groupAction (h a x) (𝒜.indicatorTarget (fun a => P.chiralOperator ((𝒟.metric t).frame a) (c₁.potential a) (c₁.matterField a)) a x)
    simp only [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx]
    exact (hD a x hx).1
  have hlev : ∀ f, (B₂.metric 𝒟.metric t).topologicalCharge f c₂.potential = (B₁.metric 𝒟.metric t).topologicalCharge f c₁.potential := fun f => by
    show (B₂.metric 𝒟.metric t).frameGeometry.integral (fun a x => topologicalChargeDensity f (fieldStrength ((𝒟.metric t).frame a) (c₂.potential a) x)) / _ =
      (B₁.metric 𝒟.metric t).frameGeometry.integral (fun a x => topologicalChargeDensity f (fieldStrength ((𝒟.metric t).frame a) (c₁.potential a) x)) / _
    congr 1
    exact integral_congr_of_frame_eq hge fun a x hx => (hF a x hx).2.1 f
  refine ⟨hsol, hnsq, hnrm, hnorm, hsec, fun b ε R => ⟨hsol, fun a x hx => ?_, fun a x hx => ?_, ?_,
    fun f => ?_, ?_⟩⟩
  · show ‖c₂.matterField a x‖ < b + 1
    rw [(hnorm a x hx).1]; exact R.matterFieldNormLt a x hx
  · show ‖selfDualFieldStrength ((𝒟.metric t).frame a) (c₂.potential a) x‖ < b + 1
    rw [(hnorm a x hx).2]; exact R.norm_selfDualFieldStrength_lt a x hx
  · rw [hnsq]; exact R.normSq_lt
  · show (𝒟.metric t).topologicalCharge f (𝒟.referencePotential t) ≤ (B₂.metric 𝒟.metric t).topologicalCharge f c₂.potential
    rw [hlev]; exact R.levelGe f
  · show (t, p.extension.blockSqNorms (B₂.metric 𝒟.metric t) c₂) ∈ p.extension.domain
    rw [hnrm]; exact R.mem_domain

end BundleIsomorphismNaturality
end MonopoleEquations
