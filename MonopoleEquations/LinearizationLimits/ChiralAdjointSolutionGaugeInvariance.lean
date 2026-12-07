import MonopoleEquations.LinearizationLimits.SameSpinTransitionAdmissibility
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SameSpinTransitionNaturality
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem isSmoothConfigurationSection_ofSameSpinTransitions [Fact WordValuesNaturalUnderIsomorphism] [Fact HasSmoothOperations] (hP : P.IsQuaternionicUnitary) {B₁ B₂ : LiftedPrincipalBundle P 𝒜} (hs : HasSameSpinTransitions B₁ B₂)
    (M : CompatibleMetric B₁) {h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hi : IsBundleIsomorphism B₁ B₂ h) {c₁ c₂ : Configuration 𝒜 r s V}
    (hc : M.IsSmoothConfiguration c₁) (hΦ₂ : c₂.matterField ∈ B₂.positiveActionCocycle.smoothSections) (hA : 𝒜.EqOnTargets c₂.potential (M.applyGauge h c₁).potential) :
    (M.ofSameSpinTransitions hs).IsSmoothConfigurationSection c₂ := by
  have VN := (Fact.out (p := WordValuesNaturalUnderIsomorphism)) r s V X P 𝒜 B₁ M hP
  beta_reduce at VN
  have h1 := (VN B₂ hs h hi).1 c₁ hc
  exact ⟨⟨((Fact.out (p := HasSmoothOperations)) (M.ofSameSpinTransitions hs) (fun _ => 0) hP).isConnection_congr h1.isConnection hA, hΦ₂.1⟩, hΦ₂⟩

theorem gaugeTransform_mem_chiralAdjointSolutionSet [Fact WordValuesNaturalUnderIsomorphism] [Fact HasSmoothOperations] [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold]
    (hP : P.IsQuaternionicUnitary) {B₁ B₂ : LiftedPrincipalBundle P 𝒜} (hs : HasSameSpinTransitions B₁ B₂) (M : CompatibleMetric B₁) (p : ThickeningChoice 𝒜 r s V)
    (hp : p.IsAdmissible B₁) {h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hi : IsBundleIsomorphism B₁ B₂ h) {c₁ c₂ : Configuration 𝒜 r s V}
    (hc₁ : M.IsSmoothConfiguration c₁) (hΦ₁ : c₁.matterField ∈ B₁.positiveActionCocycle.smoothSections) (hΦ₂ : c₂.matterField ∈ B₂.positiveActionCocycle.smoothSections)
    (hA : 𝒜.EqOnTargets c₂.potential (M.applyGauge h c₁).potential) (hΦ : 𝒜.EqOnTargets c₂.matterField (M.applyGauge h c₁).matterField) :
    ∀ ξ ∈ p.chiralAdjointSolutionSet M c₁, (𝒜.indicatorTarget (ThickenedTargetSpace.gaugeTransform P h ξ).1, ξ.2) ∈ p.chiralAdjointSolutionSet (M.ofSameSpinTransitions hs) c₂ := by
  intro ξ hξ
  simp only [ThickeningChoice.chiralAdjointSolutionSet, Set.mem_ofPred_eq] at hξ ⊢
  have AA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have VN := (Fact.out (p := WordValuesNaturalUnderIsomorphism)) r s V X P 𝒜 B₁ M hP
  beta_reduce at VN
  obtain ⟨-, -, hw, hval⟩ := VN B₂ hs h hi
  have hc0₂ : (M.ofSameSpinTransitions hs).IsSmoothConfigurationSection c₂ := isSmoothConfigurationSection_ofSameSpinTransitions hP hs M hi hc₁ hΦ₂ hA
  have DG1 := (Fact.out (p := DeformationOperatorGlobalProperties)) r s V X P 𝒜 B₁ M hP
  have DG2 := (Fact.out (p := DeformationOperatorGlobalProperties)) r s V X P 𝒜 B₂ (M.ofSameSpinTransitions hs) hP
  beta_reduce at DG1 DG2
  have hsec : B₂.negativeActionCocycle.IsSmoothSection fun a x => P.groupAction (h a x) (ξ.1 a x) := by
    have hu : B₁.negativeFieldCocycle.IsSmoothSection fun a x => (orthogonalSumMk (ξ.1 a x) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : DeformationTargetFiber r s V) :=
      (DG1.2.2.2.2.2.1 _).2 ⟨hξ.1.1, ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry B₁.cotangentAdjointCocycle B₁.cotangentAdjointCocycle).isSmoothSection_zero⟩
    exact ((DG2.2.2.2.2.2.1 _).1 (hw _ hu)).1
  refine ⟨⟨((Fact.out (p := HasSmoothSectionCalculus)) (M.ofSameSpinTransitions hs).frameGeometry B₂.negativeActionCocycle B₂.negativeActionCocycle).isSmoothSection_indicatorTarget hsec,
    fun a x hx => by simp [FiniteAtlas.indicatorTarget, hx]⟩, fun a x hx => ?_⟩
  have hU : IsOpen (𝒜.chartTarget a) := AA.isOpen_chartTarget a
  have he : (M.frame a).IsSmoothOn (𝒜.chartTarget a) := M.frame_isSmoothOn a
  have hAs : ContDiffOn ℝ ∞ (c₁.potential a) (𝒜.chartTarget a) := hc₁.isConnection.smooth a
  have hξs : ContDiffOn ℝ ∞ (ξ.1 a) (𝒜.chartTarget a) := hξ.1.1.1 a
  have hdξ : DifferentiableAt ℝ (ξ.1 a) x :=
    (hξs.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have L1 : P.chiralOperatorAdjoint ((M.ofSameSpinTransitions hs).frame a) (c₂.potential a) ((𝒜.indicatorTarget (ThickenedTargetSpace.gaugeTransform P h ξ).1) a) x =
      P.chiralOperatorAdjoint (M.frame a) (gaugeTransform (M.frame a) (h a) (c₁.potential a)) (fun y => P.groupAction (h a y) (ξ.1 a y)) x := by
    apply chiralOperatorAdjoint_congr (M.frame a) (hA a hx)
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [FiniteAtlas.indicatorTarget, ThickenedTargetSpace.gaugeTransform, Set.indicator_of_mem hy]
  have L2 : P.chiralOperatorAdjoint (M.frame a) (gaugeTransform (M.frame a) (h a) (c₁.potential a)) (fun y => P.groupAction (h a y) (ξ.1 a y)) x =
      P.groupAction (h a x) (P.chiralOperatorAdjoint (M.frame a) (c₁.potential a) (ξ.1 a) x) := by
    have D := (Fact.out (p := DeformationOperatorLocalCalculus)) r s V P (fun _ => 0) hP
    beta_reduce at D
    have cov := (D.2.2.2.2.2.2.2.2 (M.frame a) (𝒜.chartTarget a) (c₁.potential a) (h a) he hAs (hi.1 a) x hx).2
      (fun y => orthogonalSumMk (ξ.1 a y) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s))) (differentiableAt_pair_zero hdξ)
    exact congrArg (fun w : DeformationDomainFiber r s V => w.fst) cov
  have R : (p.wordCombination (M.ofSameSpinTransitions hs) c₂ ξ.2.1 a x).fst = P.groupAction (h a x) ((p.wordCombination M c₁ ξ.2.1 a x).fst) := by
    have hv : ∀ i, (M.ofSameSpinTransitions hs).wordValue p.shift c₂ (p.word i) a x = P.positiveGaugeAction (h a x) (M.wordValue p.shift c₁ (p.word i) a x) :=
      fun i => hval p.shift c₁ c₂ hp.1 ⟨hc₁, hΦ₁⟩ hc0₂ hA hΦ (p.word i) (hp.2.1 i) a hx
    simp only [ThickeningChoice.wordCombination, hv, fst_eq_orthogonalSumFst, map_sum, map_smul, orthogonalSumFst_deformationDomainAction]
  rw [L1, L2, hξ.2 a x hx, R]

theorem stabilizedSection_mem_chiralAdjointSolutionSet [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜}
    {p : ThickeningChoice 𝒜 r s V} (M : ℝ → CompatibleMetric B) (τ : ℝ → GaugeFactor r s → ℝ) (η : ℝ → 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))
    (z : StabilizedConfiguration 𝒜 r s V p.numWords) (hz : z.IsSolution M τ η) : z.stabilizedSection M ∈ p.chiralAdjointSolutionSet (M z.time) z.configuration := by
  have AA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have MA := (Fact.out (p := HasSmoothOperations)) (M z.time) (fun _ => 0) hP
  have hD : B.negativeActionCocycle.IsSmoothSection fun a => P.chiralOperator ((M z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a) := MA.isSmoothSection_chiralOperator hz.isSmoothConfiguration.isConnection hz.isSmoothConfiguration.isSmoothSection
  simp only [ThickeningChoice.chiralAdjointSolutionSet, Set.mem_ofPred_eq, StabilizedConfiguration.stabilizedSection]
  refine ⟨⟨((Fact.out (p := HasSmoothSectionCalculus)) (M z.time).frameGeometry B.negativeActionCocycle B.negativeActionCocycle).isSmoothSection_indicatorTarget hD, fun a x hx => by
    simp [FiniteAtlas.indicatorTarget, hx]⟩, fun a x hx => ?_⟩
  rw [← hz.chiralOperatorAdjoint_chiralOperator_eq a x hx]
  apply chiralOperatorAdjoint_congr _ rfl
  filter_upwards [(AA.isOpen_chartTarget a).mem_nhds hx] with y hy
  simp [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hy]

end SameSpinTransitionNaturality
end MonopoleEquations
