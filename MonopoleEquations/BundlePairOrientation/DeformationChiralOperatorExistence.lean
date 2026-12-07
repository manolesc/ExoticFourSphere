import MonopoleEquations.BundlePairOrientation.ZeroOrderDeformation
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorRepresentation

theorem exists_deformationOperator_isFirstOrderWithSymbol {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    (hP : P.IsQuaternionicUnitary) [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] [Fact DeformationExpansion]
    [Fact GaugeConnectionIdentities] (t : GaugeFactor r s → ℝ) (c : Configuration 𝒜 r s V) (hc : M.IsSmoothConfiguration c) :
    (∃ T : B.deformationPair.sourceCocycle.smoothSections →ₗ[ℝ] B.deformationPair.targetCocycle.smoothSections,
      ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = P.deformationOperator t (M.frame a) (c.potential a) (c.matterField a) (u.1 a) x) ∧
    ∀ T : B.deformationPair.sourceCocycle.smoothSections →ₗ[ℝ] B.deformationPair.targetCocycle.smoothSections,
      (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = P.deformationOperator t (M.frame a) (c.potential a) (c.matterField a) (u.1 a) x) →
      IsFirstOrderWithSymbol M.frameGeometry B.deformationPair.symbol T := by
  have hAtl := @Fact.out AtlasPropertiesHold _
  have hU : ∀ a, IsOpen (𝒜.chartTarget a) := (hAtl 𝒜).isOpen_chartTarget
  have hGC := @Fact.out GaugeConnectionIdentities _
  obtain ⟨-, -, hβ2, ⟨β1, h1, -⟩, -, ⟨β3, h3, -⟩⟩ := hGC.isParallelBilinear_maps (P := P) Frame.flat Set.univ 0 hP
  obtain ⟨β2, h2, -⟩ := hβ2 t
  have hMet : M.HasSmoothGaugeOperations t := (@Fact.out HasSmoothOperations _) M t hP
  have hCoc := @Fact.out HasSmoothSectionCalculus _
  have hConn := @Fact.out HasMetricConnectionCalculus _
  have hExp := @Fact.out DeformationExpansion _
  let Γc : Fin 𝒜.numCharts → Connection (OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) := fun a =>
    ((adjointConnection (c.potential a)).cotangentTensor (M.frame a)).orthogonalSum (P.positiveSpinorConnection (M.frame a) (c.potential a))
  have hcoc := @Fact.out HasAssociatedBundleCocycles _
  have hAdV : B.adjointCocycle.IsOrthogonalCocycle := (hcoc (B := B) B.adjointCocycle hP).adjointCocycle_isOrthogonalCocycle
  have hΓc : ∀ a, ContDiffOn ℝ ∞ (Γc a) (𝒜.chartTarget a) := by
    have hAd := hMet.adjointConnection_isMetricConnection hc.isConnection
    have h1 := (hConn M.frameGeometry).2.2 B.adjointCocycle (fun a => adjointConnection (c.potential a)) B.positiveActionCocycle
      (fun a => P.positiveSpinorConnection (M.frame a) (c.potential a)) hAdV hAd
    have h2 := (hConn M.frameGeometry).2.2 (B.adjointCocycle.cotangentTensor M.frameGeometry) (fun a => (adjointConnection (c.potential a)).cotangentTensor (M.frame a)) B.positiveActionCocycle
      (fun a => P.positiveSpinorConnection (M.frame a) (c.potential a)) ((hCoc M.frameGeometry B.adjointCocycle B.adjointCocycle).cotangentTensor_isOrthogonalCocycle hAdV) h1.cotangentTensor_isMetricConnection
    exact fun a => ((h2.orthogonalSum_isMetricConnection (hMet.positiveSpinorConnection_isMetricConnection hc.isConnection)).isMetricOn a).contDiffOn
  let Bc : 𝒜.LocalFamily (OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V →L[ℝ] OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V) :=
    fun a x => symbolConnectionTerm Γc B.deformationPair.symbol a x + zeroOrderDeformationCLM β1 β2 β3 (c.matterField a x)
  have hBc : 𝒜.IsSmooth Bc := fun a => (symbolConnectionTerm_isSmooth hΓc B.deformationPair.symbol a).add (contDiffOn_zeroOrderDeformationCLM (hc.isSmoothSection.1 a))
  have key : ∀ (u : B.deformationPair.sourceCocycle.smoothSections) a, ∀ x ∈ 𝒜.chartTarget a,
      firstOrderExpr M.frameGeometry B.deformationPair.symbol Bc u.1 a x = P.deformationOperator t (M.frame a) (c.potential a) (c.matterField a) (u.1 a) x := by
    intro u a x hx
    rw [firstOrderExpr_symbolConnectionTerm_add hx, hExp.deformationOperator_eq_firstOrderOperator_add t (differentiableAt_of_contDiffOn_of_isOpen (hU a) (u.2.1.1 a) hx), zeroOrderDeformationCLM_apply h1 h2 h3]
    rfl
  have hmem : ∀ u : B.deformationPair.sourceCocycle.smoothSections, firstOrderExpr M.frameGeometry B.deformationPair.symbol Bc u.1 ∈ B.deformationPair.targetCocycle.smoothSections := by
    intro u
    refine cut_mem_smoothSections_of_eqOn M.frameGeometry (hCoc M.frameGeometry B.deformationPair.targetCocycle B.deformationPair.targetCocycle) (hMet.isSmoothSection_deformationOperator hc u.2.1) ?_
    intro a x hx
    rw [← firstOrderExpr_of_mem hx]
    exact key u a x hx
  refine ⟨⟨firstOrderOperator M.frameGeometry B.deformationPair.symbol Bc hU hmem, fun u a x hx => key u a x hx⟩, fun T hT => ?_⟩
  exact ⟨Bc, hBc, fun u a x hx => by rw [hT u a x hx, ← key u a x hx, firstOrderExpr_of_mem hx]⟩

theorem exists_chiralOperator_isFirstOrderWithSymbol {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    (hP : P.IsQuaternionicUnitary) [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations] (A : Fin 𝒜.numCharts → GaugePotential r s) (hA : M.IsConnection A) :
    ∃ T : B.spinorPair.sourceCocycle.smoothSections →ₗ[ℝ] B.spinorPair.targetCocycle.smoothSections, IsFirstOrderWithSymbol M.frameGeometry B.spinorPair.symbol T ∧
      ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = P.chiralOperator (M.frame a) (A a) (u.1 a) x := by
  have hAtl := @Fact.out AtlasPropertiesHold _
  have hU : ∀ a, IsOpen (𝒜.chartTarget a) := (hAtl 𝒜).isOpen_chartTarget
  have hMet : M.HasSmoothGaugeOperations (fun _ => 0) := (@Fact.out HasSmoothOperations _) M _ hP
  let Γ : Fin 𝒜.numCharts → Connection V := fun a => P.positiveSpinorConnection (M.frame a) (A a)
  have hΓ : ∀ a, ContDiffOn ℝ ∞ (Γ a) (𝒜.chartTarget a) := fun a => ((hMet.positiveSpinorConnection_isMetricConnection hA).isMetricOn a).contDiffOn
  let Bd : 𝒜.LocalFamily (V →L[ℝ] V) := fun a x => symbolConnectionTerm Γ P.symbol a x + (fun _ _ => (0 : V →L[ℝ] V)) a x
  have hBd : 𝒜.IsSmooth Bd := fun a => (symbolConnectionTerm_isSmooth hΓ P.symbol a).add contDiffOn_const
  have key : ∀ (u : B.spinorPair.sourceCocycle.smoothSections) a, ∀ x ∈ 𝒜.chartTarget a,
      firstOrderExpr M.frameGeometry P.symbol Bd u.1 a x = P.chiralOperator (M.frame a) (A a) (u.1 a) x := by
    intro u a x hx
    rw [firstOrderExpr_symbolConnectionTerm_add hx]
    simp [QuaternionicRepresentation.chiralOperator, Γ]
    rfl
  have hmem : ∀ u : B.spinorPair.sourceCocycle.smoothSections, firstOrderExpr M.frameGeometry P.symbol Bd u.1 ∈ B.spinorPair.targetCocycle.smoothSections := by
    intro u
    refine cut_mem_smoothSections_of_eqOn M.frameGeometry ((@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.negativeActionCocycle B.negativeActionCocycle) (hMet.isSmoothSection_chiralOperator hA u.2.1) ?_
    intro a x hx
    rw [← firstOrderExpr_of_mem hx]
    exact key u a x hx
  exact ⟨firstOrderOperator M.frameGeometry P.symbol Bd hU hmem, firstOrderOperator_isFirstOrderWithSymbol M.frameGeometry P.symbol Bd hU hmem hBd,
    fun u a x hx => key u a x hx⟩

end FirstOrderOperatorRepresentation
end MonopoleEquations
