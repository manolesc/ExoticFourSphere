import MonopoleEquations.BundlePairOrientation.ZeroOrderDeformation
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorRepresentation

theorem firstOrderOperator_neg_symbol {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W)
    (γ : Fin 4 → (W →L[ℝ] W')) (f : RealFourSpace → W) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ (fun i => -γ i) f x = -covariantFirstOrderOperator e Γ γ f x := by
  simp [covariantFirstOrderOperator, Finset.sum_neg_distrib]

theorem exists_codiffSelfDualOperator_formalAdjoint {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
    {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact HasAssociatedBundleCocycles] [Fact HasEquivariantBundleMaps] [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities] [Fact CodiffSelfDualIdentities]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (κ : TransitionCocycle 𝒜 W) (Γ : Fin 𝒜.numCharts → Connection W) (hκ : κ.IsOrthogonalCocycle) (hΓ : κ.IsMetricConnection M.frameGeometry Γ) :
    ∃ (T : (B.codiffSelfDualPair κ).sourceCocycle.smoothSections →ₗ[ℝ] (B.codiffSelfDualPair κ).targetCocycle.smoothSections) (Ts : (B.codiffSelfDualPair κ).targetCocycle.smoothSections →ₗ[ℝ] (B.codiffSelfDualPair κ).sourceCocycle.smoothSections),
      IsFirstOrderWithSymbol M.frameGeometry (B.codiffSelfDualPair κ).symbol T ∧ (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = codiffSelfDualOperator (M.frame a) (Γ a) (u.1 a) x) ∧
      (∀ v a, ∀ x ∈ 𝒜.chartTarget a, (Ts v).1 a x =
        -covariantFirstOrderOperator (M.frame a) ((Γ a).orthogonalSum ((Γ a).selfDualTensor (M.frame a))) (codiffSelfDualSymbolAdjoint W) (v.1 a) x) ∧
      ∀ u v, M.frameGeometry.integral (fun a x => ⟪(T u).1 a x, v.1 a x⟫) =
        M.frameGeometry.integral fun a x => ⟪u.1 a x, (Ts v).1 a x⟫ := by
  have hAtl := @Fact.out AtlasPropertiesHold _
  have hU : ∀ a, IsOpen (𝒜.chartTarget a) := (hAtl 𝒜).isOpen_chartTarget
  have hCoc := @Fact.out HasSmoothSectionCalculus _
  have hConn := @Fact.out HasMetricConnectionCalculus _
  have hcoc := @Fact.out HasAssociatedBundleCocycles _
  have hMH := @Fact.out HasEquivariantBundleMaps _
  have hDD := @Fact.out CodiffSelfDualIdentities _
  have hT : (κ.cotangentTensor M.frameGeometry).IsOrthogonalCocycle := (hCoc M.frameGeometry κ κ).cotangentTensor_isOrthogonalCocycle hκ
  have hSD : (B.selfDualCocycle κ).IsOrthogonalCocycle := (hcoc (B := B) κ hP).selfDualCocycle_isOrthogonalCocycle hκ
  have hκ' : (κ.orthogonalSum (B.selfDualCocycle κ)).IsOrthogonalCocycle := (hCoc M.frameGeometry κ (B.selfDualCocycle κ)).orthogonalSum_isOrthogonalCocycle hκ hSD
  have hom : (((κ.cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry)).IsConstantBundleMap (κ.orthogonalSum (B.selfDualCocycle κ)) (principalSymbol (codiffSelfDualSymbol W)) :=
    (hMH M κ hP hκ).codiffSelfDualSymbol_isConstantBundleMap
  let Γ' : Fin 𝒜.numCharts → Connection (OrthogonalSum W (SelfDualTensor W)) := fun a => (Γ a).orthogonalSum ((Γ a).selfDualTensor (M.frame a))
  let ΓT : Fin 𝒜.numCharts → Connection (CotangentTensor W) := fun a => (Γ a).cotangentTensor (M.frame a)
  have hC1 := (hConn M.frameGeometry).2.2 κ Γ (B.selfDualCocycle κ) (fun a => (Γ a).selfDualTensor (M.frame a)) hκ hΓ
  have hΓ' : (κ.orthogonalSum (B.selfDualCocycle κ)).IsMetricConnection M.frameGeometry Γ' := hC1.orthogonalSum_isMetricConnection ((hMH M κ hP hκ).selfDualTensor_isMetricConnection hΓ)
  have hΓT : (κ.cotangentTensor M.frameGeometry).IsMetricConnection M.frameGeometry ΓT := hC1.cotangentTensor_isMetricConnection
  have hC2 := (hConn M.frameGeometry).2.2 (κ.cotangentTensor M.frameGeometry) ΓT (κ.orthogonalSum (B.selfDualCocycle κ)) Γ' hT hΓT
  have hadj : ∀ i v w, ⟪codiffSelfDualSymbol W i v, w⟫ = ⟪v, codiffSelfDualSymbolAdjoint W i w⟫ :=
    (hDD.selfDual_hasParallelAnticommutingSymbol Frame.flat Set.univ (0 : Connection W)).inner_apply_eq_inner_adjoint
  have homs := hC2.hom_principalSymbol_adjoint hκ' hadj hom
  have hC3 := (hConn M.frameGeometry).2.2 (κ.orthogonalSum (B.selfDualCocycle κ)) Γ' (κ.cotangentTensor M.frameGeometry) ΓT hκ' hΓ'
  let BT : 𝒜.LocalFamily (CotangentTensor W →L[ℝ] OrthogonalSum W (SelfDualTensor W)) := fun a x =>
    symbolConnectionTerm ΓT (codiffSelfDualSymbol W) a x + (fun _ _ => (0 : CotangentTensor W →L[ℝ] OrthogonalSum W (SelfDualTensor W))) a x
  let Bs : 𝒜.LocalFamily (OrthogonalSum W (SelfDualTensor W) →L[ℝ] CotangentTensor W) := fun a x =>
    symbolConnectionTerm Γ' (fun i => -codiffSelfDualSymbolAdjoint W i) a x + (fun _ _ => (0 : OrthogonalSum W (SelfDualTensor W) →L[ℝ] CotangentTensor W)) a x
  have hBT : 𝒜.IsSmooth BT := fun a => (symbolConnectionTerm_isSmooth (fun a => (hΓT.isMetricOn a).contDiffOn) _ a).add contDiffOn_const
  have keyT : ∀ (u : 𝒜.LocalFamily (CotangentTensor W)) a, ∀ x ∈ 𝒜.chartTarget a,
      firstOrderExpr M.frameGeometry (codiffSelfDualSymbol W) BT u a x = codiffSelfDualOperator (M.frame a) (Γ a) (u a) x := by
    intro u a x hx
    rw [firstOrderExpr_symbolConnectionTerm_add hx]
    simp [codiffSelfDualOperator, ΓT]
    rfl
  have keyS : ∀ (v : 𝒜.LocalFamily (OrthogonalSum W (SelfDualTensor W))) a, ∀ x ∈ 𝒜.chartTarget a,
      firstOrderExpr M.frameGeometry (fun i => -codiffSelfDualSymbolAdjoint W i) Bs v a x =
        -covariantFirstOrderOperator (M.frame a) ((Γ a).orthogonalSum ((Γ a).selfDualTensor (M.frame a))) (codiffSelfDualSymbolAdjoint W) (v a) x := by
    intro v a x hx
    rw [firstOrderExpr_symbolConnectionTerm_add hx, firstOrderOperator_neg_symbol]
    simp [Γ']
    rfl
  have hmemT : ∀ u : (B.codiffSelfDualPair κ).sourceCocycle.smoothSections, firstOrderExpr M.frameGeometry (codiffSelfDualSymbol W) BT u.1 ∈ (B.codiffSelfDualPair κ).targetCocycle.smoothSections := by
    intro u
    refine cut_mem_smoothSections_of_eqOn M.frameGeometry (hCoc M.frameGeometry (κ.orthogonalSum (B.selfDualCocycle κ)) (κ.orthogonalSum (B.selfDualCocycle κ)))
      (hC2.isSmoothSection_firstOrderOperator hom u.2.1) ?_
    intro a x hx
    rw [← firstOrderExpr_of_mem hx]
    exact keyT u.1 a x hx
  have hmemS : ∀ v : (B.codiffSelfDualPair κ).targetCocycle.smoothSections, firstOrderExpr M.frameGeometry (fun i => -codiffSelfDualSymbolAdjoint W i) Bs v.1 ∈ (B.codiffSelfDualPair κ).sourceCocycle.smoothSections := by
    intro v
    refine cut_mem_smoothSections_of_eqOn M.frameGeometry (hCoc M.frameGeometry (κ.cotangentTensor M.frameGeometry) (κ.cotangentTensor M.frameGeometry))
      ((hCoc M.frameGeometry (κ.cotangentTensor M.frameGeometry) (κ.cotangentTensor M.frameGeometry)).isSmoothSection_neg (hC3.isSmoothSection_firstOrderOperator homs v.2.1)) ?_
    intro a x hx
    rw [← firstOrderExpr_of_mem hx]
    exact keyS v.1 a x hx
  refine ⟨firstOrderOperator M.frameGeometry (codiffSelfDualSymbol W) BT hU hmemT, firstOrderOperator M.frameGeometry (fun i => -codiffSelfDualSymbolAdjoint W i) Bs hU hmemS,
    firstOrderOperator_isFirstOrderWithSymbol M.frameGeometry (codiffSelfDualSymbol W) BT hU hmemT hBT, fun u a x hx => keyT u.1 a x hx,
    fun v a x hx => keyS v.1 a x hx, fun u v => ?_⟩
  have hMA := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  have hI := ((@Fact.out IntegrationByPartsIdentities _) M.frameGeometry (κ.cotangentTensor M.frameGeometry) ΓT hT hΓT).2.2 (κ.orthogonalSum (B.selfDualCocycle κ)) Γ' (codiffSelfDualSymbol W)
    (codiffSelfDualSymbolAdjoint W) hκ' hΓ' hom (fun a => hDD.selfDual_hasParallelAnticommutingSymbol (M.frame a) (𝒜.chartTarget a) (Γ a)) u.1 v.1 u.2.1 v.2.1
  have e1 : M.frameGeometry.integral (fun a x => ⟪(firstOrderOperator M.frameGeometry (codiffSelfDualSymbol W) BT hU hmemT u).1 a x, v.1 a x⟫) =
      M.frameGeometry.integral (fun a x => ⟪covariantFirstOrderOperator (M.frameGeometry.frame a) (ΓT a) (codiffSelfDualSymbol W) (u.1 a) x, v.1 a x⟫) :=
    hMA.integral_congr fun a x hx => by
      simp only [firstOrderOperator_apply_coe]
      rw [keyT u.1 a x hx]
      rfl
  have e2 : M.frameGeometry.integral (fun a x => ⟪u.1 a x, (firstOrderOperator M.frameGeometry (fun i => -codiffSelfDualSymbolAdjoint W i) Bs hU hmemS v).1 a x⟫) =
      M.frameGeometry.integral (fun a x => -1 * ⟪u.1 a x, covariantFirstOrderOperator (M.frameGeometry.frame a) (Γ' a) (codiffSelfDualSymbolAdjoint W) (v.1 a) x⟫) :=
    hMA.integral_congr fun a x hx => by
      simp only [firstOrderOperator_apply_coe]
      rw [keyS v.1 a x hx, inner_neg_right]
      simp [Γ']
      rfl
  rw [e1, e2, hMA.integral_const_mul, hI]
  ring

end FirstOrderOperatorRepresentation
end MonopoleEquations
