import MonopoleEquations.BundlePairOrientation.AdjointSymbolSmoothness
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorConstruction

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜)
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem exists_op_and_adjoint_isAnticommutingSymbol [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact MetricConnectionsExist] (C : BundlePairWithSymbol 𝒜 W W')
    (hC : C.IsAnticommutingSymbol G) : (∃ P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections, IsFirstOrderWithSymbol G C.symbol P) ∧ C.adjoint.IsAnticommutingSymbol G := by
  obtain ⟨Γ, hΓ⟩ := (@Fact.out MetricConnectionsExist _) X 𝒜 G W C.sourceCocycle hC.isOrthogonalCocycle_source
  have hA := ((@Fact.out HasMetricConnectionCalculus _) G).2.2 C.sourceCocycle Γ C.targetCocycle (fun _ => 0) hC.isOrthogonalCocycle_source hΓ
  have hmem : ∀ u : C.sourceCocycle.smoothSections, firstOrderFamily G C.symbol (orderZeroPart Γ C.symbol) u.1 ∈ C.targetCocycle.smoothSections := fun u =>
    indicatorTarget_mem_smoothSections_of_eqOn G ((@Fact.out HasSmoothSectionCalculus _) G C.targetCocycle C.sourceCocycle) (hA.isSmoothSection_firstOrderOperator hC.isConstantBundleMap_principalSymbol u.2.1)
      (fun a x _ => (firstOrderOperator_eq_sum_directionalDeriv_add _ _ _ _ _).symm)
  refine ⟨⟨_, isFirstOrderWithSymbol_firstOrderOperator G C.symbol (orderZeroPart Γ C.symbol) isOpen_chartTarget hmem
    (isSmooth_orderZeroPart (fun a => (hΓ.isMetricOn a).contDiffOn) _)⟩, ?_⟩
  exact ⟨hC.isOrthogonalCocycle_target, hC.isOrthogonalCocycle_source, fun i v w => by
      show ⟪C.adjointSymbol i v, w⟫ = ⟪v, C.symbol i w⟫
      rw [real_inner_comm, ← hC.inner_symbol_eq_inner_adjointSymbol, real_inner_comm],
    hC.symbol_comp_adjointSymbol_add_swap, hC.adjointSymbol_comp_symbol_add_swap, hA.hom_principalSymbol_adjoint hC.isOrthogonalCocycle_target hC.inner_symbol_eq_inner_adjointSymbol hC.isConstantBundleMap_principalSymbol⟩

theorem exists_formalAdjoint_isFirstOrderWithSymbol [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact MetricConnectionsExist] [Fact ExtensionByZeroProperties]
    [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities] (C : BundlePairWithSymbol 𝒜 W W') (hC : C.IsAnticommutingSymbol G) (P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections)
    (hP : IsFirstOrderWithSymbol G C.symbol P) : ∃ Ps : C.targetCocycle.smoothSections →ₗ[ℝ] C.sourceCocycle.smoothSections, IsFirstOrderWithSymbol G C.adjointSymbol (-Ps) ∧
      ∀ u v, G.integral (fun a x => ⟪(P u).1 a x, v.1 a x⟫) =
        G.integral fun a x => ⟪u.1 a x, (Ps v).1 a x⟫ := by
  obtain ⟨B, hB, hrep⟩ := hP
  obtain ⟨Γ, hΓ⟩ := (@Fact.out MetricConnectionsExist _) X 𝒜 G W C.sourceCocycle hC.isOrthogonalCocycle_source
  have hA := ((@Fact.out HasMetricConnectionCalculus _) G).2.2 C.sourceCocycle Γ C.targetCocycle (fun _ => 0) hC.isOrthogonalCocycle_source hΓ
  have hCk := (@Fact.out HasSmoothSectionCalculus _) G C.sourceCocycle C.sourceCocycle
  have hT : (C.sourceCocycle.cotangentTensor G).IsOrthogonalCocycle := hCk.cotangentTensor_isOrthogonalCocycle hC.isOrthogonalCocycle_source
  have hCT := (@Fact.out HasSmoothSectionCalculus _) G (C.sourceCocycle.cotangentTensor G) (C.sourceCocycle.cotangentTensor G)
  have hM := (@Fact.out IntegralPropertiesHold _) G
  obtain ⟨L, hLdef⟩ : ∃ L, L = adjointRealCLM (principalSymbol C.symbol) := ⟨_, rfl⟩
  have hLv : ∀ v, L v = WithLp.toLp 2 (fun i => C.adjointSymbol i v) := by
    intro v; rw [hLdef, adjointRealCLM_apply]; exact adjoint_principalSymbol_apply hC.inner_symbol_eq_inner_adjointSymbol v
  have hLhom : C.targetCocycle.IsConstantBundleMap (C.sourceCocycle.cotangentTensor G) L := hLdef ▸ isConstantBundleMap_adjointRealCLM_principalSymbol G hC.isOrthogonalCocycle_source hC.isOrthogonalCocycle_target hC.isConstantBundleMap_principalSymbol
  obtain ⟨D, hDdef⟩ : ∃ D : 𝒜.LocalFamily (W →L[ℝ] W'), D = fun a x => B a x - orderZeroPart Γ C.symbol a x :=
    ⟨_, rfl⟩
  have hD : 𝒜.IsSmooth D := by
    rw [hDdef]; exact fun a => (hB a).sub (isSmooth_orderZeroPart (fun a => (hΓ.isMetricOn a).contDiffOn) C.symbol a)
  have hDc : ∀ a b, ∀ x ∈ 𝒜.overlap a b, D a x ∘L C.sourceCocycle a b x = C.targetCocycle a b x ∘L D b (𝒜.transition a b x) := by
    rw [hDdef]; exact sub_orderZeroPart_comp_cocycle_eq G hC.isOrthogonalCocycle_source hΓ hC.isConstantBundleMap_principalSymbol hrep
  have hadjD := isSmoothSection_adjointRealCLM_apply G hC.isOrthogonalCocycle_source hC.isOrthogonalCocycle_target hD hDc
  have hTsm : ∀ a, ContDiffOn ℝ ∞ (fun x => (Γ a).cotangentTensor (G.frame a) x) (𝒜.chartTarget a) :=
    fun a => (hA.cotangentTensor_isMetricConnection.isMetricOn a).contDiffOn
  obtain ⟨B'', hB''def⟩ : ∃ B'' : 𝒜.LocalFamily (W' →L[ℝ] W),
      B'' = fun a x => (∑ i, piLpProj W i ∘L ((Γ a).cotangentTensor (G.frame a) x i) ∘L L) - adjointRealCLM (D a x) := ⟨_, rfl⟩
  have hB'' : 𝒜.IsSmooth B'' := by
    rw [hB''def]
    exact fun a => (ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp
      ((contDiffOn_pi.mp (hTsm a) i).clm_comp contDiffOn_const)).sub
      ((adjointRealCLM : (W →L[ℝ] W') →L[ℝ] (W' →L[ℝ] W)).contDiff.comp_contDiffOn (hD a))
  have hw : ∀ v : C.targetCocycle.smoothSections, (C.sourceCocycle.cotangentTensor G).IsSmoothSection fun a y => L (v.1 a y) := fun v =>
    ((@Fact.out HasSmoothSectionCalculus _) G C.targetCocycle (C.sourceCocycle.cotangentTensor G)).isSmoothSection_map hLhom v.2.1
  have hval : ∀ (v : C.targetCocycle.smoothSections) a, ∀ x ∈ 𝒜.chartTarget a,
      ∑ i, C.adjointSymbol i ((G.frame a).directionalDeriv i (v.1 a) x) + B'' a x (v.1 a x) =
        divergence (G.frame a) (Γ a) (fun y => L (v.1 a y)) x - adjointRealCLM (D a x) (v.1 a x) := by
    intro v a x hx
    rw [divergence_comp_eq_sum_directionalDeriv_add (G.frame a) (Γ a) L hLv (differentiableAt_of_contDiffOn_of_isOpen (isOpen_chartTarget a) (v.2.1.1 a) hx), hB''def]
    simp only [ContinuousLinearMap.sub_apply]
    abel
  have hmem : ∀ v : C.targetCocycle.smoothSections, firstOrderFamily G C.adjointSymbol B'' v.1 ∈ C.sourceCocycle.smoothSections := fun v =>
    indicatorTarget_mem_smoothSections_of_eqOn G hCk (hCk.isSmoothSection_sub (hA.isSmoothSection_divergence (hw v)) (hadjD v)) (hval v)
  refine ⟨-firstOrderOperator G C.adjointSymbol B'' isOpen_chartTarget hmem, by rw [neg_neg]; exact isFirstOrderWithSymbol_firstOrderOperator G _ _ _ hmem hB'',
    fun u v => ?_⟩
  have hibp : G.integral (fun a x => ⟪covariantDeriv (G.frame a) (Γ a) (u.1 a) x, L (v.1 a x)⟫) =
      -G.integral (fun a x => ⟪u.1 a x, divergence (G.frame a) (Γ a) (fun y => L (v.1 a y)) x⟫) :=
    ((@Fact.out IntegrationByPartsIdentities _) G C.sourceCocycle Γ hC.isOrthogonalCocycle_source hΓ).1 _ _ u.2.1 (hw v)
  have f1 := (hCT.isSmooth_inner hT (hA.isSmoothSection_covariantDeriv u.2.1) (hw v)).1
  have f2 := (hCk.isSmooth_inner hC.isOrthogonalCocycle_source u.2.1 (hadjD v)).1
  have fg := (hCk.isSmooth_inner hC.isOrthogonalCocycle_source u.2.1 (hA.isSmoothSection_divergence (hw v))).1
  have e1 : G.integral (fun a x => ⟪(P u).1 a x, v.1 a x⟫) =
      G.integral (fun a x => ⟪covariantDeriv (G.frame a) (Γ a) (u.1 a) x, L (v.1 a x)⟫ +
        ⟪u.1 a x, adjointRealCLM (D a x) (v.1 a x)⟫) := by
    apply hM.integral_congr
    intro a x hx
    have h1 : ⟪covariantDeriv (G.frame a) (Γ a) (u.1 a) x, L (v.1 a x)⟫ =
        ⟪covariantFirstOrderOperator (G.frame a) (Γ a) C.symbol (u.1 a) x, v.1 a x⟫ := by
      rw [hLdef, adjointRealCLM_apply, ContinuousLinearMap.adjoint_inner_right, firstOrderOperator_eq_principalSymbol_covariantDeriv]
    have h2 : ⟪u.1 a x, adjointRealCLM (D a x) (v.1 a x)⟫ = ⟪D a x (u.1 a x), v.1 a x⟫ := by
      rw [adjointRealCLM_apply, ContinuousLinearMap.adjoint_inner_right]
    show ⟪(P u).1 a x, v.1 a x⟫ = ⟪covariantDeriv (G.frame a) (Γ a) (u.1 a) x, L (v.1 a x)⟫ +
        ⟪u.1 a x, adjointRealCLM (D a x) (v.1 a x)⟫
    rw [h1, h2, ← inner_add_left, firstOrderOperator_eq_sum_directionalDeriv_add, hrep u a x hx, hDdef]
    congr 1
    simp only [ContinuousLinearMap.sub_apply, orderZeroPart]
    abel
  have e2 : G.integral (fun a x => ⟪u.1 a x, ((-firstOrderOperator G C.adjointSymbol B'' isOpen_chartTarget hmem) v).1 a x⟫) =
      G.integral (fun a x => ⟪u.1 a x, adjointRealCLM (D a x) (v.1 a x)⟫ -
        ⟪u.1 a x, divergence (G.frame a) (Γ a) (fun y => L (v.1 a y)) x⟫) := by
    apply hM.integral_congr
    intro a x hx
    show ⟪u.1 a x, -firstOrderFamily G C.adjointSymbol B'' v.1 a x⟫ = _
    rw [firstOrderFamily_of_mem hx, hval v a x hx, inner_neg_right, inner_sub_right]
    ring
  rw [e1, e2, hM.integral_add f1 f2, hM.integral_sub f2 fg, hibp]
  ring
end

end FirstOrderOperatorConstruction

theorem operatorsWithSymbolExist_of_facts [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact MetricConnectionsExist] [Fact ExtensionByZeroProperties]
    [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities] : OperatorsWithSymbolExist := by
  intro X _ _ _ _ _ _ _ 𝒜 G W _ _ _ W' _ _ _ C hC
  exact ⟨(FirstOrderOperatorConstruction.exists_op_and_adjoint_isAnticommutingSymbol G C hC).1, (FirstOrderOperatorConstruction.exists_op_and_adjoint_isAnticommutingSymbol G C hC).2,
    fun P hP => FirstOrderOperatorConstruction.exists_formalAdjoint_isFirstOrderWithSymbol G C hC P hP⟩

instance instFactOperatorsWithSymbolExist
    [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact MetricConnectionsExist] [Fact ExtensionByZeroProperties]
    [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities] : Fact OperatorsWithSymbolExist := ⟨operatorsWithSymbolExist_of_facts⟩

end MonopoleEquations
