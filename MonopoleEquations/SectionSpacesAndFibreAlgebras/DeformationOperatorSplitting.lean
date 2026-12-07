import MonopoleEquations.SectionSpacesAndFibreAlgebras.FoldChartGluingSymbolAdjoint
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FoldChartGluingOrthogonalSum
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace FoldChartGluing

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

omit [MeasurableSpace X] [BorelSpace X] in
theorem deformationCocycle_isOrthogonalCocycle [Fact HasAssociatedBundleCocycles] [Fact HasSmoothSectionCalculus] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) :
    ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle).IsOrthogonalCocycle := by
  have A := Fact.out (p := HasAssociatedBundleCocycles) (B := B) B.adjointCocycle hP
  exact (Fact.out (p := HasSmoothSectionCalculus) M.frameGeometry _ _).orthogonalSum_isOrthogonalCocycle
    ((Fact.out (p := HasSmoothSectionCalculus) M.frameGeometry _ _).orthogonalSum_isOrthogonalCocycle A.adjointCocycle_isOrthogonalCocycle (A.selfDualCocycle_isOrthogonalCocycle A.adjointCocycle_isOrthogonalCocycle)) A.negativeActionCocycle_isOrthogonalCocycle

theorem exists_deformationOperator_and_adjoint [Fact LocalOperatorsExist] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegrationByPartsIdentities] [Fact IntegralPropertiesHold] [Fact HasAssociatedBundleCocycles]
    [Fact HasSmoothOperations] [Fact HasEquivariantBundleMaps] [Fact CodiffSelfDualIdentities] [Fact GaugeConnectionIdentities] [Fact FirstOrderOperatorIdentities] [Fact PrincipalSymbolEquivariance]
    [Fact DeformationExpansion] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ) (c : Configuration 𝒜 r s V) (hc : M.IsSmoothConfiguration c) :
    ∃ (T : B.configCocycle.smoothSections →ₗ[ℝ] ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle).smoothSections)
      (Ts : ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle).smoothSections →ₗ[ℝ] B.configCocycle.smoothSections),
      IsAnticommutingSymbolOp M.frameGeometry T ∧ IsAnticommutingSymbolOp M.frameGeometry Ts ∧
      (∀ v w, M.frameGeometry.integral (fun a x => ⟪(T v).1 a x, w.1 a x⟫) =
        M.frameGeometry.integral fun a x => ⟪v.1 a x, (Ts w).1 a x⟫) ∧
      (∀ v a, ∀ x ∈ 𝒜.chartTarget a, (T v).1 a x = P.deformationOperator t (M.frame a) (c.potential a) (c.matterField a) (v.1 a) x) ∧
      ∀ (ξ : B.adjointCocycle.smoothSections) w, (∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = WithLp.toLp 2 (WithLp.toLp 2 (ξ.1 a x, 0), 0)) →
        ∀ a, ∀ x ∈ 𝒜.chartTarget a, (Ts w).1 a x = -P.infinitesimalGaugeAction (M.frame a) (c.potential a) (c.matterField a) (ξ.1 a) x := by
  have A := Fact.out (p := HasAssociatedBundleCocycles) (B := B) B.adjointCocycle hP
  have H := Fact.out (p := HasEquivariantBundleMaps) M B.adjointCocycle hP A.adjointCocycle_isOrthogonalCocycle
  have N := Fact.out (p := HasSmoothOperations) M t hP
  have Cn := Fact.out (p := HasMetricConnectionCalculus) M.frameGeometry
  have vT : (B.adjointCocycle.cotangentTensor M.frameGeometry).IsOrthogonalCocycle := (Fact.out (p := HasSmoothSectionCalculus) M.frameGeometry B.adjointCocycle B.adjointCocycle).cotangentTensor_isOrthogonalCocycle A.adjointCocycle_isOrthogonalCocycle
  have vX : B.configCocycle.IsOrthogonalCocycle := (Fact.out (p := HasSmoothSectionCalculus) M.frameGeometry _ _).orthogonalSum_isOrthogonalCocycle vT A.positiveActionCocycle_isOrthogonalCocycle
  have horth : (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).IsOrthogonalCocycle := (Fact.out (p := HasSmoothSectionCalculus) M.frameGeometry _ _).orthogonalSum_isOrthogonalCocycle A.adjointCocycle_isOrthogonalCocycle (A.selfDualCocycle_isOrthogonalCocycle A.adjointCocycle_isOrthogonalCocycle)
  have cAd := N.adjointConnection_isMetricConnection hc.isConnection
  have cT := (Cn.2.2 _ _ B.adjointCocycle (fun a => adjointConnection (c.potential a)) A.adjointCocycle_isOrthogonalCocycle cAd).cotangentTensor_isMetricConnection
  have cX : B.configCocycle.IsMetricConnection M.frameGeometry fun a => ((adjointConnection (c.potential a)).cotangentTensor (M.frame a)).orthogonalSum (P.positiveSpinorConnection (M.frame a) (c.potential a)) :=
    (Cn.2.2 _ _ _ _ vT cT).orthogonalSum_isMetricConnection (N.positiveSpinorConnection_isMetricConnection hc.isConnection)
  have c1 := (Cn.2.2 _ _ _ _ A.adjointCocycle_isOrthogonalCocycle cAd).orthogonalSum_isMetricConnection (H.selfDualTensor_isMetricConnection cAd)
  have cZ := (Cn.2.2 _ _ _ _ horth c1).orthogonalSum_isMetricConnection (N.negativeSpinorConnection_isMetricConnection hc.isConnection)
  have hγ : (B.configCocycle.cotangentTensor M.frameGeometry).IsConstantBundleMap ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle)
      (principalSymbol fun i => orthogonalSumProd (codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i ∘L orthogonalSumFst _ _) (P.symbol i ∘L orthogonalSumSnd _ _)) := isConstantBundleMap_orthogonalSum M.frameGeometry H.codiffSelfDualSymbol_isConstantBundleMap H.symbol_isConstantBundleMap
  have dt := fun (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s) => (Fact.out (p := FirstOrderOperatorIdentities)).hasParallelAnticommutingSymbol_orthogonalSum
    ((Fact.out (p := CodiffSelfDualIdentities)).selfDual_hasParallelAnticommutingSymbol e U (adjointConnection A)) ((Fact.out (p := GaugeConnectionIdentities)).hasParallelAnticommutingSymbol e U A hP)
  have d0 := dt Frame.flat ∅ 0
  obtain ⟨L, hL, sL⟩ := exists_contDiffOn_zeroOrderDeformation hP t
  have hE : IntertwinesCocycles B.configCocycle ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle) fun a x => L (c.matterField a x) := by
    intro a b x hx v
    simp only [hL]
    rw [hc.isSmoothSection.2 a b x hx]
    exact (Fact.out (p := PrincipalSymbolEquivariance)).zerothOrderDeformation_equivariant t _ v.fst v.snd hP (B.liftedTransition_mem_unitary a b x hx)
  obtain ⟨T, Ts, Zs, h1, h2, h3, h4, h5, h6⟩ := exists_isAnticommutingSymbolOp_and_formalAdjoint M.frameGeometry vX (deformationCocycle_isOrthogonalCocycle hP M) cX cZ hγ
    (fun a => dt (M.frame a) (𝒜.chartTarget a) (c.potential a)) d0.inner_apply_eq_inner_adjoint d0.adjoint_comp_add_adjoint_comp d0.comp_adjoint_add_comp_adjoint
    (fun a => sL _ _ (hc.isSmoothSection.1 a)) hE
  refine ⟨T, Ts, h1, h2, h3, fun v a x hx => ?_, fun ξ w hw a x hx => ?_⟩
  · rw [h4 v a x hx, (Fact.out (p := DeformationExpansion)).deformationOperator_eq_firstOrderOperator_add t ((M.frame_isSmoothOn a).differentiableAt (v.2.1.1 a) hx), hL]
    rfl
  · have hz : Zs a x (w.1 a x) = WithLp.toLp 2 (0, -P.infinitesimalAction (ξ.1 a x) (c.matterField a x)) := by
      refine ext_inner_left ℝ fun v => ?_
      rw [← h6, hL, hw a x hx, inner_zeroOrderDeformation_inl]
    have hd := neg_firstOrderOperator_inl_eq_covariantDeriv (M.frame a) (adjointConnection (c.potential a)) (P.negativeSpinorConnection (M.frame a) (c.potential a)) P.adjointSymbol (u := w.1 a)
      ((M.frame_isSmoothOn a).differentiableAt (ξ.2.1.1 a) hx)
      (Filter.eventuallyEq_of_mem ((M.frame_isSmoothOn a).isOpen.mem_nhds hx) (hw a))
    rw [h5 w a x hx, hz]
    refine (congrArg (· + _) hd).trans (orthogonalSum_ext ?_ ?_)
    · show covariantDeriv _ _ _ _ + 0 = - -covariantDeriv _ _ _ _
      rw [add_zero, neg_neg]
    · exact zero_add _

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ V] in
theorem deformationOperator_congr_of_eventuallyEq [Fact DeformationExpansion] (t : GaugeFactor r s → ℝ) {e : Frame} {A : GaugePotential r s} {Φ : RealFourSpace → V}
    {u v : RealFourSpace → OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x) (h : u =ᶠ[𝓝 x] v) :
    P.deformationOperator t e A Φ u x = P.deformationOperator t e A Φ v x := by
  rw [(Fact.out (p := DeformationExpansion)).deformationOperator_eq_firstOrderOperator_add t hu,
    (Fact.out (p := DeformationExpansion)).deformationOperator_eq_firstOrderOperator_add t (hu.congr_of_eventuallyEq h.symm),
    (firstOrderOperator_congr h _).eq_of_nhds, h.eq_of_nhds]
end FoldChartGluing
open FoldChartGluing

theorem deformationOperatorSplitting_holds [Fact LocalOperatorsExist] [Fact GeometricSystemCorrespondence] [Fact BundleCocyclesOrthogonal] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegrationByPartsIdentities]
    [Fact IntegralPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] [Fact HasEquivariantBundleMaps] [Fact CodiffSelfDualIdentities] [Fact GaugeConnectionIdentities]
    [Fact FirstOrderOperatorIdentities] [Fact PrincipalSymbolEquivariance] [Fact DeformationExpansion] : DeformationOperatorSplitting := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 hG t u
  obtain ⟨hcfg, -, -, -, -, -, hd⟩ := Fact.out (p := GeometricSystemCorrespondence) X 𝒜 r s V P hP B 𝒟 𝒮 hG t
  obtain ⟨vX, vY, vL, -⟩ := Fact.out (p := BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have hc := hcfg u
  have vZ := deformationCocycle_isOrthogonalCocycle hP (𝒟.metric t)
  have N := Fact.out (p := HasSmoothOperations) (𝒟.metric t) (𝒟.coupling t) hP
  have eX := (Fact.out (p := LocalOperatorsExist) X 𝒜 _ _ vX _ _ vL).1
  have eY := (Fact.out (p := LocalOperatorsExist) X 𝒜 _ _ vY _ _ vL).1
  have eL := (Fact.out (p := LocalOperatorsExist) X 𝒜 _ _ vL _ _ vL).1
  obtain ⟨T, Ts, h1, h2, h3, h4, h5⟩ := exists_deformationOperator_and_adjoint hP (𝒟.metric t) (𝒟.coupling t) _ hc
  obtain ⟨pL, pY, iL, iY, s1, s2, s3, s4, s5, hsplit, s7, s8, s9⟩ := exists_sections_splitting_orthogonalSum vL vY vZ
  refine ⟨vZ, T, Ts, pL, pY, iL, iY, h1, h2, h3, h4, ?_, ?_, ?_, s1, s2, s3, s4, ?_, hsplit, s7, s8, s9⟩
  · refine LinearMap.ext fun v => eL _ _ fun a x hx => ?_
    show (pL (T v)).1 a x = _
    rw [(hsplit _ a x hx).1, h4 v a x hx, (hd u a x hx).2.1 v]
    rfl
  · refine LinearMap.ext fun v => eY _ _ fun a x hx => ?_
    show (pY (T v)).1 a x = _
    rw [(hsplit _ a x hx).2, h4 v a x hx, (hd u a x hx).2.1 v]
    rfl
  · refine LinearMap.ext fun ξ => eX _ _ fun a x hx => ?_
    show (Ts (iL ξ)).1 a x = -(𝒮.infinitesimalAction t u ξ).1 a x
    rw [h5 ξ _ (s5 ξ) a x hx, (hd u a x hx).2.2 ξ]
  · obtain ⟨L, hL, sL⟩ := exists_contDiffOn_bracket_action P
    refine ⟨fun a x => L _ _, fun a => sL _ _ _ ((N.isSmoothSection_curvatureResidual hc).1 a) ((N.isSmoothSection_chiralOperator hc.isConnection hc.isSmoothSection).1 a),
      fun ξ a x hx => ?_⟩
    have he := (𝒟.metric t).frame_isSmoothOn a
    have e1 := (hd u a x hx).2.1 (𝒮.infinitesimalAction t u ξ)
    rw [deformationOperator_congr_of_eventuallyEq _ (he.differentiableAt ((𝒮.infinitesimalAction t u ξ).2.1.1 a) hx)
      (Filter.eventuallyEq_of_mem (he.isOpen.mem_nhds hx) fun y hy => (hd u a y hy).2.2 ξ)] at e1
    obtain ⟨c1, c2, -⟩ := (Fact.out (p := DeformationExpansion)).deformationOperator_comp_infinitesimalGaugeAction (𝒟.coupling t) hP he (hc.isConnection.smooth a)
      (hc.isSmoothSection.1 a) (ξ.2.1.1 a) x hx
    rw [e1] at c1 c2
    refine orthogonalSum_ext (PiLp.ext fun b => ?_) ?_
    · exact (c1 b).trans ((hL _ _ _).1 b).symm
    · exact c2.trans (hL _ _ _).2.symm

instance instFactGeometricExpansionCollected
    [Fact LocalOperatorsExist] [Fact GeometricSystemCorrespondence] [Fact BundleCocyclesOrthogonal] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegrationByPartsIdentities]
    [Fact IntegralPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] [Fact HasEquivariantBundleMaps] [Fact CodiffSelfDualIdentities] [Fact GaugeConnectionIdentities]
    [Fact FirstOrderOperatorIdentities] [Fact PrincipalSymbolEquivariance] [Fact DeformationExpansion] : Fact DeformationOperatorSplitting := ⟨deformationOperatorSplitting_holds⟩

end MonopoleEquations
