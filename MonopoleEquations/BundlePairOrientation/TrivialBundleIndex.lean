import MonopoleEquations.BundlePairOrientation.TrivialBundleCodiffSelfDualKernel
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace TrivialBundleCodiffSelfDualKernel

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}

theorem finrank_ker_codiffSelfDualAdjoint_trivial_eq_one [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities] [Fact AtlasPropertiesHold]
    [Fact HasAssociatedBundleCocycles] [Fact HasEquivariantBundleMaps] [Fact TwoFormDecomposition] [Fact CodiffSelfDualIdentities] [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq]
    [Fact CurvatureIdentities] [Fact ParallelSectionProperties] [ConnectedSpace X]
    (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (hTC : Nonempty (InversionChartPair X))
    (Ts : (B.codiffSelfDualPair (TransitionCocycle.trivial 𝒜 ℝ)).targetCocycle.smoothSections →ₗ[ℝ] (B.codiffSelfDualPair (TransitionCocycle.trivial 𝒜 ℝ)).sourceCocycle.smoothSections)
    (hTs : ∀ v a, ∀ x ∈ 𝒜.chartTarget a, (Ts v).1 a x = -covariantFirstOrderOperator (M.frame a)
      (((0 : Fin 𝒜.numCharts → Connection ℝ) a).orthogonalSum (((0 : Fin 𝒜.numCharts → Connection ℝ) a).selfDualTensor (M.frame a))) (codiffSelfDualSymbolAdjoint ℝ) (v.1 a) x) :
    Module.finrank ℝ (LinearMap.ker Ts) = 1 := by
  have hU : ∀ a, IsOpen (𝒜.chartTarget a) := fun a => (M.frame_isSmoothOn a).isOpen
  have hA := (Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have hAs := (Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))
  have hAsd := (Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)) (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))
  have hAss := (Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)))
    ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)))
  have hcs : ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).IsSmoothSection
      (fun _ _ => WithLp.toLp 2 ((1 : ℝ), (0 : SelfDualTensor ℝ))) :=
    hAs.isSmoothSection_pair (u := fun _ _ => (1 : ℝ)) (v := fun _ _ => (0 : SelfDualTensor ℝ))
      (hA.trivial_isSmoothSection_iff.2 ⟨fun _ => contDiffOn_const, fun _ _ _ _ => rfl⟩) hAsd.isSmoothSection_zero
  let s0 : (B.codiffSelfDualPair (TransitionCocycle.trivial 𝒜 ℝ)).targetCocycle.smoothSections :=
    ⟨𝒜.indicatorTarget (fun _ _ => WithLp.toLp 2 ((1 : ℝ), (0 : SelfDualTensor ℝ))), hAss.isSmoothSection_indicatorTarget hcs,
      fun a x hx => Set.indicator_of_notMem hx _⟩
  have hs0U : ∀ a, ∀ x ∈ 𝒜.chartTarget a, s0.1 a x = WithLp.toLp 2 ((1 : ℝ), (0 : SelfDualTensor ℝ)) :=
    fun a x hx => by
      show (𝒜.chartTarget a).indicator (fun _ => WithLp.toLp 2 ((1 : ℝ), (0 : SelfDualTensor ℝ))) x = _
      exact Set.indicator_of_mem hx _
  have hs0ker : Ts s0 = 0 := by
    apply Subtype.ext
    funext a x
    show (Ts s0).1 a x = 0
    by_cases hx : x ∈ 𝒜.chartTarget a
    · rw [hTs s0 a x hx]
      have hE : Set.EqOn (s0.1 a) (fun _ => WithLp.toLp 2 ((1 : ℝ), (0 : SelfDualTensor ℝ))) (𝒜.chartTarget a) :=
        fun y hy => hs0U a y hy
      rw [firstOrderOperator_congr _ _ _ (hE.eventuallyEq_of_mem ((hU a).mem_nhds hx))]
      simp [covariantFirstOrderOperator, covariantDerivAlong, directionalDeriv_const, Connection.orthogonalSum, orthogonalSumProd, orthogonalSumSnd, orthogonalSumFst, Prod.mk_zero_zero, WithLp.toLp_zero]
    · exact (Ts s0).2.2 a x hx
  have hne : s0 ≠ 0 := by
    obtain ⟨T⟩ := hTC
    obtain ⟨a, ha⟩ := 𝒜.exists_mem_chart_source ((T.chart 0).symm 0)
    intro h
    have h1 := hs0U a _ ((𝒜.chart a).map_source ha)
    rw [h] at h1
    have h2 := congrArg WithLp.fst h1
    simp at h2
  have hspan : LinearMap.ker Ts = Submodule.span ℝ {s0} := by
    apply le_antisymm
    · intro v hv
      obtain ⟨c, hc⟩ := exists_const_of_codiffSelfDualAdjoint_eq_zero M hP hTC Ts hTs v (LinearMap.mem_ker.mp hv)
      rw [Submodule.mem_span_singleton]
      refine ⟨c, Subtype.ext (funext fun a => funext fun x => ?_)⟩
      show c • s0.1 a x = v.1 a x
      by_cases hx : x ∈ 𝒜.chartTarget a
      · rw [hs0U a x hx, hc a x hx, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
      · rw [v.2.2 a x hx, s0.2.2 a x hx, smul_zero]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hs0ker
  rw [hspan, finrank_span_singleton hne]
end

end TrivialBundleCodiffSelfDualKernel

open TrivialBundleCodiffSelfDualKernel in
theorem trivialIndexOfInversionCharts [Fact BundlePairAxioms] [Fact ExistsOperatorsWithSymbols] [Fact OperatorsWithSymbolElliptic] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities] [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact HasEquivariantBundleMaps] [Fact TwoFormDecomposition]
    [Fact CodiffSelfDualIdentities] [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq] [Fact CurvatureIdentities] [Fact ParallelSectionProperties]
    [Fact ClutchedBundleHasRoundMetric] : TrivialIndexOfInversionCharts := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M hP hTC
  have : ConnectedSpace X := by
    obtain ⟨T⟩ := hTC
    exact ((Fact.out (p := ClutchedBundleHasRoundMetric)) P T (fun _ => 1) hP
      ⟨contDiffOn_const, fun _ _ => (unitary _).one_mem⟩).2.2.1
  have hA := (Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have htv : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := hA.trivial_isOrthogonalCocycle
  have hconn0 : (TransitionCocycle.trivial 𝒜 ℝ).IsMetricConnection M.frameGeometry 0 := ((Fact.out (p := HasMetricConnectionCalculus)) M.frameGeometry).2.1
  have hCv : (B.codiffSelfDualPair (TransitionCocycle.trivial 𝒜 ℝ)).IsAnticommutingSymbol M.frameGeometry :=
    (((Fact.out (p := BundlePairAxioms)) X 𝒜 r s V P B M hP).2.2.1 ℝ (TransitionCocycle.trivial 𝒜 ℝ) htv).1
  obtain ⟨T, Ts, hRD, hT, hTs, hadj⟩ :=
    ((Fact.out (p := ExistsOperatorsWithSymbols)) X 𝒜 r s V P B M hP).2.2 ℝ (TransitionCocycle.trivial 𝒜 ℝ) 0 htv hconn0
  have hE := (((Fact.out (p := OperatorsWithSymbolElliptic)) X 𝒜 M.frameGeometry _ _ (B.codiffSelfDualPair (TransitionCocycle.trivial 𝒜 ℝ)) hCv).2 T hRD).2.2
    Ts hadj
  show (B.codiffSelfDualPair (TransitionCocycle.trivial 𝒜 ℝ)).index M.frameGeometry = -1
  rw [hE.2.2, injective_of_eq_codiffSelfDualOperator_trivial M hP hTC T hT, finrank_ker_codiffSelfDualAdjoint_trivial_eq_one M hP hTC Ts hTs, finrank_bot]
  norm_num

instance instFactTrivialIndexOfInversionCharts
    [Fact BundlePairAxioms] [Fact ExistsOperatorsWithSymbols] [Fact OperatorsWithSymbolElliptic] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities] [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact HasEquivariantBundleMaps] [Fact TwoFormDecomposition]
    [Fact CodiffSelfDualIdentities] [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq] [Fact CurvatureIdentities] [Fact ParallelSectionProperties]
    [Fact ClutchedBundleHasRoundMetric] : Fact TrivialIndexOfInversionCharts := ⟨trivialIndexOfInversionCharts⟩

end MonopoleEquations
