import MonopoleEquations.BundlePairOrientation.TrivialBundleCodiffSelfDualInjective
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace TrivialBundleCodiffSelfDualKernel

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}

theorem exists_const_of_codiffSelfDualAdjoint_eq_zero [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities] [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles]
    [Fact HasEquivariantBundleMaps] [Fact TwoFormDecomposition] [Fact CodiffSelfDualIdentities] [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq]
    [Fact CurvatureIdentities] [Fact ParallelSectionProperties] [ConnectedSpace X]
    (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (hTC : Nonempty (InversionChartPair X))
    (Ts : (B.codiffSelfDualPair (TransitionCocycle.trivial 𝒜 ℝ)).targetCocycle.smoothSections →ₗ[ℝ] (B.codiffSelfDualPair (TransitionCocycle.trivial 𝒜 ℝ)).sourceCocycle.smoothSections)
    (hTs : ∀ v a, ∀ x ∈ 𝒜.chartTarget a, (Ts v).1 a x = -covariantFirstOrderOperator (M.frame a)
      (((0 : Fin 𝒜.numCharts → Connection ℝ) a).orthogonalSum (((0 : Fin 𝒜.numCharts → Connection ℝ) a).selfDualTensor (M.frame a))) (codiffSelfDualSymbolAdjoint ℝ) (v.1 a) x)
    (v : (B.codiffSelfDualPair (TransitionCocycle.trivial 𝒜 ℝ)).targetCocycle.smoothSections) (hv : Ts v = 0) :
    ∃ c : ℝ, ∀ a, ∀ x ∈ 𝒜.chartTarget a, v.1 a x = WithLp.toLp 2 (c, (0 : SelfDualTensor ℝ)) := by
  have hU : ∀ a, IsOpen (𝒜.chartTarget a) := fun a => (M.frame_isSmoothOn a).isOpen
  have hA := (Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have htv : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := hA.trivial_isOrthogonalCocycle
  have hT1v : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).IsOrthogonalCocycle := hA.cotangentTensor_isOrthogonalCocycle htv
  have hA1 := (Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry) ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry)
  have hMA : M.frameGeometry.IntegralProperties := (Fact.out (p := IntegralPropertiesHold)) M.frameGeometry
  have hFA : TwoFormDecomposition := Fact.out
  have hconn0 : (TransitionCocycle.trivial 𝒜 ℝ).IsMetricConnection M.frameGeometry 0 := ((Fact.out (p := HasMetricConnectionCalculus)) M.frameGeometry).2.1
  have hC0 := ((Fact.out (p := HasMetricConnectionCalculus)) M.frameGeometry).2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 htv hconn0
  have hconnT : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).IsMetricConnection M.frameGeometry (fun a => Connection.cotangentTensor 0 (M.frame a)) := hC0.cotangentTensor_isMetricConnection
  have hH : M.HasConstantBundleMaps (TransitionCocycle.trivial 𝒜 ℝ) := (Fact.out (p := HasEquivariantBundleMaps)) M (TransitionCocycle.trivial 𝒜 ℝ) hP htv
  have hBA : B.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial 𝒜 ℝ) := (Fact.out (p := HasAssociatedBundleCocycles)) _ hP
  have hSDv : (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsOrthogonalCocycle := hBA.selfDualCocycle_isOrthogonalCocycle htv
  have hAs := (Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))
  have hvs : ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).IsSmoothSection v.1 := v.2.1
  set f : 𝒜.LocalFamily ℝ := fun a y => (v.1 a y).fst with hf
  set w : 𝒜.LocalFamily (SelfDualTensor ℝ) := fun a y => (v.1 a y).snd with hw
  have hfs : (TransitionCocycle.trivial 𝒜 ℝ).IsSmoothSection f :=
    ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)))
      (TransitionCocycle.trivial 𝒜 ℝ)).isSmoothSection_map hAs.hom_orthogonalSumFst hvs
  have hws : (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection w :=
    ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)))
      (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).isSmoothSection_map hAs.hom_orthogonalSumSnd hvs
  have hfd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, DifferentiableAt ℝ (f a) x := fun a x hx =>
    ((hfs.1 a).contDiffAt ((hU a).mem_nhds hx)).differentiableAt (by simp)
  have hwd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, DifferentiableAt ℝ (w a) x := fun a x hx =>
    ((hws.1 a).contDiffAt ((hU a).mem_nhds hx)).differentiableAt (by simp)
  have hvfw : ∀ a, v.1 a = fun y => WithLp.toLp 2 (f a y, w a y) := fun a => rfl
  have hker : ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (M.frame a) 0 (f a) x =
      (2 : ℝ) • divergence (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (fun y => selfDualToTwoTensor ℝ (w a y)) x := by
    intro a x hx
    have h0 : (Ts v).1 a x = 0 := by rw [hv]; rfl
    rw [hTs v a x hx] at h0
    simp only [Pi.zero_apply] at h0
    rw [hvfw a, ((Fact.out (p := CodiffSelfDualIdentities)).neg_firstOrderOperator_adjoint_eq (M.frame a) (0 : Connection ℝ) (f a) (w a) x (hfd a x hx)
      (hwd a x hx)).1] at h0
    exact sub_eq_zero.mp h0
  have hsF : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).IsSmoothSection (fun a => covariantDeriv (M.frame a) 0 (f a)) := hC0.isSmoothSection_covariantDeriv hfs
  have hsW : (((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry).IsSmoothSection (fun a y => selfDualToTwoTensor ℝ (w a y)) :=
    ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))
      (((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry)).isSmoothSection_map hH.selfDualInclusion_isConstantBundleMap hws
  have hibp₀ := ((Fact.out (p := IntegrationByPartsIdentities)) M.frameGeometry ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry) (fun a => Connection.cotangentTensor 0 (M.frame a))
    hT1v hconnT).1 _ _ hsF hsW
  have hL : M.frameGeometry.integral (fun a x => ⟪covariantDeriv (M.frameGeometry.frame a) (Connection.cotangentTensor 0 (M.frame a))
      (fun y => covariantDeriv (M.frame a) 0 (f a) y) x, selfDualToTwoTensor ℝ (w a x)⟫) = 0 := by
    rw [hMA.integral_congr (g := fun _ _ => 0) (fun a x hx => ?_)]
    · exact integral_zero hMA
    refine inner_eq_zero_of_symm_of_antisymm _ _ (fun i j => ?_) (hFA.parts_of_inclusions (w a x)).2.2.2.2.2.2.1
    have hr := (Fact.out (p := CurvatureIdentities)).secondCovariantDeriv_sub_swap_eq_curvature (M.frame_isSmoothOn a) (Γ := (0 : Connection ℝ)) contDiffOn_const
      (hfs.1 a) x hx i j
    rw [curvature_zero] at hr
    exact sub_eq_zero.mp hr
  have hd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, divergence (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (fun y => selfDualToTwoTensor ℝ (w a y)) x =
      (1 / 2 : ℝ) • covariantDeriv (M.frame a) 0 (f a) x := by
    intro a x hx
    rw [hker a x hx, smul_smul]; norm_num
  have hR : M.frameGeometry.integral (fun a x => ⟪covariantDeriv (M.frame a) 0 (f a) x,
      divergence (M.frameGeometry.frame a) (Connection.cotangentTensor 0 (M.frame a)) (fun y => selfDualToTwoTensor ℝ (w a y)) x⟫) =
      (1 / 2 : ℝ) * M.frameGeometry.integral (fun a x => ⟪covariantDeriv (M.frame a) 0 (f a) x, covariantDeriv (M.frame a) 0 (f a) x⟫) := by
    rw [← hMA.integral_const_mul]
    refine hMA.integral_congr (fun a x hx => ?_)
    show ⟪_, divergence (M.frame a) _ _ x⟫ = _
    rw [hd a x hx, real_inner_smul_right]
  have hI : M.frameGeometry.integral (fun a x => ⟪covariantDeriv (M.frame a) 0 (f a) x, covariantDeriv (M.frame a) 0 (f a) x⟫) = 0 := by
    have := hibp₀; rw [hL, hR] at this; linarith
  have hz := hMA.eq_zero_of_integral_nonpos (hA1.isSmooth_inner hT1v hsF hsF).1 (fun a x _ => real_inner_self_nonneg) hI.le
  have hcovf0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (M.frame a) 0 (f a) x = 0 := fun a x hx => by
    simpa using hz a x hx
  obtain ⟨c, hc⟩ := ((Fact.out (p := ParallelSectionProperties)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) 0 htv hconn0).1 f
    (hA.trivial_isSmoothSection_iff.1 hfs).2 hfs.1 (fun a x hx i => by
      rw [← covariantDeriv_zero_apply]; exact congrArg (fun t : CotangentTensor ℝ => t i) (hcovf0 a x hx))
  have hdv0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      divergence (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (fun y => selfDualToTwoTensor ℝ (w a y)) x = 0 := fun a x hx => by
    rw [hd a x hx, hcovf0 a x hx, smul_zero]
  have hcl : M.frameGeometry.IsClosedTwoForm (fun a y => selfDualToTwoTensor ℝ (w a y)) :=
    ⟨hsW, fun a x _ i j => (hFA.parts_of_inclusions (w a x)).2.2.2.2.2.2.1 i j,
      fun a x hx i j k => cyclicSum_covariantDeriv_selfDualInclusion_eq_zero hFA (M.frame a) (w a) x (hwd a x hx) (hdv0 a x hx) i j k⟩
  obtain ⟨α, hα, hαe⟩ := ((Fact.out (p := SphereClosedFormsExact)) M.frameGeometry hTC).1 _ hcl
  have hEI := (Fact.out (p := ExactFormSelfDualIntegralEq)) M α hP hα
  have hαe' : ∀ a, ∀ x ∈ 𝒜.chartTarget a, antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (α a) x) = selfDualToTwoTensor ℝ (w a x) :=
    hαe
  have hl : M.frameGeometry.integral (fun a x => ‖selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (α a) x))‖ ^ 2) =
      M.frameGeometry.integral (fun a x => ‖w a x‖ ^ 2) := hMA.integral_congr (fun a x hx => by
    rw [hαe' a x hx, (hFA.parts_of_inclusions (w a x)).1])
  have hr : M.frameGeometry.integral (fun a x => ‖antiSelfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (α a) x))‖ ^ 2) =
      0 := by
    rw [hMA.integral_congr (g := fun _ _ => 0) (fun a x hx => by
      rw [hαe' a x hx, (hFA.parts_of_inclusions (w a x)).2.2.2.1]; simp)]
    exact integral_zero hMA
  rw [hl, hr] at hEI
  have hcw : 𝒜.IsContinuous (fun a x => ‖w a x‖ ^ 2) :=
    (((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)) (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).isSmooth_norm_sq
      hSDv hws).2.1
  have hw0 := hMA.eq_zero_of_integral_nonpos hcw (fun a x _ => by positivity) hEI.le
  refine ⟨c, fun a x hx => ?_⟩
  rw [hvfw a]
  have h1 : w a x = 0 := by simpa using hw0 a x hx
  show WithLp.toLp 2 (f a x, w a x) = _
  rw [h1, hc a x hx]
end

end TrivialBundleCodiffSelfDualKernel
end MonopoleEquations
