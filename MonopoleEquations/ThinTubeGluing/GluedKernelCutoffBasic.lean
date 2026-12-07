import MonopoleEquations.ThinTubeGluing.GluedUnitarizerSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace GluedKernelCutoff

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}

theorem contDiffOn_toLp_pair {A : GaugePotential 2 2} {Φ : RealFourSpace → MatterSpace} {U : Set RealFourSpace} (hA : ContDiffOn ℝ ∞ A U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) : ContDiffOn ℝ ∞ (fun x => (WithLp.toLp 2 (A x, Φ x) : FieldSpace)) U :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).symm.contDiff.comp_contDiffOn (hA.prodMk hΦ)

theorem contDiffOn_toFields_of_isSmoothConfiguration {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) (a : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (c.toFields a) (𝒜.chartTarget a) :=
  contDiffOn_toLp_pair (hc.isConnection.smooth a) (hc.isSmoothSection.1 a)

theorem contDiffOn_uncurry_of_isEquivariantPointwisePerturbation {N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} (hN : IsEquivariantPointwisePerturbation B (fun _ => N)) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N a p.1 p.2) (𝒜.chartTarget a ×ˢ univ) := by
  have h := hN.isSmoothFibreMapFamily.contDiffOn a
  have hm : ContDiff ℝ ∞ (fun p : RealFourSpace × MatterSpace => ((0 : ℝ), p.1, p.2)) :=
    contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)
  exact h.comp hm.contDiffOn fun p hp => ⟨mem_univ _, hp.1, hp.2⟩

theorem map_groupAction_of_isEquivariantPointwisePerturbation {N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} (hN : IsEquivariantPointwisePerturbation B (fun _ => N)) (a : Fin 𝒜.numCharts) :
    ∀ x ∈ 𝒜.chartTarget a, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N a x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N a x v) :=
  fun x hx g hg v => by rw [hN.apply_groupAction_eq 0 a x hx g hg v, actOnEquation_gaugeToFibreAlgebra]

theorem solvesOn_toFields_of_isPerturbedSolution {N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} {z : Configuration 𝒜 2 2 RepresentationSpace} (hz : S.metric.IsPerturbedSolution firstRepCouplings 0 N z) (a : Fin 𝒜.numCharts) :
    SolvesOn (S.metric.frame a) (N a) (𝒜.chartTarget a) (z.toFields a) := by
  refine ⟨contDiffOn_toFields_of_isSmoothConfiguration hz.1 a, fun x hx => ?_⟩
  have h := hz.2 a x hx
  simp only [Pi.zero_apply, sub_zero] at h
  exact h

theorem isEquivariantPointwisePerturbation_pinnedPerturbation_add [Fact PinnedPerturbationAdmissible] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) (hok : S.Admissible Ω) {O : Set X} {lam : X → ℝ}
    {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} {θ : ℝ} (hF : S.PairingHypotheses Ω O lam Xp θ) : IsEquivariantPointwisePerturbation B (fun _ => S.pinnedPerturbation n 1 lam + Xp) := by
  have hpath : IsSmoothStructureFamily (fun _ : ℝ => S) :=
    ⟨fun a => (S.metric.frame_isSmoothOn a).contDiffOn.comp contDiff_snd.contDiffOn fun z hz => hz.2,
      hok.contMDiff_conformalFactor.comp contMDiff_snd, hok.contMDiff_cutoff.comp contMDiff_snd, hok.contMDiff_depth.comp contMDiff_snd⟩
  have h := ((Fact.out (p := PinnedPerturbationAdmissible)) δ₀ n hT X 𝒜 B (fun _ => S) Ω (fun _ => 1) (fun _ => lam) hpath
    (fun _ => hok) contDiff_const (hF.contMDiff_and_mem_of_ne_one.1.comp contMDiff_snd) (fun _ => hF.contMDiff_and_mem_of_ne_one.2)).1
  exact isEquivariantPointwisePerturbation_add h hF.admissible_perturbation

theorem isSmoothSection_infinitesimalGaugeAction [Fact TubeChartPullbackOperatorProperties] (T : TubeCoveringChart S.metric Ω L ρ) (hd : B.HasDiagonalTransitions) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c)
    {ξ : 𝒜.LocalFamily GaugeAlgebra} (hξ : B.adjointCocycle.IsSmoothSection ξ) : B.configCocycle.IsSmoothSection (fun a x => infinitesimalGaugeAction (S.metric.frame a) (c.toFields a) (ξ a) x) := by
  have hO := (Fact.out (p := TubeChartPullbackOperatorProperties)) X 𝒜 B S.metric Ω L ρ T hd
  obtain ⟨-, -, -, -, hY, -⟩ := hO
  obtain ⟨-, -, -, hcc⟩ := hY univ isOpen_univ
  have hcu : S.metric.IsSmoothConfigurationOn univ c := ((Fact.out (p := LocalNotionsUnivIffAndRestrict)) S.metric firstRepCouplings c c).1.2 hc
  obtain ⟨-, -, -, -, hξc, -⟩ := hcc c hcu
  exact (isSmoothSectionOn_univ_iff _ _).1 (hξc ξ ((isSmoothSectionOn_univ_iff _ _).2 hξ)).1

theorem linearizedEquations_sub_infinitesimalGaugeAction [Fact DeformationOperatorCalculus] {N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} (hN : IsEquivariantPointwisePerturbation B (fun _ => N)) {z : Configuration 𝒜 2 2 RepresentationSpace}
    (hz : S.metric.IsPerturbedSolution firstRepCouplings 0 N z) {v : 𝒜.LocalFamily FieldSpace} (hv : B.configCocycle.IsSmoothSection v) {ξ : 𝒜.LocalFamily GaugeAlgebra} (hξ : B.adjointCocycle.IsSmoothSection ξ)
    (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    periodicLinearizedEquations (S.metric.frame a) (N a) (z.toFields a) (fun u => v a u - infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) (ξ a) u) x =
      periodicLinearizedEquations (S.metric.frame a) (N a) (z.toFields a) (v a) x := by
  have hsol := solvesOn_toFields_of_isPerturbedSolution hz a
  have hop := (Fact.out : DeformationOperatorCalculus).2 (S.metric.frame a) (𝒜.chartTarget a) (N a) (z.toFields a) (S.metric.frame_isSmoothOn a) (contDiffOn_uncurry_of_isEquivariantPointwisePerturbation hN a)
    (contDiffOn_toFields_of_isSmoothConfiguration hz.1 a) (map_groupAction_of_isEquivariantPointwisePerturbation hN a)
  obtain ⟨-, -, -, hv4, hinf, -⟩ := hop
  have hξs : ContDiffOn ℝ ∞ (ξ a) (𝒜.chartTarget a) := hξ.1 a
  obtain ⟨hinfs, hinf0⟩ := hinf (ξ a) hξs
  obtain ⟨-, -, -, hlin⟩ := hv4 (infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) (ξ a)) hinfs
  obtain ⟨-, -, -, hlinx⟩ := hlin x hx
  have h := hlinx (fun _ => -1) (v a) contDiffOn_const (hv.1 a)
  have hd0 : ∀ i, (S.metric.frame a).directionalDeriv i (fun _ : RealFourSpace => (-1 : ℝ)) x = 0 := fun i => by simp [Frame.directionalDeriv]
  simp only [hd0, zero_smul, Finset.sum_const_zero, add_zero, neg_one_smul] at h
  have hfun : (fun y => -infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) (ξ a) y + v a y) =
      fun u => v a u - infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) (ξ a) u := by funext u; abel
  rw [hfun] at h
  have h2 : ∀ w : RealFourSpace → FieldSpace, periodicLinearizedEquations (S.metric.frame a) (N a) (z.toFields a) w x =
      WithLp.toLp 2 ((deformationOperator (S.metric.frame a) (N a) (z.toFields a) w x).fst.snd, (deformationOperator (S.metric.frame a) (N a) (z.toFields a) w x).snd) :=
    fun w => rfl
  rw [h2, h2 (v a), h]
  have h3 := hinf0 hsol x hx
  simp only [deformationOperator, WithLp.add_fst, WithLp.add_snd, WithLp.neg_fst, WithLp.neg_snd, h3]
  simp

theorem mk_one_one_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ((1 : ℍ), (1 : ℍ), g) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff] at hg ⊢
  refine ⟨?_, ?_⟩ <;> ext <;> simp [hg.1, hg.2]

theorem deck_mem_tube [Fact CoverCoordinateDeckProperties] (L : DeckLattice) {ρ : ℝ} {x : RealFourSpace} (hx : x ∈ tube ρ) (a b : ℤ) : L.deckTransform a b x ∈ tube ρ := by
  show threeHalvesRadius _ < ρ
  rw [(((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L).2.2.2.2.1 a b x).1]; exact hx

theorem isIrreducible_of_isGluedSolution [Fact IrreducibleNearSeed] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact RotatingSeedSliceProperties] [Fact RightHandSideProperties] [Fact FrameChangeActionProperties]
    [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] :
    ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (T : TubeCoveringChart S.metric Ω L ρ) R₁ R₂ e y δ R zU θ₀ J' θ lam Xp H c₀ z,
      ConnectedSpace X → δ < δ₀ → IsNormalizedModelSolution R₁ R₂ e y δ R zU → R ≤ J' →
      T.IsGluedSolution n lam Xp θ₀ R J' θ e y zU H c₀ z → S.metric.HasTrivialStabilizer z := by
  intro δ₀ n hT T R₁ R₂ e y δ R zU θ₀ J' θ lam Xp H c₀ z hconn hδ hM hRJ hG
  have hR : 6 ≤ R := by have := hM.radius_bounds; linarith
  have hCA := (Fact.out : CoverCoordinateDeckProperties)
  set x₀ : RealFourSpace := ofCoords ((R ^ ((2 : ℝ) / 3) : ℝ) : ℂ) 0 0 with hx₀
  have hs0 : threeHalvesRadius x₀ = R := by
    rw [(hCA.2.2.2.2.2.1 x₀).1, (hCA.2.2.2.2.2.2.1 _ 0 0).1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← Real.rpow_mul (by linarith)]
    norm_num
  have hx₀ρ : x₀ ∈ tube ρ := by show threeHalvesRadius x₀ < ρ; rw [hs0]; linarith [hG.radius_add_one_lt]
  have hd := hG.isAdapted.admissible.hasDiagonalTransitions
  have hTop := (Fact.out (p := TubeChartRadiusProperties)) X 𝒜 B S.metric Ω L ρ T hd
  have hsψ : T.radius (T.coveringMap x₀) = R := by rw [hTop.1 x₀ hx₀ρ, hs0]
  have hmem : T.coveringMap x₀ ∈ T.farZone (R - 1) := by show R - 1 < T.radius _; linarith
  have hΩ : T.coveringMap x₀ ∈ Ω := hG.pairingHypotheses.isOpen_and_subset.2 hmem
  have hAt : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  set a := 𝒜.chartIndex (T.coveringMap x₀)
  have hsrc : T.coveringMap x₀ ∈ (𝒜.chart a).source := hAt.mem_chart_chartIndex_source _
  have hSp := (Fact.out (p := TubeChartPullbackViaAnyLift)) X 𝒜 B S.metric Ω L ρ T hd
  obtain ⟨k, W, hL, hxW⟩ := hSp.1 a x₀ ⟨hx₀ρ, hsrc⟩
  obtain ⟨hpc, -, -, -, -, -, hnorm⟩ := (hSp.2 a W k hL).2 x₀ hxW univ isOpen_univ (mem_univ _)
  have hzc : S.metric.IsSmoothConfigurationOn univ z := ((Fact.out (p := LocalNotionsUnivIffAndRestrict)) S.metric firstRepCouplings z z).1.2 hG.isPerturbedSolution.1
  have e1 := hpc z hzc
  have e2 := (hnorm (by rw [hs0]; linarith) hG.isAdapted.admissible.normalizesImagIOn).2 (z.matterField a (𝒜.chart a (T.coveringMap x₀)))
  have hcore := hG.fieldGaugeTransform_eq_pullback x₀ (by show threeHalvesRadius x₀ < J' + 1; rw [hs0]; linarith)
  have hsnd : bifundamentalDoubletFirstRep.groupAction (star (H x₀)) (T.pullbackConfig z x₀).snd = (pullback zU x₀).snd := by rw [← hcore]; rfl
  have hQ := (Fact.out : RightHandSideProperties)
  have hunit : star (H x₀) ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    Unitary.star_mem (hG.isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn.mem_unitary x₀ hx₀ρ)
  obtain ⟨φ, -, hφn, hφeq⟩ := (hM.isUnitaryGauge_far x₀ (by rw [hs0]; linarith)).1
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hsd : firstRepBasePointAtOne ∈ seedOrbit := ⟨1, one_mem _, by rw [hV.groupAction_one, ContinuousLinearMap.one_apply]⟩
  have hlt : distSeedOrbit (z.matterField a (𝒜.chart a (T.coveringMap x₀))) < δ₀ := by
    calc distSeedOrbit (z.matterField a (𝒜.chart a (T.coveringMap x₀))) = framedDistSeedOrbit x₀ (bifundamentalDoubletFirstRep.positiveAction (k x₀) (z.matterField a (𝒜.chart a (T.coveringMap x₀)))) := e2.symm
      _ = framedDistSeedOrbit x₀ (T.pullbackConfig z x₀).snd := by rw [e1]; rfl
      _ = framedDistSeedOrbit x₀ (bifundamentalDoubletFirstRep.groupAction (star (H x₀)) (T.pullbackConfig z x₀).snd) := (hQ.2.2.2.2.1 x₀ _ _ hunit).symm
      _ = framedDistSeedOrbit x₀ (pullback zU x₀).snd := by rw [hsnd]
      _ = framedDistSeedOrbit x₀ (bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord x₀)) (firstRepBasePointAtOne + φ)) := by rw [hφeq]
      _ = distSeedOrbit (firstRepBasePointAtOne + φ) := hQ.2.2.2.2.2.2.2.2.2.2 y x₀ _
      _ ≤ dist (firstRepBasePointAtOne + φ) firstRepBasePointAtOne := Metric.infDist_le_dist_of_mem hsd
      _ = ‖φ‖ := by rw [dist_eq_norm, add_sub_cancel_left]
      _ < δ₀ := hφn.trans hδ
  exact (Fact.out (p := IrreducibleNearSeed)) δ₀ n hT X 𝒜 B S Ω hG.isAdapted.admissible hconn z hG.isPerturbedSolution.1
    ⟨a, 𝒜.chart a (T.coveringMap x₀), ⟨(𝒜.chart a).map_source hsrc, by
      show (𝒜.chart a).symm (𝒜.chart a (T.coveringMap x₀)) ∈ Ω; rw [(𝒜.chart a).left_inv hsrc]; exact hΩ⟩, hlt⟩

theorem pullbackField_of_mem_kernel [Fact PlaneLiftCompatibility] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact TubeChartIntegralFormula] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact OperatorsGaugeEquivariant]
    [Fact PinnedPerturbationAdmissible] [Fact FrameChangeActionProperties] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] :
    ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (T : TubeCoveringChart S.metric Ω L ρ) R₁ R₂ e y δ R zU θ₀ J' θ lam Xp H c₀ z,
      IsNormalizedModelSolution R₁ R₂ e y δ R zU → T.IsGluedSolution n lam Xp θ₀ R J' θ e y zU H c₀ z →
      let c' := fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun u => star (H u)) (T.pullbackConfig z)
      ContDiffOn ℝ ∞ c' (tube ρ) ∧ IsDeckEquivariantField L ρ (typeIsotropy y) c' ∧ EqOn c' (pullback zU) (tube (J' + 1)) ∧
      IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation (S.pinnedPerturbation n 1 lam + Xp)) ∧
      (∀ w : 𝒜.LocalFamily FieldSpace, B.configCocycle.IsSmoothSection w → ContDiffOn ℝ ∞ (T.pullbackField w) (tube ρ) ∧ IsDeckEquivariantField L ρ screwMotionLift (T.pullbackField w) ∧
        (∀ ρ₂, ρ₂ < ρ → L.area * L.normalizedIntegral 0 ρ₂ (fun x => ‖T.pullbackField w x‖ ^ 2) ≤ S.metric.frameGeometry.integral fun a x => ‖w a x‖ ^ 2) ∧
        let q := fun x => fieldSymmetryAction (1, 1, star (H x)) (T.pullbackField w x)
        ContDiffOn ℝ ∞ q (tube ρ) ∧ IsDeckEquivariantField L ρ (typeIsotropy y) q ∧ (∀ x ∈ tube ρ, ‖q x‖ = ‖T.pullbackField w x‖) ∧
        ((∀ a, ∀ x ∈ 𝒜.chartTarget a, balancedGaugeCondition (S.metric.frame a) (z.toFields a) (w a) x = 0 ∧
          periodicLinearizedEquations (S.metric.frame a) ((S.pinnedPerturbation n 1 lam + Xp) a) (z.toFields a) (w a) x = 0) →
          ∀ x ∈ tube ρ, deformationOperator branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation (S.pinnedPerturbation n 1 lam + Xp)) c' q x = 0)) := by
  intro δ₀ n hT T R₁ R₂ e y δ R zU θ₀ J' θ lam Xp H c₀ z hM hG c'
  have hd := hG.isAdapted.admissible.hasDiagonalTransitions
  have hAt : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hMA : S.metric.frameGeometry.IntegralProperties := (Fact.out (p := IntegralPropertiesHold)) S.metric.frameGeometry
  have hKV := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 2 2 MatterSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary) B
  obtain ⟨hh0, hBgf, -, -, hYc, -⟩ := (Fact.out (p := TubeChartPullbackOperatorProperties)) X 𝒜 B S.metric Ω L ρ T hd
  have hPt := isEquivariantPointwisePerturbation_pinnedPerturbation_add hT hG.isAdapted.admissible hG.pairingHypotheses
  set N := S.pinnedPerturbation n 1 lam + Xp with hN
  have hBg : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation N) := hBgf _ hPt
  have hU : tube ρ ∩ T.coveringMap ⁻¹' univ = tube ρ := by simp
  obtain ⟨-, hpX, -, hcc⟩ := hYc univ isOpen_univ
  simp only [hU] at hpX hcc
  have hzc : S.metric.IsSmoothConfigurationOn univ z := ((Fact.out (p := LocalNotionsUnivIffAndRestrict)) S.metric firstRepCouplings z z).1.2 hG.isPerturbedSolution.1
  obtain ⟨hpcsm, hpcpt, -, -, -, hpcvN⟩ := hcc z hzc
  have hpceq : IsDeckEquivariantField L ρ screwMotionLift (T.pullbackConfig z) := fun x hx => ⟨(hpcpt x hx).1, (hpcpt x hx).2.1⟩
  have hsm : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube ρ) := by
    have h := (Fact.out : CoverCoordinateDeckProperties).1
    exact ⟨(isOpen_tube_and_convex ρ).1, h.contDiffOn.mono (subset_univ _), fun x _ => h.isInvertible x (mem_univ _)⟩
  have hE := ((Fact.out : DeformationOperatorDeckEquivariance) L ρ branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation N) hBg).2
  have hun : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) := hM.isEquivariantFiniteDefectSolution.unitary_mem
  have hUp := (Fact.out : PlaneLiftCompatibility) zU hM.isEquivariantFiniteDefectSolution.contDiff
  have hzUeq : IsDeckEquivariantField L ρ (typeIsotropy y) (pullback zU) := (hUp.2.2.1 (typeIsotropy y)).1 hM.isEquivariantFiniteDefectSolution.isThreefoldEquivariant L ρ
  have hzUsm : ContDiffOn ℝ ∞ (pullback zU) (tube ρ) := hUp.1.contDiffOn
  have hGs : IsDeckGaugeIntertwiner L ρ screwMotionLift (typeIsotropy y) (fun x => star (H x)) :=
    ((hE (typeIsotropy y) hun (pullback zU) hzUsm hzUeq).2.2.2.2.2.2.2.2 screwMotionLift hh0 H hG.isRealization.isDeckGaugeIntertwiner).2.1
  have hc'eq : IsDeckEquivariantField L ρ (typeIsotropy y) c' := ((hE screwMotionLift hh0 (T.pullbackConfig z) hpcsm hpceq).2.2.2.2.2.2.2.2 (typeIsotropy y) hun _ hGs).1
  have hop := fun (c : RealFourSpace → FieldSpace) (hc : ContDiffOn ℝ ∞ c (tube ρ)) =>
    (Fact.out : DeformationOperatorCalculus).2 branchedCoverMetric.orthonormalFrame (tube ρ) (T.pullbackPerturbation N) c hsm hBg.contDiffOn_rhs hc hBg.map_groupAction
  have hga := fun (c : RealFourSpace → FieldSpace) (hc : ContDiffOn ℝ ∞ c (tube ρ)) => (hop c hc).2.2.2.2.2 _ hGs.isSmoothUnitaryOn
  have hc'sm : ContDiffOn ℝ ∞ c' (tube ρ) := (hga _ hpcsm).1
  refine ⟨hc'sm, hc'eq, hG.fieldGaugeTransform_eq_pullback, hBg, fun w hw => ?_⟩
  have hwu : B.configCocycle.IsSmoothSectionOn univ w := (isSmoothSectionOn_univ_iff _ _).2 hw
  obtain ⟨hpXsm, hpXpt⟩ := hpX w hwu
  have hpXeq : IsDeckEquivariantField L ρ screwMotionLift (T.pullbackField w) := fun x hx => ⟨(hpXpt x hx).1, (hpXpt x hx).2.1⟩
  refine ⟨hpXsm, hpXeq, fun ρ₂ hρ₂ => ?_, ?_⟩
  · have hcf := isContinuous_norm_sq_of_isSmoothSection hKV.1 hw
    have hcont : Continuous (𝒜.globalize fun a y => ‖w a y‖ ^ 2) := hAt.continuous_globalize hcf
    obtain ⟨-, hI⟩ := (Fact.out (p := TubeChartIntegralFormula)) X 𝒜 B S.metric Ω L ρ T hd (𝒜.globalize fun a y => ‖w a y‖ ^ 2) 0 ρ₂ hρ₂
      hcont.continuousOn
    have h1 : L.normalizedIntegral 0 ρ₂ (fun x => ‖T.pullbackField w x‖ ^ 2) = L.normalizedIntegral 0 ρ₂ ((𝒜.globalize fun a y => ‖w a y‖ ^ 2) ∘ T.coveringMap) :=
      normalizedIntegral_congr L fun x _ hx => by
        rw [(hpXpt x (lt_trans hx hρ₂)).2.2.1, Real.norm_eq_abs, sq_abs]; rfl
    rw [h1, ← hI]
    exact setIntegral_le_integral (hMA.integrable_globalize hcf) (ae_of_all _ fun p => by
      show 0 ≤ ‖w _ _‖ ^ 2; positivity)
  intro q
  have hc₁sm : ContDiffOn ℝ ∞ (T.pullbackConfig z + T.pullbackField w) (tube ρ) := hpcsm.add hpXsm
  have hc₁eq : IsDeckEquivariantField L ρ screwMotionLift (T.pullbackConfig z + T.pullbackField w) := fun x hx => by
    simp only [Pi.add_apply]
    refine ⟨?_, ?_⟩
    · rw [(hpceq x hx).1, (hpXeq x hx).1, map_add]
    · rw [(hpceq x hx).2, (hpXeq x hx).2]
  have hdiff : ∀ x ∈ tube ρ, q x = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun u => star (H u)) (T.pullbackConfig z + T.pullbackField w) x - c' x := fun x hx => by
    have h := ((hga _ hpcsm).2.2.1 x hx).2.2 (T.pullbackConfig z + T.pullbackField w)
    simp only [Pi.add_apply, add_sub_cancel_left] at h
    exact h.symm
  have hqsm : ContDiffOn ℝ ∞ q (tube ρ) := ((hga _ hc₁sm).1.sub hc'sm).congr hdiff
  have hD := ((hE screwMotionLift hh0 _ hc₁sm hc₁eq).2.2.2.2.2.2.2.2 (typeIsotropy y) hun _ hGs).1
  have hqeq : IsDeckEquivariantField L ρ (typeIsotropy y) q := fun x hx => by
    have h1 := hdiff (L.screwMotion x) (deck_mem_tube L hx 1 0)
    have h2 := hdiff (L.translation x) (deck_mem_tube L hx 0 1)
    refine ⟨?_, ?_⟩
    · rw [hdiff x hx, h1, (hD x hx).1, (hc'eq x hx).1, map_sub]
    · rw [hdiff x hx, h2, (hD x hx).2, (hc'eq x hx).2]
  have hAA := (Fact.out : FrameChangeActionProperties)
  refine ⟨hqsm, hqeq, fun x hx => (hAA.1 _ 1 (mk_one_one_mem_unitary (hGs.isSmoothUnitaryOn.mem_unitary x hx)) (one_mem _)).2.2.2.1 _, ?_⟩
  intro hch x hx
  obtain ⟨hgf0, hlin0⟩ := hpcvN w N hwu hPt x hx
  have hco : T.chartCoord x ∈ 𝒜.chartTarget (T.chartIndex x) := (𝒜.chart _).map_source (hAt.mem_chart_chartIndex_source _)
  have e1 : balancedGaugeCondition branchedCoverMetric.orthonormalFrame (T.pullbackConfig z) (T.pullbackField w) x = 0 := by
    rw [hgf0]; simp only [TubeCoveringChart.pullbackGaugeAlgebra, (hch _ _ hco).1, map_zero]
  have e2 : periodicLinearizedEquations branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation N) (T.pullbackConfig z) (T.pullbackField w) x = 0 := by
    rw [hlin0]; simp only [TubeCoveringChart.pullbackEquation, (hch _ _ hco).2, map_zero]
  obtain ⟨-, hg, hl, -⟩ := (Fact.out : OperatorsGaugeEquivariant) branchedCoverMetric.orthonormalFrame (tube ρ) (T.pullbackPerturbation N) (T.pullbackConfig z) (T.pullbackField w) (fun _ => 0)
    (fun u => star (H u)) hsm hBg.contDiffOn_rhs hBg.map_groupAction hpcsm hpXsm contDiffOn_const hGs.isSmoothUnitaryOn x hx
  have e3 : balancedGaugeCondition branchedCoverMetric.orthonormalFrame c' q x = 0 := by rw [hg, e1, map_zero]
  have e4 : periodicLinearizedEquations branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation N) c' q x = 0 := by rw [hl, e2, map_zero]
  simp only [deformationOperator, e3, e4]
  rfl
end

end GluedKernelCutoff
end MonopoleEquations
