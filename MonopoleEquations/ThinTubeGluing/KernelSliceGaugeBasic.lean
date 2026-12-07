import MonopoleEquations.ThinTubeGluing.GluedKernelCutoff
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions GluedKernelCutoff
namespace KernelSliceGauge

theorem exists_smooth_cutoff_extending_cutoffUpToRadius {R J ρ : ℝ} (hJ : J + 1 < ρ) : ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
    (∀ t ≤ R - 1 / 2, F t = 0) ∧ (∀ t < J + 1, F t = cutoffUpToRadius R t) ∧ (∀ t, R < t → t ≤ ρ → F t = 1) ∧
    ∃ ρ' < ρ, ∀ t ≥ ρ', F t = F ρ' := by
  by_cases h : R < ρ
  · exact ⟨cutoffUpToRadius R, contDiff_cutoffUpToRadius R, fun t ht => cutoffUpToRadius_eq_zero ht, fun t _ => rfl, fun t ht _ => cutoffUpToRadius_eq_one ht.le, R, h,
      fun t ht => by rw [cutoffUpToRadius_eq_one ht, cutoffUpToRadius_eq_one le_rfl]⟩
  · push Not at h
    have hd : 0 < (J + 1 + ρ) / 2 - (J + 1) := by linarith
    refine ⟨fun t => cutoffUpToRadius R t * Real.smoothTransition (((J + 1 + ρ) / 2 - t) / ((J + 1 + ρ) / 2 - (J + 1))),
      ?_, ?_, ?_, ?_, (J + 1 + ρ) / 2, by linarith, ?_⟩
    · exact (contDiff_cutoffUpToRadius R).mul (Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub contDiff_id).div_const _))
    · intro t ht; simp [cutoffUpToRadius_eq_zero ht]
    · intro t ht
      have : 1 ≤ ((J + 1 + ρ) / 2 - t) / ((J + 1 + ρ) / 2 - (J + 1)) := by
        rw [le_div_iff₀ hd]; linarith
      simp [Real.smoothTransition.one_of_one_le this]
    · intro t h1 h2; linarith
    · intro t ht
      have h0 : ∀ s ≥ (J + 1 + ρ) / 2,
          Real.smoothTransition (((J + 1 + ρ) / 2 - s) / ((J + 1 + ρ) / 2 - (J + 1))) = 0 := fun s hs =>
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
      simp only [h0 t ht, h0 _ le_rfl, mul_zero]

theorem infinitesimalGaugeAction_congr (e : Frame) (c : RealFourSpace → FieldSpace) {ξ ξ' : RealFourSpace → GaugeAlgebra} {x : RealFourSpace} (h : ξ =ᶠ[𝓝 x] ξ') :
    infinitesimalGaugeAction e c ξ x = infinitesimalGaugeAction e c ξ' x := by
  simp only [infinitesimalGaugeAction, QuaternionicRepresentation.infinitesimalGaugeAction, covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

local instance instStarModuleRealQuaternion : StarModule ℝ ℍ := ⟨fun c q => by ext <;> simp⟩

theorem isSmoothUnitaryOn_star {U : Set RealFourSpace} {H : RealFourSpace → GaugeAmbientAlgebra 2 2} (hH : IsSmoothUnitaryOn H U) : IsSmoothUnitaryOn (fun u => star (H u)) U :=
  ⟨(starL' ℝ : GaugeAmbientAlgebra 2 2 ≃L[ℝ] GaugeAmbientAlgebra 2 2).contDiff.comp_contDiffOn hH.contDiffOn, fun x hx => Unitary.star_mem (hH.mem_unitary x hx)⟩

theorem mk_one_one_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ((1 : ℍ), (1 : ℍ), g) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff] at hg ⊢
  refine ⟨?_, ?_⟩ <;> ext <;> simp [hg.1, hg.2]

theorem snd_seedField_eq_groupAction_seed (y : Fin 4 → ℝ) (u : ℂ) : (toBranchedFrame y hyperbolicProductSeed u).snd = bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y u) firstRepBasePointAtOne := by
  simp [toBranchedFrame, toBranchedFrameVariation, fieldSymmetryAction_snd, hyperbolicProductSeed]
  rfl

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

theorem atlas_isAdmissible (𝒜 : FiniteAtlas X) : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold inferInstance) 𝒜

theorem lift_self_mem_unitary [Fact TubeChartPullbackViaAnyLift] (T : TubeCoveringChart S.metric Ω L ρ) (hd : B.HasDiagonalTransitions) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    T.chosenLift x x ∈ unitary (SpinGaugeMonoid 2 2) := by
  have hmem : T.coveringMap x ∈ (𝒜.chart (T.chartIndex x)).source := (atlas_isAdmissible 𝒜).mem_chart_chartIndex_source _
  have hex : ∃ k W, T.DiagonalLift (T.chartIndex x) W k ∧ x ∈ W :=
    ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hd).1 _ x ⟨hx, hmem⟩
  unfold TubeCoveringChart.chosenLift
  rw [dif_pos hex]
  obtain ⟨W, hW, hxW⟩ := hex.choose_spec
  exact hW.transition.mem_unitary x hxW

theorem isOpen_farZone [Fact TubeChartRadiusProperties] (T : TubeCoveringChart S.metric Ω L ρ) (hd : B.HasDiagonalTransitions) (r : ℝ) : IsOpen (T.farZone r) :=
  isOpen_lt continuous_const ((Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hd).2.2.1

end
