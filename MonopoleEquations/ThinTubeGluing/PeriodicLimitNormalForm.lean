import MonopoleEquations.ThinTubeGluing.PeriodicLimitEquation
open scoped ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicLimitSolution

theorem exists_periodicNormalForm_radialSliceGauge (hNF : NormalFormExists) {δ₀ : ℝ} {nT : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ nT) {ι : Type} (l : Filter ι)
    (F : TubeFieldFamily ι) (u₀ : ℂ) (hu₀ : u₀ ≠ 0)
    (hP : ∀ᶠ n in l, ‖threeHalvesPow u₀‖ < F.radius n ∧ F.gaugeElement n ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ ContDiffOn ℝ ∞ (F.field n) (tube (F.radius n)) ∧
      IsDeckEquivariantField (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) ∧
      ∀ δ μ, framedDistSeedOrbit (ofCoords u₀ δ μ) (F.field n (ofCoords u₀ δ μ)).snd ≤ δ₀ / 2) :
    ∃ G a : ι → RealFourSpace → GaugeAmbientAlgebra 2 2, ∀ᶠ n in l, IsPeriodicNormalForm (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) (G n) (a n) ∧
      IsRadialSliceGauge (F.radius n) (δ₀ / 2) u₀ (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (G n) (F.field n)) := by
  classical
  have H : ∀ n, ∃ G a : RealFourSpace → GaugeAmbientAlgebra 2 2, (‖threeHalvesPow u₀‖ < F.radius n ∧ F.gaugeElement n ∈ unitary (GaugeAmbientAlgebra 2 2) ∧
      ContDiffOn ℝ ∞ (F.field n) (tube (F.radius n)) ∧ IsDeckEquivariantField (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) ∧
      ∀ δ μ, framedDistSeedOrbit (ofCoords u₀ δ μ) (F.field n (ofCoords u₀ δ μ)).snd ≤ δ₀ / 2) →
      IsPeriodicNormalForm (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) G a ∧ IsRadialSliceGauge (F.radius n) (δ₀ / 2) u₀ (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G (F.field n)) := by
    intro n
    by_cases hn : ‖threeHalvesPow u₀‖ < F.radius n ∧ F.gaugeElement n ∈ unitary (GaugeAmbientAlgebra 2 2) ∧
      ContDiffOn ℝ ∞ (F.field n) (tube (F.radius n)) ∧ IsDeckEquivariantField (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) ∧
      ∀ δ μ, framedDistSeedOrbit (ofCoords u₀ δ μ) (F.field n (ofCoords u₀ δ μ)).snd ≤ δ₀ / 2
    · obtain ⟨G, a, h⟩ := hNF δ₀ nT hT (F.lattice n) (F.radius n) u₀ (F.field n) (F.gaugeElement n) hn.2.1 hu₀ hn.1 hn.2.2.1
        hn.2.2.2.1 hn.2.2.2.2
      exact ⟨G, a, fun _ => h⟩
    · exact ⟨fun _ => 1, fun _ => 1, fun h => absurd h hn⟩
  choose G a hGa using H
  exact ⟨G, a, hP.mono fun n hn => hGa n hn⟩

end PeriodicLimitSolution
open PeriodicLimitSolution

theorem limitInNormalFormExists_holds [Fact NormalFormExists] [Fact UniformBoundInNormalForm] [Fact ShrinkingPeriodLimitFactorsThroughPlane] [Fact ExistsOrbitTubularNeighborhood] [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorCalculus]
    [Fact PlaneLiftCompatibility] : LimitInNormalFormExists := by
  have hC : CoverCoordinateDeckProperties := Fact.out
  have hOp : DeformationOperatorCalculus := Fact.out
  have hPL : ShrinkingPeriodLimitFactorsThroughPlane := Fact.out
  have hGL : GaugeInvarianceProperties := Fact.out
  have hv : BifundamentalDoubletFirstRepIsQuaternionicUnitary := Fact.out
  obtain ⟨δJ, hδJ, hNFJ⟩ := (Fact.out : UniformBoundInNormalForm)
  obtain ⟨δ₀, nT, hδ₀le, hT⟩ := (Fact.out : ExistsOrbitTubularNeighborhood) δJ hδJ
  have hδ₀ : 0 < δ₀ := hT.radius_pos_and_le.1
  refine ⟨δ₀ / 2, by linarith, ?_⟩
  intro ι l F N₀ u₀ hadm hJets hu₀ hnear
  have hbase := hadm.eventually_isTubeBackground_and_solvesOn
  obtain ⟨G, a, hGa⟩ := exists_periodicNormalForm_radialSliceGauge (Fact.out) hT (l : Filter ι) F u₀ hu₀ (by
    filter_upwards [hbase, hnear, hadm.tendsto_radius.eventually_gt_atTop ‖threeHalvesPow u₀‖] with n hn hd hz
    exact ⟨hz, hn.2.1, hn.2.2.2.1, hn.2.2.1, hd⟩)
  have hall : ∀ᶠ n in (l : Filter ι), IsTubeBackground (F.lattice n) (F.radius n) branchedCoverMetric.orthonormalFrame (F.nonlinearity n) ∧ F.gaugeElement n ∈ unitary (GaugeAmbientAlgebra 2 2) ∧
      ContDiffOn ℝ ∞ (F.field n) (tube (F.radius n)) ∧ IsDeckEquivariantField (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) ∧
      IsPeriodicNormalForm (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) (G n) (a n) := by
    filter_upwards [hbase, hGa] with n hn hg
    exact ⟨hn.1, hn.2.1, hn.2.2.2.1, hn.2.2.1, hg.1⟩
  have hub : ∀ J k, UniformContDiffBound (l : Filter ι) (fun _ => tube J) k (F.gaugeTransformedField G) := by
    refine hNFJ ι (l : Filter ι) F.radius (F.gaugeTransformedField G) u₀ hu₀ hadm.tendsto_radius ?_ ?_
    · filter_upwards [hbase, hGa] with n hn hg
      obtain ⟨hbg, -, -, hsol⟩ := hn
      refine ⟨(hOp.2 branchedCoverMetric.orthonormalFrame (tube (F.radius n)) (F.nonlinearity n) (F.field n) hbg.isTransition_screw.isLocalIsometry.source_smoothOn hbg.contDiffOn_rhs hsol.1 hbg.map_groupAction).2.2.2.2.2
        (G n) hg.1.isSmoothUnitaryOn |>.1, hg.2.radial_gauge, fun δ' μ => ⟨(hg.2.mem_normalSlice_and_norm_le δ' μ).1, (hg.2.mem_normalSlice_and_norm_le δ' μ).2.trans (by linarith)⟩⟩
    · intro J d
      obtain ⟨t, ht⟩ := hJets J d
      refine ⟨t, ?_⟩
      filter_upwards [ht, hall, hadm.tendsto_radius.eventually_ge_atTop J] with n hn hn2 hJ
      intro x hx
      have hxρ : x ∈ tube (F.radius n) := tube_mono hJ hx
      obtain ⟨hbg, -, hc, -, hN⟩ := hn2
      have hsmooth : (tubeLocalConfiguration (F.radius n) (F.field n)).IsSmooth := ⟨hbg.isTransition_screw.isLocalIsometry.source_smoothOn,
        (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc, (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc⟩
      have h1 := ((hGL 2 2 MatterSpace bifundamentalDoubletFirstRep firstRepCouplings hv (tubeLocalConfiguration (F.radius n) (F.field n)) (G n) hsmooth hN.isSmoothUnitaryOn).2 x hxρ).2.1 d t
      exact h1.2 (hn x hx)
  have hmesh : Tendsto (fun n => (F.lattice n).mesh) (l : Filter ι) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hadm.eventually_isCloseToModel 0 (ε / 2) 0 (by linarith)] with n hn
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := hC
    have hpos := (hL (F.lattice n)).2.1
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    linarith [hn.mesh_le]
  obtain ⟨z, hzs, hz⟩ := hPL ι FieldSpace l F.lattice F.radius (F.gaugeTransformedField G) hadm.tendsto_radius hmesh
    (by filter_upwards [hall] with n hn x hx; exact ⟨(hn.2.2.2.2.fieldGaugeTransform_periodic x hx).1, (hn.2.2.2.2.fieldGaugeTransform_periodic x hx).2⟩)
    (locallyUniformContDiffBounded_of_uniformContDiffBound hC hub)
  obtain ⟨ga, -, hga⟩ := hPL ι (GaugeAmbientAlgebra 2 2) l F.lattice F.radius a hadm.tendsto_radius hmesh
    (by filter_upwards [hall] with n hn x hx; exact ⟨(hn.2.2.2.2.transition_periodic x hx).1, (hn.2.2.2.2.transition_periodic x hx).2⟩)
    (locallyUniformContDiffBounded_normalFormGauge hC F G a hadm.tendsto_radius hall hub)
  have hpz0 : ∀ δ μ : ℝ, planeComplexCoord (ofCoords 0 δ μ) = 0 := by
    obtain ⟨-, -, -, -, -, -, hpt, -⟩ := hC
    exact fun δ μ => (hpt 0 δ μ).1
  have hconst : ∀ x, ga (planeComplexCoord x) = ga 0 := by
    intro x
    have t1 := tendsto_apply_of_tendstoSmoothLocally hga (tendsto_const_nhds (x := x))
    have t2 := tendsto_apply_of_tendstoSmoothLocally hga (tendsto_const_nhds (x := ofCoords 0 (x 1) (x 3)))
    have hev : ∀ᶠ n in (l : Filter ι), a n x = a n (ofCoords 0 (x 1) (x 3)) := by
      filter_upwards [hall, hadm.tendsto_radius.eventually_gt_atTop (threeHalvesRadius x)] with n hn hxρ
      exact hn.2.2.2.2.transition_eq_ofCoords_zero x hxρ
    have := tendsto_nhds_unique t1 (t2.congr' (hev.mono fun n hn => hn.symm))
    rw [this, hpz0]
  have ha' : TendstoSmoothLocally (l : Filter ι) univ a (fun _ => ga 0) := by
    have e : (fun x => ga (planeComplexCoord x)) = fun _ => ga 0 := funext hconst
    rw [e] at hga
    exact hga
  have hh' : ga 0 ∈ unitary (GaugeAmbientAlgebra 2 2) := by
    have t := tendsto_apply_of_tendstoSmoothLocally ha' (tendsto_const_nhds (x := (0 : RealFourSpace)))
    refine isClosed_unitary.mem_of_tendsto t ?_
    filter_upwards [hall, hadm.tendsto_radius.eventually_gt_atTop (threeHalvesRadius 0)] with n hn h0
    obtain ⟨hbg, hh, hc, hX, hN⟩ := hn
    exact (potentialPart_eqOn_gaugeTransform_pullback hbg hh hc hX hN).1.mem_unitary 0 h0
  exact ⟨z, ga 0, G, a, hzs, hh', isEquivariant_limit hC F G a z (ga 0) hmesh hadm.tendsto_radius hall hz ha',
    eqn_limit_eq_nonlinearity hC hOp (Fact.out) F N₀ G z hadm (hall.mono fun n hn => hn.2.2.2.2.isSmoothUnitaryOn) hzs hz,
    hall.mono fun n hn => hn.2.2.2.2, hz, ha'⟩

instance instFactLimitInNormalFormExists [Fact NormalFormExists] [Fact UniformBoundInNormalForm]
    [Fact ShrinkingPeriodLimitFactorsThroughPlane] [Fact ExistsOrbitTubularNeighborhood] [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorCalculus] [Fact PlaneLiftCompatibility] :
    Fact LimitInNormalFormExists := ⟨limitInNormalFormExists_holds⟩

end MonopoleEquations
