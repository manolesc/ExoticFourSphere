import MonopoleEquations.ThinTubeGluing.KernelSliceGaugeBasic
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions GluedKernelCutoff
namespace KernelSliceGauge

theorem exists_gaugeField_isSlice_of_linearized_zero [Fact SmoothEquivariantSliceCorrection] [Fact RotatingSeedSliceProperties] [Fact FrameChangeActionProperties] [Fact CoverCoordinateDeckProperties] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties]
    [Fact TubeChartPullbackOperatorProperties] [Fact DeformationOperatorCalculus] [Fact OperatorsGaugeEquivariant] [Fact PinnedPerturbationAdmissible] :
    ∃ θX > 0, ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X)
      (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ),
      ∀ R₁ R₂ e y δ R zU θ₀ J' θ lam Xp H c₀ z,
      θ₀ ≤ θX → δ ≤ θ₀ → IsNormalizedModelSolution R₁ R₂ e y δ R zU →
      T.IsGluedSolution n lam Xp θ₀ R J' θ e y zU H c₀ z → ∀ p : 𝒜.LocalFamily FieldSpace, B.configCocycle.IsSmoothSection p →
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, periodicLinearizedEquations (S.metric.frame a) ((S.pinnedPerturbation n 1 lam + Xp) a) (z.toFields a) (p a) x = 0) →
      ∃ ξ' : 𝒜.LocalFamily GaugeAlgebra, B.adjointCocycle.IsSmoothSection ξ' ∧
        (∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone R) a,
          IsSlice (c₀.matterField a x) (p a x - infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) (ξ' a) x).snd ∧
          periodicLinearizedEquations (S.metric.frame a) ((S.pinnedPerturbation n 1 lam + Xp) a) (z.toFields a) (fun u => p a u - infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) (ξ' a) u) x = 0) ∧
        ∀ x ∈ tube (J' + 1), fieldSymmetryAction (1, 1, star (H x)) (T.pullbackField (fun a u => p a u - infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) (ξ' a) u) x) =
          fieldSymmetryAction (1, 1, star (H x)) (T.pullbackField p x) - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun u => star (H u)) (T.pullbackConfig z))
            (fun u => gluedUnitarizer R y zU u (fieldSymmetryAction (1, 1, star (H u)) (T.pullbackField p u))) x := by
  obtain ⟨δX, hδX, KX, -, O, -, hXsm, hball, hslc, heqv⟩ := (Fact.out : SmoothEquivariantSliceCorrection)
  refine ⟨δX, hδX, ?_⟩
  intro δ₀ n hT X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T R₁ R₂ e y δ R zU θ₀ J' θ lam Xp H c₀ z hθ₀ hδ hM hG p hp hlin
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hd : B.HasDiagonalTransitions := hG.isAdapted.admissible.hasDiagonalTransitions
  have hR6 : 6 ≤ R := by have := hM.radius_bounds; linarith
  have hAt : 𝒜.IsAdmissible := atlas_isAdmissible 𝒜
  have hTop := (Fact.out (p := TubeChartRadiusProperties)) X 𝒜 B S.metric Ω L ρ T hd
  have hc₀ : S.metric.IsSmoothConfigurationOn (T.farZone (R - 1)) c₀ := hG.isRealization.seed_on_farZone.isConfigurationOver
  have hz : S.metric.IsSmoothConfiguration z := hG.isPerturbedSolution.1
  obtain ⟨F, hFsm, hF0, hFJ, hF1, ρ', hρ', hFc⟩ := exists_smooth_cutoff_extending_cutoffUpToRadius (R := R) hG.radius_add_one_lt
  have hsmF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (F ∘ T.radius) :=
    (hTop.2.2.2.2.2.2 F ρ' 0 hFsm hρ' (fun t ht => by rw [hF0 t (by linarith), hF0 0 (by linarith)]) hFc).1
  set χ : 𝒜.LocalFamily ℝ := 𝒜.localize (F ∘ T.radius) with hχdef
  have hχsm : ∀ a, ContDiffOn ℝ ∞ (χ a) (𝒜.chartTarget a) := hAt.isSmooth_localize hsmF
  have hOmem : ∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone (R - 1)) a, (c₀.matterField a x, z.matterField a x) ∈ O := by
    intro a x hx
    obtain ⟨r, hr, g, -, hg, hgz⟩ := hG.isRealization.seed_on_farZone.locallyGaugeEquivalent_seed a x hx
    have h1 : bifundamentalDoubletFirstRep.groupAction (g x) (c₀.matterField a x) = firstRepBasePointAtOne := (hgz x (mem_ball_self hr)).2
    have gu := hg.mem_unitary x (mem_ball_self hr)
    have h2 : c₀.matterField a x = bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), star (g x)) firstRepBasePointAtOne := by
      rw [positiveAction_one_one, ← h1, ← ContinuousLinearMap.mul_apply, ← hV.groupAction_mul, Unitary.star_mul_self_of_mem gu,
        hV.groupAction_one, ContinuousLinearMap.one_apply]
    have h3 : ‖z.matterField a x - bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), star (g x)) firstRepBasePointAtOne‖ ≤ δX := by
      rw [← h2]; exact (hG.unitaryGauge a x hx).2.trans hθ₀
    have h4 := (hball _ (mk_one_one_mem_unitary (Unitary.star_mem gu)) _ h3).1
    rw [← h2] at h4
    exact h4
  set ξ' : 𝒜.LocalFamily GaugeAlgebra := fun a x => χ a x • linearUnitarizer (c₀.matterField a x) (z.matterField a x) (p a x).snd with hξ'def
  have hξsm : ∀ a, ContDiffOn ℝ ∞ (ξ' a) (𝒜.chartTarget a) := by
    intro a
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    by_cases hs : R - 1 < T.radius ((𝒜.chart a).symm x)
    · refine ⟨𝒜.chartTargetOver (T.farZone (R - 1)) a, hAt.isOpen_chartImage _ (isOpen_farZone T hd _) a, ⟨hx, hs⟩, ?_⟩
      have hsub : 𝒜.chartTarget a ∩ 𝒜.chartTargetOver (T.farZone (R - 1)) a = 𝒜.chartTargetOver (T.farZone (R - 1)) a :=
        inter_eq_right.2 inter_subset_left
      rw [hsub]
      have hpair : ContDiffOn ℝ ∞ (fun x => ((c₀.matterField a x : MatterSpace), (z.matterField a x : MatterSpace))) (𝒜.chartTargetOver (T.farZone (R - 1)) a) :=
        ContDiffOn.prodMk (hc₀.contDiffOn_matterField a) ((hz.isSmoothSection.1 a).mono inter_subset_left)
      have hX : ContDiffOn ℝ ∞ ((fun q : MatterSpace × MatterSpace => linearUnitarizer q.1 q.2) ∘ fun x => ((c₀.matterField a x : MatterSpace), (z.matterField a x : MatterSpace)))
          (𝒜.chartTargetOver (T.farZone (R - 1)) a) :=
        ContDiffOn.comp (t := O) hXsm hpair (fun x hx => hOmem a x hx)
      have hps : ContDiffOn ℝ ∞ ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace) ∘ p a) (𝒜.chartTargetOver (T.farZone (R - 1)) a) :=
        ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn (hp.1 a)).mono inter_subset_left
      have hall := ((hχsm a).mono (inter_subset_left (s := 𝒜.chartTarget a))).smul (hX.clm_apply hps)
      exact hall
    · refine ⟨𝒜.chartTargetOver {q | T.radius q < R - 1 / 2} a, hAt.isOpen_chartImage _ (isOpen_lt hTop.2.2.1 continuous_const) a,
        ⟨hx, by show T.radius _ < _; linarith⟩, ?_⟩
      refine (contDiffOn_const (c := (0 : GaugeAlgebra))).congr fun u hu => ?_
      have h0 : χ a u = 0 := hF0 _ (le_of_lt hu.2.2)
      show χ a u • _ = 0
      rw [h0, zero_smul]
  have hξsec : B.adjointCocycle.IsSection ξ' := by
    intro a b x hx
    have hχ : χ a x = χ b (𝒜.transition a b x) := hAt.isCompatible_localize _ a b x hx
    show χ a x • _ = InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition a b x).2.2 (χ b (𝒜.transition a b x) • _)
    rw [← hχ, map_smul]
    by_cases h0 : χ a x = 0
    · simp [h0]
    have hs : R - 1 < T.radius ((𝒜.chart a).symm x) := by
      by_contra hn; push Not at hn; exact h0 (hF0 _ (by linarith))
    have hxO : x ∈ 𝒜.chartTargetOver (T.farZone (R - 1)) a := ⟨hAt.overlap_subset a b hx, hs⟩
    congr 1
    have e1 := (hc₀.eq_transition_on_overlap a b x ⟨hx, hxO⟩).2
    have e2 : z.matterField a x = bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b x) (z.matterField b (𝒜.transition a b x)) := hz.isSmoothSection.2 a b x hx
    have e3 : (p a x).snd = bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b x) (p b (𝒜.transition a b x)).snd := by rw [hp.2 a b x hx]; rfl
    rw [e1, e2, e3]
    exact (heqv _ (B.liftedTransition_mem_unitary a b x hx) _ _ _).1
  have hξ : B.adjointCocycle.IsSmoothSection ξ' := ⟨hξsm, hξsec⟩
  refine ⟨ξ', hξ, fun a x hx => ?_, fun x hx => ?_⟩
  · have hxs : R < T.radius ((𝒜.chart a).symm x) := hx.2
    have hxO : x ∈ 𝒜.chartTargetOver (T.farZone (R - 1)) a := ⟨hx.1, show R - 1 < _ by linarith⟩
    have hχ1 : χ a x = 1 := hF1 _ hxs (hTop.2.1 _).1
    have hPt := isEquivariantPointwisePerturbation_pinnedPerturbation_add hT hG.isAdapted.admissible hG.pairingHypotheses
    refine ⟨?_, ?_⟩
    · have h := hslc _ (hOmem a x hxO) (p a x).snd
      have e : (p a x - infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) (ξ' a) x).snd =
          (p a x).snd - bifundamentalDoubletFirstRep.infinitesimalAction (ξ' a x) (z.matterField a x) := by
        rw [WithLp.sub_snd]; rfl
      rw [e]
      have e2 : ξ' a x = linearUnitarizer (c₀.matterField a x) (z.matterField a x) (p a x).snd := by
        show χ a x • _ = _; rw [hχ1, one_smul]
      rw [e2]; exact h
    · rw [linearizedEquations_sub_infinitesimalGaugeAction hPt hG.isPerturbedSolution hp hξ a hx.1]; exact hlin a x hx.1
  · have hxρ : x ∈ tube ρ := lt_trans hx hG.radius_add_one_lt
    obtain ⟨-, -, -, -, hYf, -⟩ := (Fact.out (p := TubeChartPullbackOperatorProperties)) X 𝒜 B S.metric Ω L ρ T hd
    obtain ⟨-, -, hpL, hcc⟩ := hYf univ isOpen_univ
    have hU : tube ρ ∩ T.coveringMap ⁻¹' univ = tube ρ := by simp
    simp only [hU] at hpL hcc
    have hzc : S.metric.IsSmoothConfigurationOn univ z := ((Fact.out (p := LocalNotionsUnivIffAndRestrict)) S.metric firstRepCouplings z z).1.2 hz
    obtain ⟨hpcsm, -, -, -, hinf, -⟩ := hcc z hzc
    have hξu : B.adjointCocycle.IsSmoothSectionOn univ ξ' := (isSmoothSectionOn_univ_iff _ _).2 hξ
    have hpLsm := (hpL ξ' hξu).1
    have hinfx := (hinf ξ' hξu).2 hxρ
    have hsm : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube ρ) := by
      have h := (Fact.out : CoverCoordinateDeckProperties).1
      exact ⟨(isOpen_tube_and_convex ρ).1, h.contDiffOn.mono (subset_univ _), fun x _ => h.isInvertible x (mem_univ _)⟩
    have hHu : IsSmoothUnitaryOn H (tube ρ) := hG.isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn
    have hHs := isSmoothUnitaryOn_star hHu
    obtain ⟨hGI, -⟩ := (Fact.out : OperatorsGaugeEquivariant) branchedCoverMetric.orthonormalFrame (tube ρ) (fun _ _ => 0) (T.pullbackConfig z) (T.pullbackConfig z) (T.pullbackGaugeAlgebra ξ')
      (fun u => star (H u)) hsm contDiffOn_const (fun _ _ _ _ _ => by simp) hpcsm hpcsm hpLsm hHs x hxρ
    have hpt : ∀ u ∈ tube (J' + 1), InfinitesimalGaugeAlgebra.adjointAction (star (H u)) (T.pullbackGaugeAlgebra ξ' u) =
        gluedUnitarizer R y zU u (fieldSymmetryAction (1, 1, star (H u)) (T.pullbackField p u)) := by
      intro u hu
      have huρ : u ∈ tube ρ := lt_trans hu hG.radius_add_one_lt
      have hk := lift_self_mem_unitary T hd huρ
      have hHu' : H u ∈ unitary (GaugeAmbientAlgebra 2 2) := hHu.mem_unitary u huρ
      have hk' := mk_one_one_mem_unitary (Unitary.star_mem hHu')
      have hmem : T.coveringMap u ∈ (𝒜.chart (T.chartIndex u)).source := hAt.mem_chart_chartIndex_source _
      have hsu : χ (T.chartIndex u) (T.chartCoord u) = cutoffUpToRadius R (threeHalvesRadius u) := by
        show F (T.radius ((𝒜.chart (T.chartIndex u)).symm (𝒜.chart (T.chartIndex u) (T.coveringMap u)))) = _
        rw [(𝒜.chart _).left_inv hmem, hTop.1 u huρ, hFJ _ hu]
      show InfinitesimalGaugeAlgebra.adjointAction (star (H u)) (InfinitesimalGaugeAlgebra.adjointAction (T.chosenLift u u).2.2 (χ (T.chartIndex u) (T.chartCoord u) • linearUnitarizer (c₀.matterField (T.chartIndex u) (T.chartCoord u))
          (z.matterField (T.chartIndex u) (T.chartCoord u)) (p (T.chartIndex u) (T.chartCoord u)).snd)) =
        cutoffUpToRadius R (threeHalvesRadius u) • linearUnitarizer (bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord u)) firstRepBasePointAtOne) (pullback zU u).snd (fieldSymmetryAction (1, 1, star (H u)) (T.pullbackField p u)).snd
      rw [hsu, map_smul, map_smul]
      by_cases h0 : cutoffUpToRadius R (threeHalvesRadius u) = 0
      · simp [h0]
      have hs : R - 1 < threeHalvesRadius u := by
        by_contra hn; push Not at hn; exact h0 (cutoffUpToRadius_eq_zero (by linarith))
      congr 1
      rw [← (heqv _ hk _ _ _).1, show InfinitesimalGaugeAlgebra.adjointAction (star (H u)) = InfinitesimalGaugeAlgebra.adjointAction ((1 : ℍ), (1 : ℍ), star (H u)).2.2 from rfl,
        ← (heqv _ hk' _ _ _).1]
      have eΦ : bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), star (H u)) (bifundamentalDoubletFirstRep.positiveAction (T.chosenLift u u) (z.matterField (T.chartIndex u) (T.chartCoord u))) =
          (pullback zU u).snd := by
        rw [← hG.fieldGaugeTransform_eq_pullback u hu, positiveAction_one_one]; rfl
      have eΨ : bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), star (H u)) (bifundamentalDoubletFirstRep.positiveAction (T.chosenLift u u) (c₀.matterField (T.chartIndex u) (T.chartCoord u))) =
          bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord u)) firstRepBasePointAtOne := by
        have h2 : bifundamentalDoubletFirstRep.positiveAction (T.chosenLift u u) (c₀.matterField (T.chartIndex u) (T.chartCoord u)) = (T.pullbackConfig c₀ u).snd := rfl
        rw [h2, hG.isRealization.pullbackConfig_eq u huρ hs, positiveAction_one_one]
        show bifundamentalDoubletFirstRep.groupAction (star (H u)) (bifundamentalDoubletFirstRep.groupAction (H u) (toBranchedFrame y hyperbolicProductSeed (planeComplexCoord u)).snd) = _
        rw [← ContinuousLinearMap.mul_apply, ← hV.groupAction_mul, Unitary.star_mul_self_of_mem hHu',
          hV.groupAction_one, ContinuousLinearMap.one_apply, snd_seedField_eq_groupAction_seed]
      rw [eΦ, eΨ]; rfl
    have hsplit : T.pullbackField (fun a u => p a u - infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) (ξ' a) u) x =
        T.pullbackField p x - T.pullbackField (fun a => infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) (ξ' a)) x := by
      simp only [TubeCoveringChart.pullbackField, map_sub]
    rw [hsplit, map_sub, hinfx, ← hGI]
    congr 1
    refine infinitesimalGaugeAction_congr _ _ ?_
    filter_upwards [(isOpen_tube_and_convex (J' + 1)).1.mem_nhds hx] with u hu
    exact hpt u hu

end KernelSliceGauge
end MonopoleEquations
