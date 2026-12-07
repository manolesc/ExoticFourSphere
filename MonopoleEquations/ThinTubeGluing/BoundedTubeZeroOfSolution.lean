import MonopoleEquations.ThinTubeGluing.SolutionCount
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

namespace BoundedTubeZeroOfSolution

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart S.metric Ω L ρ)

theorem isEquivariantPointwisePerturbation_add {N N' : ℝ → 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)} (h : IsEquivariantPointwisePerturbation B N)
    (h' : IsEquivariantPointwisePerturbation B N') : IsEquivariantPointwisePerturbation B (fun s => N s + N' s) := by
  refine ⟨⟨fun a => ?_, fun t a b x hx v => ?_⟩, fun t a x hx g hg v => ?_⟩
  · exact (h.isSmoothFibreMapFamily.contDiffOn a).add (h'.isSmoothFibreMapFamily.contDiffOn a)
  · simp only [Pi.add_apply, map_add, h.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v, h'.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v]
  · simp only [Pi.add_apply, h.apply_groupAction_eq t a x hx g hg v, h'.apply_groupAction_eq t a x hx g hg v, FibreAlgebra.actOnEquation, WithLp.add_fst,
      WithLp.add_snd, map_add, ← WithLp.toLp_add, Prod.mk_add_mk]

theorem isEquivariantPointwisePerturbation_pinnedPerturbation [Fact PinnedPerturbationAdmissible] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) (hok : S.Admissible Ω) {lam : X → ℝ}
    (hsm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ lam) (hΩ : ∀ p, lam p ≠ 1 → p ∈ Ω) :
    IsEquivariantPointwisePerturbation B (fun _ => S.pinnedPerturbation n 1 lam) := by
  refine ((Fact.out : PinnedPerturbationAdmissible) δ₀ n hT X 𝒜 B (fun _ => S) Ω (fun _ => 1) (fun _ => lam) ?_ (fun _ => hok)
    contDiff_const (hsm.comp contMDiff_snd) (fun _ p hp => hΩ p hp)).1
  refine ⟨fun a => ?_, hok.contMDiff_conformalFactor.comp contMDiff_snd, hok.contMDiff_cutoff.comp contMDiff_snd, hok.contMDiff_depth.comp contMDiff_snd⟩
  exact (S.metric.frameGeometry.frame_isSmoothOn a).contDiffOn.comp contDiff_snd.contDiffOn (fun z hz => hz.2)

theorem pullbackPerturbation_pinned_add_eq_rhsFromZetaFrame [Fact TubeChartPullbackOperatorProperties] [Fact SeedCompatibleOnTube] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) (hstd : T.IsAdapted)
    {lam : X → ℝ} (hone : ∀ x ∈ tube ρ, lam (T.coveringMap x) = 1) {R₁ R₂ : ℝ} {Nz : ℂ → MatterSpace → EquationSpace}
    {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} (hP : T.IsPushforward R₁ R₂ Nz Xp) :
    ∀ x ∈ tube ρ, T.pullbackPerturbation (S.pinnedPerturbation n 1 lam + Xp) x = rhsFromZetaFrame Nz x := by
  intro x hx
  have hops := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hstd.admissible.hasDiagonalTransitions
  have hseed := (Fact.out : SeedCompatibleOnTube) δ₀ n hT X 𝒜 B S Ω L ρ T hstd.admissible hstd.locallyConstant_and_cutoff_eq_zero
  have h3 := hops.2.2.1 (S.pinnedPerturbation n 1 lam) Xp 1
  rw [one_smul] at h3
  rw [h3]
  simp only [Pi.add_apply, hseed.2.2.1 lam x hx (hone x hx), hP.pullback_eq x hx, one_smul, zero_add]

theorem threeHalvesRadius_complexEmbedding [Fact CoverCoordinateDeckProperties] (u : ℂ) : threeHalvesRadius (complexEmbedding u) = ‖u‖ ^ (3 / 2 : ℝ) := by
  have hc := (Fact.out : CoverCoordinateDeckProperties)
  have h1 : complexEmbedding u = ofCoords u 0 0 := (hc.2.2.2.2.2.2.2.1 u).symm
  rw [(hc.2.2.2.2.2.1 (complexEmbedding u)).1, h1, (hc.2.2.2.2.2.2.1 u 0 0).1]

theorem continuous_complexEmbedding [Fact CoverCoordinateDeckProperties] : Continuous complexEmbedding := by
  have hc := (Fact.out : CoverCoordinateDeckProperties)
  have h1 : complexEmbedding = fun u => ofCoords u 0 0 := funext fun u => (hc.2.2.2.2.2.2.2.1 u).symm
  rw [h1]
  have h2 : Continuous fun p : ℂ × ℝ × ℝ => ofCoords p.1 p.2.1 p.2.2 := hc.2.2.2.2.2.2.2.2.2.1.continuous
  exact h2.comp (continuous_id.prodMk (continuous_const (y := ((0 : ℝ), (0 : ℝ)))))

theorem normalizedIntegral_defectDensity_le_add_sq_dist [Fact NormalizedIntegralProperties] [Fact RightHandSideProperties] [Fact CoverCoordinateDeckProperties] (L : DeckLattice) (ρ : ℝ) (c : RealFourSpace → FieldSpace)
    (hc : ContinuousOn c (tube ρ)) (hdf : ContinuousOn (frameDefectDensity branchedCoverMetric.orthonormalFrame c) (tube ρ)) :
    ∀ ρ' < ρ, L.normalizedIntegral 5 ρ' (frameDefectDensity branchedCoverMetric.orthonormalFrame c) ≤ L.normalizedIntegral 5 ρ' (fun x => frameDefectDensity branchedCoverMetric.orthonormalFrame c x + framedDistSeedOrbit x (c x).snd ^ 2) := by
  intro ρ' hρ'
  have hcv := (Fact.out : CoverCoordinateDeckProperties)
  have hq := (Fact.out : RightHandSideProperties)
  obtain ⟨g, hgdef⟩ : ∃ g : RealFourSpace → ℝ, g = fun x => min 1 (max 0 (threeHalvesRadius x - 4)) * framedDistSeedOrbit x (c x).snd ^ 2 := ⟨_, rfl⟩
  have hgx : ∀ x, g x = min 1 (max 0 (threeHalvesRadius x - 4)) * framedDistSeedOrbit x (c x).snd ^ 2 := fun x => by rw [hgdef]
  have hsRc : Continuous threeHalvesRadius := hcv.2.2.2.1
  have hg0 : ∀ x ∈ tube ρ, 0 ≤ g x := fun x _ => by
    rw [hgx]; exact mul_nonneg (le_min zero_le_one (le_max_left _ _)) (sq_nonneg _)
  have hgc : ContinuousOn g (tube ρ) := by
    intro x hx
    by_cases hs : threeHalvesRadius x < 4
    · have hev : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt hsRc continuous_const).mem_nhds hs] with y hy
        have hy' : threeHalvesRadius y < 4 := hy
        rw [hgx, max_eq_left (by linarith), min_eq_right zero_le_one, zero_mul]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · push Not at hs
      have hpz : planeComplexCoord x ≠ 0 := by
        intro h0'
        have := (hcv.2.2.2.2.2.1 x).1
        rw [h0', norm_zero, Real.zero_rpow (by norm_num)] at this
        linarith
      have hopen : IsOpen {p : RealFourSpace × MatterSpace | planeComplexCoord p.1 ≠ 0} :=
        isOpen_ne_fun (hcv.2.2.2.2.2.2.2.2.1.continuous.comp continuous_fst) continuous_const
      have hdSat : ContinuousAt (fun p : RealFourSpace × MatterSpace => framedDistSeedOrbit p.1 p.2) (x, (c x).snd) :=
        (hq.2.2.2.2.2.2.1).continuousAt (hopen.mem_nhds hpz)
      have hin : ContinuousWithinAt (fun y => (y, (c y).snd)) (tube ρ) x :=
        continuousWithinAt_id.prodMk ((WithLp.continuous_snd _ _ _).continuousAt.comp_continuousWithinAt (hc x hx))
      have h1' : ContinuousWithinAt ((fun p : RealFourSpace × MatterSpace => framedDistSeedOrbit p.1 p.2) ∘ (fun y => (y, (c y).snd))) (tube ρ) x :=
        ContinuousAt.comp_continuousWithinAt hdSat hin
      have h1 : ContinuousWithinAt (fun y => framedDistSeedOrbit y (c y).snd) (tube ρ) x := h1'
      have h2 : ContinuousWithinAt (fun y => min 1 (max 0 (threeHalvesRadius y - 4))) (tube ρ) x :=
        ((continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))).comp
          hsRc).continuousWithinAt
      rw [hgdef]
      exact h2.mul (h1.pow 2)
  have hPB := (Fact.out : NormalizedIntegralProperties) L ρ g hgc hg0 5 ρ' hρ'
  have hlin := hPB.2.2.2.2.1 (frameDefectDensity branchedCoverMetric.orthonormalFrame c) 1 hdf
  have hmeas : MeasurableSet (L.fundamentalCell ∩ {x | (5 : ℝ) ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ'}) :=
    (hcv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L).2.2.2.2.2.2.2.2.1 |>.inter
      ((measurableSet_le measurable_const hsRc.measurable).inter (measurableSet_lt hsRc.measurable measurable_const))
  have hcongr : L.normalizedIntegral 5 ρ' (fun x => frameDefectDensity branchedCoverMetric.orthonormalFrame c x + framedDistSeedOrbit x (c x).snd ^ 2) =
      L.normalizedIntegral 5 ρ' (fun x => 1 * g x + frameDefectDensity branchedCoverMetric.orthonormalFrame c x) := by
    unfold DeckLattice.normalizedIntegral
    congr 1
    refine setIntegral_congr_fun hmeas ?_
    intro x hx
    have h5 : (5 : ℝ) ≤ threeHalvesRadius x := hx.2.1
    simp only
    rw [hgx, max_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  rw [hcongr, hlin]
  linarith [hPB.1]

end

theorem solutionsAreBoundedTubeZeros [Fact FarZerosNearSeedOrbit] [Fact WindingClassProperties] [Fact TubeChartPullbackOperatorProperties] [Fact SeedCompatibleOnTube] [Fact TubeChartRadiusProperties] [Fact PinnedPerturbationAdmissible]
    [Fact NormalizedIntegralProperties] [Fact RightHandSideProperties] [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorCalculus] [Fact LocalNotionsUnivIffAndRestrict] : SolutionsAreBoundedTubeZeros := by
  intro δ₀ n hT
  obtain ⟨δ₃, hδ₃, KR, hKR, hCR⟩ := (Fact.out : WindingClassProperties)
  refine ⟨δ₃, hδ₃, KR, hKR, ?_⟩
  intro K δ₂ δc hδ₂ hδc hδcK
  obtain ⟨RF, θF, hθF, hFN⟩ := (Fact.out : FarZerosNearSeedOrbit) (max K 2) δc hδc
  refine ⟨max 7 (RF + 1), le_trans (by norm_num) (le_max_left _ _), θF, hθF, ?_⟩
  intro R₁ hR₁ X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T lam δ θ₀ θ hδ hθ hRθ hE R₁' R₂ Nz Xp hP hZ hX
  have hR7 : 7 ≤ R₁ := le_trans (le_max_left _ _) hR₁
  have hRF : RF + 1 ≤ R₁ := le_trans (le_max_right _ _) hR₁
  have hstd := hE.isAdapted
  have hpN := pullbackPerturbation_pinned_add_eq_rhsFromZetaFrame T hT hstd hE.weight_comp_coveringMap_eq_one hP
  refine ⟨hpN, ?_⟩
  intro c hc hsol
  have hops := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hstd.admissible.hasDiagonalTransitions
  have hseed := (Fact.out : SeedCompatibleOnTube) δ₀ n hT X 𝒜 B S Ω L ρ T hstd.admissible hstd.locallyConstant_and_cutoff_eq_zero
  have htop := (Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hstd.admissible.hasDiagonalTransitions
  have hcv := (Fact.out : CoverCoordinateDeckProperties)
  have hptN : IsEquivariantPointwisePerturbation B (fun _ => S.pinnedPerturbation n 1 lam + Xp) :=
    isEquivariantPointwisePerturbation_add (isEquivariantPointwisePerturbation_pinnedPerturbation hT hstd.admissible hE.contMDiff_weight_and_support_subset.1 hE.contMDiff_weight_and_support_subset.2) hP.isEquivariantPointwise
  have hapr := hE.apriori_bounds_of_isPerturbedSolution Xp hX c hc hsol
  have hcfg : S.metric.IsSmoothConfiguration c := hc.1
  have hcov : S.metric.IsSmoothConfigurationOn univ c := by
    have hOA := @Fact.out LocalNotionsUnivIffAndRestrict _
    exact (hOA S.metric (fun _ => 0) c c).1.mpr hcfg
  have h5c := (hops.2.2.2.2.1 univ isOpen_univ).2.2.2 c hcov
  have hU : ∀ x ∈ tube ρ, x ∈ tube ρ ∩ T.coveringMap ⁻¹' univ := fun x hx => ⟨hx, trivial⟩
  have hsmc : ContDiffOn ℝ ∞ (T.pullbackConfig c) (tube ρ) := by
    have := h5c.1
    simpa using this
  have hsol4 : SolvesOn branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation (S.pinnedPerturbation n 1 lam + Xp)) (tube ρ) (T.pullbackConfig c) :=
    (hops.2.2.2.2.2 c _ hptN hcfg).2.1 hsol
  have hsolq : SolvesOn branchedCoverMetric.orthonormalFrame (rhsFromZetaFrame Nz) (tube ρ) (T.pullbackConfig c) :=
    ⟨hsol4.1, fun x hx => by rw [← hpN x hx]; exact hsol4.2 x hx⟩
  have heqx : IsDeckEquivariantField L ρ screwMotionLift (T.pullbackConfig c) := fun x hx => ⟨(h5c.2.1 x (hU x hx)).1, (h5c.2.1 x (hU x hx)).2.1⟩
  have hbd : ∀ x ∈ tube ρ, ‖(T.pullbackConfig c x).snd‖ ≤ K := by
    intro x hx
    rw [(h5c.2.1 x (hU x hx)).2.2.1]
    exact hapr.1 _ _ ((𝒜.chart _).map_source (𝒜.exists_mem_chart_source (T.coveringMap x)).choose_spec)
  have hdfS : ∀ ρ' < ρ, L.normalizedIntegral 5 ρ' (fun x => frameDefectDensity branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) x + framedDistSeedOrbit x (T.pullbackConfig c x).snd ^ 2) ≤ K := by
    intro ρ' h
    have h1 := (hapr.2.2 ρ' h).2
    have e : (4 : ℝ) + 1 = 5 := by norm_num
    rw [e] at h1
    exact h1
  have hnear' : ∀ x ∈ tube ρ, R₁ - 1 ≤ threeHalvesRadius x → framedDistSeedOrbit x (T.pullbackConfig c x).snd < δc := by
    intro x hx hxR
    by_cases h : threeHalvesRadius x + 1 < ρ
    · exact hFN L ρ R₁' R₂ 5 Nz (T.pullbackConfig c) screwMotionLift hops.1 hP.radii_bounds.1 (by norm_num) hP.perturbation_admissible
        (fun z v j hj => (hZ z v j hj).trans (le_max_right _ _)) (hE.theta_pos_mesh_le_and_radius_bounds.2.1.trans hθ) hsolq heqx
        (fun x hx => (hbd x hx).trans (le_max_left _ _)) (fun ρ' h => (hdfS ρ' h).trans (le_max_left _ _))
        x (by linarith) (by linarith) h
    · push Not at h
      have hs : T.radius (T.coveringMap x) = threeHalvesRadius x := htop.1 x hx
      have hτ : 0 ≤ S.depth (T.coveringMap x) := (hE.depth_nonneg_of_near_end_and_radius_gt (T.coveringMap x)).1 (by rw [hs]; linarith)
      have hsrc : T.coveringMap x ∈ (𝒜.chart (𝒜.chartIndex (T.coveringMap x))).source := (𝒜.exists_mem_chart_source (T.coveringMap x)).choose_spec
      have e1 := ((hseed.2.2.2 x hx (by linarith) (𝒜.chartIndex (T.coveringMap x)) hsrc).2.2 c hcfg).2
      rw [e1]
      have h2 := hapr.2.1 (𝒜.chartIndex (T.coveringMap x)) (𝒜.chart (𝒜.chartIndex (T.coveringMap x)) (T.coveringMap x))
        ⟨(𝒜.chart _).map_source hsrc, by
          show (𝒜.chart _).symm (𝒜.chart _ (T.coveringMap x)) ∈ {p | 0 ≤ S.depth p}
          rw [(𝒜.chart _).left_inv hsrc]; exact hτ⟩
      linarith
  have hnearG : S.IsNearSeedOrbit c {p | R₁ - 1 ≤ T.radius p} δc := by
    intro a y hy
    obtain ⟨hyU, hyO⟩ := hy
    have hyO' : R₁ - 1 ≤ T.radius ((𝒜.chart a).symm y) := hyO
    by_cases hs : T.radius ((𝒜.chart a).symm y) < ρ - 2
    · have hmem : (𝒜.chart a).symm y ∈ {p | T.radius p < ρ - 2} := hs
      rw [htop.2.2.2.1 (ρ - 2) (by linarith)] at hmem
      obtain ⟨x, hx2, hxe⟩ := hmem
      have hx2' : threeHalvesRadius x < ρ - 2 := hx2
      have hx : x ∈ tube ρ := show threeHalvesRadius x < ρ by linarith
      have hs' : T.radius (T.coveringMap x) = threeHalvesRadius x := htop.1 x hx
      have hsx : R₁ - 1 ≤ threeHalvesRadius x := by rw [← hs', hxe]; exact hyO'
      have hsrc : T.coveringMap x ∈ (𝒜.chart a).source := by rw [hxe]; exact (𝒜.chart a).map_target hyU
      have e1 := ((hseed.2.2.2 x hx (by linarith) a hsrc).2.2 c hcfg).2
      have hy' : 𝒜.chart a (T.coveringMap x) = y := by rw [hxe]; exact (𝒜.chart a).right_inv hyU
      rw [hy'] at e1
      rw [← e1]
      exact hnear' x hx hsx
    · push Not at hs
      have hτ : 0 ≤ S.depth ((𝒜.chart a).symm y) := (hE.depth_nonneg_of_near_end_and_radius_gt _).1 hs
      have h2 := hapr.2.1 a y ⟨hyU, hτ⟩
      linarith
  have hdfc : ContinuousOn (frameDefectDensity branchedCoverMetric.orthonormalFrame (T.pullbackConfig c)) (tube ρ) := by
    have hOp := (Fact.out : DeformationOperatorCalculus)
    have hbg := hops.2.1 _ hptN
    have hfr : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube ρ) := ⟨(hcv.2.2.2.2.2.2.2.2.2.2.1 ρ).1, hcv.1.contDiffOn.mono (subset_univ _),
      fun x _ => hcv.1.isInvertible x trivial⟩
    exact ((hOp.2 branchedCoverMetric.orthonormalFrame (tube ρ) _ (T.pullbackConfig c) hfr hbg.contDiffOn_rhs hsmc
      (fun x hx g hg v => hbg.map_groupAction x hx g hg v)).2.2.1).continuousOn
  have hdf : ∀ ρ' < ρ, L.normalizedIntegral 5 ρ' (frameDefectDensity branchedCoverMetric.orthonormalFrame (T.pullbackConfig c)) ≤ K := fun ρ' h =>
    (normalizedIntegral_defectDensity_le_add_sq_dist L ρ (T.pullbackConfig c) hsmc.continuousOn hdfc ρ' h).trans (hdfS ρ' h)
  refine ⟨hnearG, fun hcls => ?_⟩
  have hclsR : HasWindingClass 1 (R₁ ^ (2 / 3 : ℝ)) δ₂ (fun u => (T.pullbackConfig c (complexEmbedding u)).snd) := by
    have hδ₂p : 0 < δ₂ := by
      have h1 : 0 < δ₂ / KR := hδc.trans_le hδcK
      exact (div_pos_iff_of_pos_right (by linarith)).mp h1
    have hRρ : R₁ ≤ ρ - 1 := by linarith [hE.theta_pos_mesh_le_and_radius_bounds.2.2.1]
    have hRp : (0 : ℝ) < R₁ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hRle : R₁ ^ (2 / 3 : ℝ) ≤ (ρ - 1) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by linarith) hRρ (by norm_num)
    have key : ∀ t : ℝ, 0 ≤ t → (t ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = t := fun t ht => by
      rw [← Real.rpow_mul ht]; norm_num
    have hann : ∀ u : ℂ, R₁ ^ (2 / 3 : ℝ) ≤ ‖u‖ → ‖u‖ ≤ (ρ - 1) ^ (2 / 3 : ℝ) →
        R₁ ≤ threeHalvesRadius (complexEmbedding u) ∧ threeHalvesRadius (complexEmbedding u) ≤ ρ - 1 := by
      intro u h1 h2
      rw [threeHalvesRadius_complexEmbedding]
      constructor
      · calc R₁ = (R₁ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := (key R₁ (by linarith)).symm
          _ ≤ ‖u‖ ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hRp.le h1 (by norm_num)
      · calc ‖u‖ ^ (3 / 2 : ℝ) ≤ ((ρ - 1) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (norm_nonneg _) h2 (by norm_num)
          _ = ρ - 1 := key _ (by linarith)
    have hmapT : ∀ u ∈ {u : ℂ | R₁ ^ (2 / 3 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ (ρ - 1) ^ (2 / 3 : ℝ)}, complexEmbedding u ∈ tube ρ :=
      fun u hu => show threeHalvesRadius (complexEmbedding u) < ρ by linarith [(hann u hu.1 hu.2).2]
    have hcont : ContinuousOn (fun u => (T.pullbackConfig c (complexEmbedding u)).snd)
        {u : ℂ | R₁ ^ (2 / 3 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ (ρ - 1) ^ (2 / 3 : ℝ)} :=
      (WithLp.continuous_snd _ _ _).comp_continuousOn (hsmc.continuousOn.comp continuous_complexEmbedding.continuousOn hmapT)
    have hdS : ∀ u : ℂ, R₁ ^ (2 / 3 : ℝ) ≤ ‖u‖ → ‖u‖ ≤ (ρ - 1) ^ (2 / 3 : ℝ) →
        framedDistSeedOrbit (complexEmbedding u) ((T.pullbackConfig c (complexEmbedding u)).snd) < δ₂ / KR := by
      intro u h1 h2
      have := hann u h1 h2
      exact (hnear' (complexEmbedding u) (hmapT u ⟨h1, h2⟩) (by linarith)).trans_le hδcK
    exact ((hCR δ₂ hδ₂p hδ₂ _ _ 1 _ hRp hRle (Or.inl rfl) hcont hdS).1).mpr hcls
  exact
    { isTubeBackground := hops.2.1 _ hptN
      mem_unitary := hops.1
      isDeckEquivariantField := heqx
      solvesOn := hsol4
      norm_spinor_le := hbd
      normalizedIntegral_sq_fieldStrength_le := fun ρ' h => (hapr.2.2 ρ' h).1
      normalizedIntegral_defectDensity_le := hdf
      framedDistSeedOrbit_le_of_le_radius := fun x hx h => (hnear' x hx (by linarith)).le
      hasWindingClass := hclsR }

end BoundedTubeZeroOfSolution

theorem solutionsAreBoundedTubeZeros [Fact FarZerosNearSeedOrbit] [Fact WindingClassProperties] [Fact TubeChartPullbackOperatorProperties] [Fact SeedCompatibleOnTube] [Fact TubeChartRadiusProperties] [Fact PinnedPerturbationAdmissible]
    [Fact NormalizedIntegralProperties] [Fact RightHandSideProperties] [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorCalculus] [Fact LocalNotionsUnivIffAndRestrict] : SolutionsAreBoundedTubeZeros :=
  BoundedTubeZeroOfSolution.solutionsAreBoundedTubeZeros

instance instFactSolutionsAreBoundedTubeZeros
    [Fact FarZerosNearSeedOrbit] [Fact WindingClassProperties] [Fact TubeChartPullbackOperatorProperties] [Fact SeedCompatibleOnTube] [Fact TubeChartRadiusProperties] [Fact PinnedPerturbationAdmissible]
    [Fact NormalizedIntegralProperties] [Fact RightHandSideProperties] [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorCalculus] [Fact LocalNotionsUnivIffAndRestrict] : Fact SolutionsAreBoundedTubeZeros :=
  ⟨solutionsAreBoundedTubeZeros⟩

end MonopoleEquations
