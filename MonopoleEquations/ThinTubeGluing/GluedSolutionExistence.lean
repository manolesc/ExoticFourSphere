import MonopoleEquations.ThinTubeGluing.TubeGaugeTransform
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions LocalGluingCongr

theorem gluedSolutionExists [Fact TubeChartPushforwardExists] [Fact TubeChartPullbackOperatorProperties] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact SeedCompatibleOnTube] [Fact SeedAndUnitaryGaugeReduction]
    [Fact LocalUnitaryGaugeExistsUnique] [Fact PinnedPerturbationAdmissible] [Fact RotatingSeedProperties] [Fact DeformationOperatorDeckEquivariance] [Fact DeformationOperatorCalculus] [Fact PlaneLiftCompatibility] [Fact RightHandSideProperties] [Fact SmoothEquivariantSliceCorrection]
    [Fact RotatingSeedSliceProperties] [Fact OrthonormalFrameIsTubeBackground] [Fact CoverCoordinateDeckProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FrameChangeActionProperties] [Fact LocalNotionsUnivIffAndRestrict] : GluedSolutionExists := by
  intro δ₀ n hT X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T lam Xp θ₀ R₁ e y δ R θ ρ₁ zU Z w H c₀ J θ' hy hstd hδ hθ'
    hmesh hR hJ hρ hlam hfar hpe hcut hpush hrea
  have hy' := hy
  have hdiag : B.HasDiagonalTransitions := hstd.admissible.hasDiagonalTransitions
  have hRρ : R ≤ ρ₁ := hcut.radius_le
  have hHu : IsSmoothUnitaryOn H (tube ρ) := hrea.isDeckGaugeIntertwiner.isSmoothUnitaryOn
  have hZs := (Fact.out : PlaneLiftCompatibility) Z hcut.contDiff
  obtain ⟨hc'sm, hc'sol⟩ := solvesOn_tube_fieldGaugeTransform_pullback (L := L) hpush.radii_bounds.1 hpush.perturbation_admissible hcut.contDiff hcut.solves_perturbed hHu
  have hops := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hdiag
  have hYu : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) := by
    obtain ⟨_, _, _, _, hU⟩ := (Fact.out : RotatingSeedSliceProperties); exact (hU y hy).2.1
  have hc'eq : IsDeckEquivariantField L ρ screwMotionLift (fieldGaugeTransform branchedCoverMetric.orthonormalFrame H (pullback Z)) := by
    obtain ⟨-, hev⟩ := (Fact.out : DeformationOperatorDeckEquivariance) L ρ branchedCoverMetric.orthonormalFrame 0 ((Fact.out : OrthonormalFrameIsTubeBackground) L ρ)
    obtain ⟨-, -, -, -, -, -, -, -, hlast⟩ :=
      hev (typeIsotropy y) hYu (pullback Z) hZs.1.contDiffOn ((hZs.2.2.1 (typeIsotropy y)).1 hcut.isThreefoldEquivariant L ρ)
    exact (hlast screwMotionLift hops.1 H hrea.isDeckGaugeIntertwiner).1
  have hpushF := (Fact.out : TubeChartPushforwardExists) X 𝒜 B S.metric Ω L ρ T hdiag
  obtain ⟨c₁, hc₁cfg, hc₁pc⟩ := hpushF.1 _ hc'sm hc'eq
  have htop := (Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hdiag
  have hsc : Continuous T.radius := htop.2.2.1
  have himg : {p | T.radius p < ρ} = T.coveringMap '' tube ρ := htop.2.2.2.1 ρ le_rfl
  have hYo : IsOpen (T.coveringMap '' tube ρ) := himg ▸ isOpen_lt hsc continuous_const
  have hout : ∀ r, IsOpen (T.farZone r) := fun r => isOpen_lt continuous_const hsc
  have hsψ : ∀ x ∈ tube ρ, T.radius (T.coveringMap x) = threeHalvesRadius x := htop.1
  have houtm : T.farZone (ρ₁ + 1) ⊆ T.farZone (R - 1) := fun p hp => by
    show R - 1 < T.radius p; have : ρ₁ + 1 < T.radius p := hp; linarith
  have hc₀Y' : S.metric.IsSmoothConfigurationOn (T.farZone (ρ₁ + 1)) c₀ := isSmoothConfigurationOn_mono hrea.seed_on_farZone.isConfigurationOver houtm
  have hcov : T.coveringMap '' tube ρ ∪ T.farZone (ρ₁ + 1) = univ := by
    refine eq_univ_of_forall fun p => ?_
    by_cases hp : T.radius p < ρ
    · left; rw [← himg]; exact hp
    · right; show ρ₁ + 1 < T.radius p; have := not_lt.1 hp; linarith
  have hagree : ∀ a, ∀ y ∈ 𝒜.chartTargetOver (T.coveringMap '' tube ρ ∩ T.farZone (ρ₁ + 1)) a, c₁.potential a y = c₀.potential a y ∧ c₁.matterField a y = c₀.matterField a y := by
    have hY''o : IsOpen (T.coveringMap '' tube ρ ∩ T.farZone (ρ₁ + 1)) := hYo.inter (hout _)
    obtain ⟨-, -, -, hc⟩ := hops.2.2.2.2.1 _ hY''o
    obtain ⟨-, -, -, hcc, -⟩ := hc c₀ (isSmoothConfigurationOn_mono hc₀Y' inter_subset_right)
    obtain ⟨-, -, hinj⟩ := hcc c₁ (isSmoothConfigurationOn_mono hc₁cfg inter_subset_left)
    intro a y hy'
    refine hinj (fun x hx => ?_) a y (chartTargetOver_mono (Ω := T.coveringMap '' tube ρ ∩ T.farZone (ρ₁ + 1) ∩ T.coveringMap '' tube ρ) (fun p hp => ⟨hp, hp.1⟩) a hy')
    have hxs : ρ₁ + 1 < threeHalvesRadius x := by rw [← hsψ x hx.1]; exact hx.2.2
    rw [hc₁pc hx.1, hrea.pullbackConfig_eq x hx.1 (by linarith)]
    apply fieldGaugeTransform_congr_of_apply_eq
    exact hcut.eq_seed_of_far _ (le_of_lt hxs)
  obtain ⟨z, hzcfg, hzY, hzY'⟩ := hpushF.2.1 _ _ c₁ c₀ hYo (hout _) hcov hc₁cfg hc₀Y' hagree
  have hzpc : EqOn (T.pullbackConfig z) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame H (pullback Z)) (tube ρ) := by
    intro x hx
    have hm := chartCoord_mem_chartTargetOver T (Y := T.coveringMap '' tube ρ) ⟨x, hx, rfl⟩
    rw [pullbackConfig_congr T (hzY _ _ hm).1 (hzY _ _ hm).2]
    exact hc₁pc hx
  have hseed := (Fact.out : SeedCompatibleOnTube) δ₀ n hT X 𝒜 B S Ω L ρ T hstd.admissible hstd.locallyConstant_and_cutoff_eq_zero
  have hpNx : ∀ x ∈ tube ρ, T.pullbackPerturbation (S.pinnedPerturbation n 1 lam + Xp) x = rhsFromZetaFrame (fibreCutoffPolynomial e + w) x := by
    intro x hx
    have h1 : S.pinnedPerturbation n 1 lam + Xp = (1 : ℝ) • S.pinnedPerturbation n 1 lam + Xp := by rw [one_smul]
    rw [h1, hops.2.2.1, one_smul, Pi.add_apply, hseed.2.2.1 lam x hx (hlam x hx), hpush.pullback_eq x hx, zero_add]
  have hPt : IsEquivariantPointwisePerturbation B (fun _ => S.pinnedPerturbation n 1 lam + Xp) := by
    have h := ((Fact.out : PinnedPerturbationAdmissible) δ₀ n hT X 𝒜 B (fun _ => S) Ω (fun _ => 1) (fun _ => lam)
      ⟨isSmoothFamily_const S.metric, hstd.admissible.contMDiff_conformalFactor.comp contMDiff_snd, hstd.admissible.contMDiff_cutoff.comp contMDiff_snd, hstd.admissible.contMDiff_depth.comp contMDiff_snd⟩
      (fun _ => hstd.admissible) contDiff_const (hfar.contMDiff_and_mem_of_ne_one.1.comp contMDiff_snd) (fun _ _ hp => hfar.contMDiff_and_mem_of_ne_one.2 _ hp)).1
    exact isEquivariantPointwisePerturbation_add h hfar.admissible_perturbation
  have hsolC := hops.2.2.2.2.2 z _ hPt hzcfg
  have hfarz : ∀ a, ∀ y ∈ 𝒜.chartTargetOver (T.farZone (ρ₁ + 1)) a, z.toFields a =ᶠ[𝓝 y] c₀.toFields a := fun a y hy => by
    filter_upwards [(isOpen_chartTargetOver (hout _) a).mem_nhds hy] with y' hy'
    obtain ⟨h1, h2⟩ := hzY' a y' hy'
    simp only [Configuration.toFields, h1, h2]
  have hθ₀ : ∀ a, ∀ y ∈ 𝒜.chartTargetOver (T.farZone (R - 1)) a, 0 ≤ θ₀ := fun a y hy => by
    have h1 : ‖quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) y‖ + ‖(S.metric.frame a).connectionFormJKPart y‖ ≤ θ₀ * lam ((𝒜.chart a).symm y) :=
      (hfar.error_le_mul_weight a y hy).1
    have h2 := (hfar.cutoff_eq_one_and_one_le _ hy.2).2
    have h3 : 0 ≤ ‖quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) y‖ + ‖(S.metric.frame a).connectionFormJKPart y‖ := by positivity
    by_contra hneg
    have : θ₀ * lam ((𝒜.chart a).symm y) < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) (by linarith)
    linarith
  have hspec := (Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hdiag
  have htube : ∀ a, ∀ y ∈ 𝒜.chartTargetOver (T.farZone (R - 1)) a, y ∉ 𝒜.chartTargetOver (T.farZone (ρ₁ + 1)) a →
      ‖z.toFields a y - c₀.toFields a y‖ < δ ∧ IsSlice (c₀.matterField a y) (z.matterField a y - c₀.matterField a y) := by
    intro a y hy hyo
    have hsy : T.radius ((𝒜.chart a).symm y) < ρ := by
      have : ¬ (ρ₁ + 1 < T.radius ((𝒜.chart a).symm y)) := fun h => hyo ⟨hy.1, h⟩
      linarith [not_lt.1 this]
    have hmem : (𝒜.chart a).symm y ∈ T.coveringMap '' tube ρ := by rw [← himg]; exact hsy
    obtain ⟨x, hx, hxe⟩ := hmem
    have hsrc : T.coveringMap x ∈ (𝒜.chart a).source := by rw [hxe]; exact (𝒜.chart a).map_target hy.1
    have hyx : 𝒜.chart a (T.coveringMap x) = y := by rw [hxe]; exact (𝒜.chart a).right_inv hy.1
    have hxs : R - 1 < threeHalvesRadius x := by rw [← hsψ x hx, hxe]; exact hy.2
    have hψY : T.coveringMap x ∈ T.farZone (R - 1) := by show R - 1 < T.radius (T.coveringMap x); rw [hsψ x hx]; exact hxs
    obtain ⟨k, W, hlift, hxW⟩ := hspec.1 a x ⟨hx, hsrc⟩
    obtain ⟨-, hW⟩ := hspec.2 a W k hlift
    obtain ⟨hpcF, hpXF, -⟩ := hW x hxW (T.farZone (R - 1)) (hout _) hψY
    have hKu : k x ∈ unitary (SpinGaugeMonoid 2 2) := hlift.transition.mem_unitary x hxW
    obtain ⟨-, -, -, hcY⟩ := hops.2.2.2.2.1 _ (hout (R - 1))
    obtain ⟨-, -, -, hcc, -⟩ := hcY c₀ hrea.seed_on_farZone.isConfigurationOver
    have hzcY : S.metric.IsSmoothConfigurationOn (T.farZone (R - 1)) z :=
      isSmoothConfigurationOn_mono (((@Fact.out LocalNotionsUnivIffAndRestrict _) S.metric firstRepCouplings z z).1.2 hzcfg) (subset_univ _)
    obtain ⟨hsm, hEq, -⟩ := hcc z hzcY
    have hX := hpXF _ hsm
    rw [hEq ⟨hx, hψY⟩, hyx, Pi.sub_apply, hzpc hx, hrea.pullbackConfig_eq x hx hxs] at hX
    have hpc0 := hpcF c₀ hrea.seed_on_farZone.isConfigurationOver
    rw [hyx] at hpc0
    obtain ⟨hlt, k', hk', φ, hφ, hQ, hPQ⟩ := fieldGaugeTransform_near_seed_and_exists_slice hy' hcut hHu hx (by linarith)
    have hfd : z.toFields a y - c₀.toFields a y = (z.toFields - c₀.toFields) a y := rfl
    refine ⟨?_, ?_⟩
    · rw [hfd, ← ((Fact.out : FrameChangeActionProperties).1 _ _ hKu hKu).2.2.2.1, ← hX]; exact hlt
    · obtain ⟨_, _, _, _, _, _, _, _, _, hxcov⟩ := (Fact.out : SmoothEquivariantSliceCorrection)
      refine ((hxcov (k x) hKu (c₀.matterField a y) 0 (z.matterField a y - c₀.matterField a y)).2).1 ?_
      have e1 : bifundamentalDoubletFirstRep.positiveAction (k x) (c₀.matterField a y) = bifundamentalDoubletFirstRep.positiveAction k' firstRepBasePointAtOne := by
        rw [← hQ, ← hrea.pullbackConfig_eq x hx hxs, hpc0]; rfl
      have e2 : bifundamentalDoubletFirstRep.positiveAction (k x) (z.matterField a y - c₀.matterField a y) = bifundamentalDoubletFirstRep.positiveAction k' φ := by
        rw [← hPQ, hX]
        show _ = bifundamentalDoubletFirstRep.positiveAction (k x) ((z.toFields a y - c₀.toFields a y).snd)
        rw [WithLp.sub_snd]; rfl
      rw [e1, e2]
      exact ((hxcov k' hk' firstRepBasePointAtOne 0 φ).2).2 hφ
  refine ⟨z, ⟨hstd, hfar, hrea, by linarith, ?_, ?_, ?_, ?_, ?_⟩, hzpc, ?_⟩
  · refine isCloseToModel_of_eq_of_radius_lt hθ' hmesh hJ fun x hx => ?_
    have hxρ : x ∈ tube ρ := by show threeHalvesRadius x < ρ; linarith [show threeHalvesRadius x < ρ₁ from hx]
    rw [hpNx x hxρ]
    funext v
    have hw : w (threeHalvesPow (planeComplexCoord x)) (toZetaFrame x v) = 0 := hcut.perturbation_admissible.eq_zero_of_outside_annulus _ _ (Or.inl (le_of_lt hx))
    simp only [rhsFromZetaFrame, Pi.add_apply, hw, add_zero]
  · refine hsolC.1.2 fun a y hy => ?_
    by_cases hyo : y ∈ 𝒜.chartTargetOver (T.farZone (ρ₁ + 1)) a
    · rw [fieldEquations_congr _ (hfarz a y hyo), (hzY' a y hyo).2, Pi.add_apply, Pi.add_apply, Pi.add_apply,
        hpush.eq_zero_of_ten_le_norm_or_radius_not_mem_Ioo a y hy _ (Or.inr (Or.inr (le_of_lt hyo.2))), add_zero]
      exact fieldEquations_eq_pinnedPerturbation_of_seedEquivalent hT S (hout _) lam hstd.admissible.contMDiff_conformalFactor hstd.admissible.contMDiff_cutoff hfar.contMDiff_and_mem_of_ne_one.1 c₀ hrea.seed_on_farZone
        (fun p hp => (hfar.cutoff_eq_one_and_one_le p hp).1) a y (chartTargetOver_mono houtm a hyo)
    · have hsy : T.radius ((𝒜.chart a).symm y) < ρ := by
        have : ¬ (ρ₁ + 1 < T.radius ((𝒜.chart a).symm y)) := fun h => hyo ⟨hy, h⟩
        linarith [not_lt.1 this]
      have hmem : (𝒜.chart a).symm y ∈ T.coveringMap '' tube ρ := by rw [← himg]; exact hsy
      obtain ⟨x, hx, hxe⟩ := hmem
      have hsrc : T.coveringMap x ∈ (𝒜.chart a).source := by rw [hxe]; exact (𝒜.chart a).map_target hy
      have hyx : 𝒜.chart a (T.coveringMap x) = y := by rw [hxe]; exact (𝒜.chart a).right_inv hy
      have key := hsolC.2.2 x hx ?_ a hsrc
      · rwa [hyx] at key
      · rw [fieldEquations_congr _ (hzpc.eventuallyEq_of_mem ((isOpen_tube ρ).mem_nhds hx)), hc'sol.2 x hx, hpNx x hx,
          hzpc hx]
  · intro a y hy
    by_cases hyo : y ∈ 𝒜.chartTargetOver (T.farZone (ρ₁ + 1)) a
    · rw [(hzY' a y hyo).2, sub_self, norm_zero]
      exact ⟨fun ξ => inner_zero_right _, hθ₀ a y hy⟩
    · obtain ⟨h1, h2⟩ := htube a y hy hyo
      refine ⟨h2, ?_⟩
      have hsq := WithLp.prod_norm_sq_eq_of_L2 (z.toFields a y - c₀.toFields a y)
      have hs : (z.toFields a y - c₀.toFields a y).snd = z.matterField a y - c₀.matterField a y := by rw [WithLp.sub_snd]; rfl
      rw [hs] at hsq
      have hle : ‖z.matterField a y - c₀.matterField a y‖ ≤ ‖z.toFields a y - c₀.toFields a y‖ := by
        nlinarith [norm_nonneg (z.matterField a y - c₀.matterField a y), norm_nonneg (z.toFields a y - c₀.toFields a y),
          sq_nonneg ‖(z.toFields a y - c₀.toFields a y).fst‖]
      linarith
  · intro a y hy
    by_cases hyo : y ∈ 𝒜.chartTargetOver (T.farZone (ρ₁ + 1)) a
    · have h := hzY' a y hyo
      simp only [Configuration.toFields, h.1, h.2, sub_self, norm_zero]
      exact hθ₀ a y hy
    · exact le_of_lt (lt_of_lt_of_le (htube a y hy hyo).1 hδ)
  · intro x hx
    have hxρ : x ∈ tube ρ := by show threeHalvesRadius x < ρ; linarith [show threeHalvesRadius x < J + 1 from hx]
    rw [fieldGaugeTransform_congr_of_apply_eq _ _ (hzpc hxρ)]
    exact fieldGaugeTransform_star_eq_pullback_of_mem_tube hcut.eq_model_of_le_radius hJ (by linarith) hHu hZs.1 x hx
  · intro a x hx
    rw [(hzY' a x hx).2]
    obtain ⟨r, hr, g₀, -, hun, hg⟩ := hrea.seed_on_farZone.locallyGaugeEquivalent_seed a x (chartTargetOver_mono houtm a hx)
    have h2 : bifundamentalDoubletFirstRep.groupAction (g₀ x) (c₀.matterField a x) = firstRepBasePointAtOne := (hg x (mem_ball_self hr)).2
    rw [← (hT.distSeedOrbit_invariant (c₀.matterField a x)).1 _ (hun.mem_unitary x (mem_ball_self hr)), h2]
    exact differential_firstRepBasePointAtOne_eq_zero hT

instance instFactZeroGluing
    [Fact TubeChartPushforwardExists] [Fact TubeChartPullbackOperatorProperties] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact SeedCompatibleOnTube] [Fact SeedAndUnitaryGaugeReduction]
    [Fact LocalUnitaryGaugeExistsUnique] [Fact PinnedPerturbationAdmissible] [Fact RotatingSeedProperties] [Fact DeformationOperatorDeckEquivariance] [Fact DeformationOperatorCalculus] [Fact PlaneLiftCompatibility] [Fact RightHandSideProperties] [Fact SmoothEquivariantSliceCorrection]
    [Fact RotatingSeedSliceProperties] [Fact OrthonormalFrameIsTubeBackground] [Fact CoverCoordinateDeckProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FrameChangeActionProperties] [Fact LocalNotionsUnivIffAndRestrict] : Fact GluedSolutionExists :=
  ⟨gluedSolutionExists⟩

end MonopoleEquations
