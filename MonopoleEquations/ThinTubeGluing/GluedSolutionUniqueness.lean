import MonopoleEquations.ThinTubeGluing.DeckInvariantNormMesh
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeModelComparison

set_option maxHeartbeats 1600000 in
theorem gluedSolutionUnique_of_facts [Fact UniqueUpToGaugeOnTube] [Fact SliceComponentSmallNearAxis] [Fact FarZoneL2Estimate] [Fact ExistsBalancedSliceProjection] [Fact IrreducibleNearSeed] [Fact PinnedPerturbationAdmissible] [Fact TubeChartPullbackViaAnyLift]
    [Fact TubeChartRadiusProperties] [Fact TubeChartIntegralFormula] [Fact TubeChartPullbackOperatorProperties] [Fact TubeChartPushforwardExists] [Fact RotatingSeedSliceProperties] [Fact SmoothEquivariantSliceCorrection] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance]
    [Fact NormalizedIntegralProperties] [Fact EquivariantJetBoxComparison] [Fact CoverCoordinateDeckProperties] [Fact FlatPointwiseJetBound] [Fact LocalJetEstimates]
    [Fact RightHandSideProperties] [Fact OperatorsGaugeEquivariant] [Fact RotatingSeedProperties] : GluedSolutionUnique := by
  intro δ₀ n hT
  obtain ⟨θA, hθA, KA, hKA, hfar⟩ := (Fact.out : FarZoneL2Estimate) δ₀ n hT
  obtain ⟨δ₂, hδ₂, hUC⟩ := (Fact.out : UniqueUpToGaugeOnTube)
  set θ₀ := min θA (min (δ₂ / 2) (δ₀ / 2)) with hθ₀
  have hθ₀p : 0 < θ₀ := lt_min hθA (lt_min (by linarith) (by linarith [hT.radius_pos_and_le.1]))
  refine ⟨θ₀, hθ₀p, ?_⟩
  intro R₁ R₂ e y δ R zU hδ hM
  have hMod : IsModelData y (2 * θ₀) R zU (rhsFromZetaFrame (fibreCutoffPolynomial e)) := isModelData_of_isNormalizedModelSolution hM (by linarith)
  have hδU : 2 * θ₀ ≤ δ₂ := by
    have h1 := min_le_right θA (min (δ₂ / 2) (δ₀ / 2))
    have h2 := min_le_left (δ₂ / 2) (δ₀ / 2)
    linarith
  obtain ⟨ε, hε, CU, hCU, hU⟩ := hUC (2 * θ₀) hδU y R zU (rhsFromZetaFrame (fibreCutoffPolynomial e)) hMod
  obtain ⟨D, hD0, hD⟩ := exists_abs_deriv_smoothCutoff_le R
  obtain ⟨Vm, hVm0, hnIgen⟩ := exists_normalizedIntegral_le_mixedIntegralJetNormSq R
  obtain ⟨Cs, hCs0, hCs⟩ := exists_sq_norm_le_mixedIntegralJetNormSq R
  have hK2 : 0 ≤ (1 + KA * D ^ 2) * Vm := mul_nonneg (by nlinarith [sq_nonneg D]) hVm0
  obtain ⟨JS, hJS, θS, hθS, hSlc⟩ := (Fact.out : SliceComponentSmallNearAxis) R₁ R₂ e y δ R zU hM ε
    (6 * ((1 + KA * D ^ 2) * Vm) + 1) hε
  have hmpos : 0 < min (min ε θS) (min (θS ^ 2 / (Cs + 1)) (1 / 10)) :=
    lt_min (lt_min hε hθS) (lt_min (by positivity) (by norm_num))
  obtain ⟨θ, hθ, hθm, hθ1, hθVm⟩ := exists_small_pos_sq_mul_le hmpos (measureReal_nonneg (μ := volume) (s := box 1 (R + 3)))
  have hθε : θ ≤ ε := hθm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hθS' : θ ≤ θS := hθm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθ10 : θ ≤ 1 / 10 := hθm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hθV : 19 * θ ^ 2 * volume.real (box 1 (R + 3)) ≤ ε :=
    hθVm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hθV' : 19 * θ ^ 2 * volume.real (box 1 (R + 3)) ≤ θS ^ 2 / (Cs + 1) :=
    hθVm.trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨JS, θ, hθ, ?_⟩
  intro J' hJ' X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T hconn lam Xp H c₀ z hG c hc hcu hcj
  have hok := hG.isAdapted.admissible
  have hd : B.HasDiagonalTransitions := hok.hasDiagonalTransitions
  have hNpt : IsEquivariantPointwisePerturbation B (fun _ => S.pinnedPerturbation n 1 lam + Xp) :=
    isEquivariantPointwisePerturbation_add (isEquivariantPointwisePerturbation_structurePerturbation hT S Ω lam hok hG.pairingHypotheses.contMDiff_and_mem_of_ne_one.1 hG.pairingHypotheses.contMDiff_and_mem_of_ne_one.2) hG.pairingHypotheses.admissible_perturbation
  obtain ⟨hzs, hBg⟩ := solvesOn_pullback_and_isTubeBackground T hd hNpt hG.isPerturbedSolution
  obtain ⟨hcs, -⟩ := solvesOn_pullback_and_isTubeBackground T hd hNpt hc
  have hh0 : screwMotionLift ∈ unitary (GaugeAmbientAlgebra 2 2) := ((Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hd).1
  obtain ⟨δ₁, -, KU, -, hUA⟩ := (Fact.out : RotatingSeedSliceProperties)
  have hhY : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) := (hUA y hM.type_mem_typical).2.1
  have hHs := isDeckGaugeIntertwiner_star hBg hhY hh0 hG.isRealization.isDeckGaugeIntertwiner
  obtain ⟨hccs, hcce⟩ := solvesOn_fieldGaugeTransform_and_isDeckEquivariantField hBg hh0 hhY hHs hzs (contDiffOn_pullbackConfig_and_isDeckEquivariantField T hd hG.isPerturbedSolution.1).2
  obtain ⟨hws, hwe⟩ := solvesOn_fieldGaugeTransform_and_isDeckEquivariantField hBg hh0 hhY hHs hcs (contDiffOn_pullbackConfig_and_isDeckEquivariantField T hd hc.1).2
  set N := T.pullbackPerturbation (S.pinnedPerturbation n 1 lam + Xp) with hN
  set cc := fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig z) with hcc
  set v := fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig c) - cc with hv
  have hJ1 := hG.radius_add_one_lt
  have hRef : IsExactZeroNearModel y (2 * θ₀) R ε zU (rhsFromZetaFrame (fibreCutoffPolynomial e)) L ρ branchedCoverMetric.orthonormalFrame N cc := by
    refine ⟨hBg, orthonormalFrame_isSmoothOn_tube ρ, by linarith, isCloseToModel_mono hG.isCloseToModel hθε (by linarith), hccs, hcce,
      jetLe_sub_of_eqOn (isOpen_tube (J' + 1)) hG.fieldGaugeTransform_eq_pullback (box_subset_tube_of_lt (by linarith)) 12 hε.le, ?_⟩
    intro x h1 h2
    have hcore : ∀ x ∈ tube (J' + 1), cc x = pullback zU x := hG.fieldGaugeTransform_eq_pullback
    rw [hcore x (show threeHalvesRadius x < J' + 1 by linarith)]
    exact isUnitarizable_mono (hM.isUnitaryGauge_far x (by linarith)).1 (by linarith [min_le_left θA (min (δ₂ / 2) (δ₀ / 2))])
  have hccv : cc + v = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig c) := by rw [hv]; abel
  have hPP : IsUnitaryPerturbedZero y (2 * θ₀) R L ρ branchedCoverMetric.orthonormalFrame N cc v := by
    refine ⟨hccv ▸ hws, isDeckEquivariantField_sub hwe hcce, fun x h1 h2 => ?_⟩
    rw [hccv]
    exact unitaryGauge_pullbackConfig_of_isUnitaryGaugeOver T hd hM.type_mem_typical hG.isRealization.seed_on_farZone.isConfigurationOver hc.1 hcu (by linarith) hG.isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn hG.isRealization.pullbackConfig_eq
      (show threeHalvesRadius x < ρ by linarith) (by linarith)
  have hvE : EqOn v (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig c) - pullback zU) (tube (J' + 1)) := by
    intro x hx
    have hcore : ∀ x ∈ tube (J' + 1), cc x = pullback zU x := hG.fieldGaugeTransform_eq_pullback
    simp only [hv, Pi.sub_apply, hcore x hx]
  have hvb : ∀ x, threeHalvesRadius x ≤ J' → ∀ j, iteratedFDeriv ℝ j v x =
      iteratedFDeriv ℝ j (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig c) - pullback zU) x :=
    fun x hx j => iteratedFDeriv_congr_of_eqOn (isOpen_tube (J' + 1)) hvE (show threeHalvesRadius x < J' + 1 by linarith) j
  have hvs : ContDiffOn ℝ ∞ v (tube ρ) := hws.1.sub hccs.1
  have hmix : DeckPeriodicTubeSolutions.mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ≤ ε := by
    refine (mixedIntegralJetNormSq_le_of_norm_iteratedFDeriv_le (isCompact_box 1 (R + 3)).measure_lt_top
      (fun x hx => hvs.contDiffAt ((isOpen_tube ρ).mem_nhds (show threeHalvesRadius x < ρ by linarith [hx.2.2]))) ?_).trans
      (by nlinarith [hθV])
    intro x hx j hj
    rw [hvb x (by linarith [hx.2.2]) j]
    exact hcj x (box_mono (by norm_num) (by linarith) hx) j hj
  have hjv : JetNormLeOn (annularBox 4 (R + 2) (R + 6)) 9 ε v := by
    intro x hx j hj
    rw [hvb x (by linarith [hx.2.2.2]) j]
    exact (hcj x (box_mono le_rfl (by linarith) (annularBox_subset_box hx)) j hj).trans hθε
  have hS : ∀ g, IsEquivariantGaugeTrivialFar L ρ (typeIsotropy y) (R + 2) g →
      DeckPeriodicTubeSolutions.mixedIntegralJetNormSq (box 1 (R + 3)) 8 (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g (cc + v) - cc) ≤ DeckPeriodicTubeSolutions.mixedIntegralJetNormSq (box 1 (R + 3)) 8 v →
      ∃ ξ, IsBalancedSliceCorrection y R (ε * DeckPeriodicTubeSolutions.mixedIntegralJetNormSq (box 1 (R + 3)) 8 (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g (cc + v) - cc)) L ρ branchedCoverMetric.orthonormalFrame cc
        (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g (cc + v) - cc) ξ := by
    intro g hg hmg
    have hR0 : 0 ≤ R := by linarith [hM.radius_bounds.1, hM.radius_bounds.2.1, hM.radius_bounds.2.2]
    set vg := fieldGaugeTransform branchedCoverMetric.orthonormalFrame g (cc + v) - cc with hvgdef
    have hgE : IsDeckGaugeIntertwiner L ρ (typeIsotropy y) (typeIsotropy y) g := ⟨hg.isSmoothUnitaryOn, 1, ineffectiveKernel_properties.2.1, 1, ineffectiveKernel_properties.2.1,
      fun x hx => ⟨by rw [one_mul]; exact (hg.equivariant x hx).1, by rw [one_mul]; exact (hg.equivariant x hx).2⟩⟩
    have hccvS : SolvesOn branchedCoverMetric.orthonormalFrame N (tube ρ) (cc + v) := hccv ▸ hws
    have hccvE : IsDeckEquivariantField L ρ (typeIsotropy y) (cc + v) := hccv ▸ hwe
    obtain ⟨hgs, hge⟩ := solvesOn_fieldGaugeTransform_and_isDeckEquivariantField hBg hhY hhY hgE hccvS hccvE
    have hcvg : cc + vg = fieldGaugeTransform branchedCoverMetric.orthonormalFrame g (cc + v) := by rw [hvgdef]; abel
    have hvgS : SolvesOn branchedCoverMetric.orthonormalFrame N (tube ρ) (cc + vg) := hcvg ▸ hgs
    have hvgE : IsDeckEquivariantField L ρ (typeIsotropy y) vg := isDeckEquivariantField_sub hge hcce
    have hvgs : ContDiffOn ℝ ∞ vg (tube ρ) := hgs.1.sub hccs.1
    obtain ⟨gX, hgX, hone, hpush⟩ := exists_gaugeTransformation_pushforward T hd hBg hhY hG.isRealization.isDeckGaugeIntertwiner (r := R + 2) (by linarith) hg hc.1
    have hGA : S.metric.GaugeActionLaws firstRepCouplings := (@Fact.out HasGaugeActionLaws inferInstance) S.metric firstRepCouplings bifundamentalDoubletFirstRep_valid
    have hc2 : S.metric.IsSmoothConfiguration (S.metric.applyGauge gX c) := hGA.isSmoothConfiguration_gaugeTransform hgX hc.1
    have hvgX : ∀ x ∈ tube ρ, vg x = fieldSymmetryAction (1, 1, star (H x)) (T.pullbackConfig (S.metric.applyGauge gX c) x - T.pullbackConfig z x) := by
      intro x hx
      rw [hvgdef, Pi.sub_apply, hccv, hpush x hx]
      exact fieldGaugeTransform_sub_eq hBg (contDiffOn_pullbackConfig_and_isDeckEquivariantField T hd hG.isPerturbedSolution.1).1 (isSmoothUnitaryOn_star hG.isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn) _ hx
    have hirr := isIrreducible_of_near_seed hT T hd hok hR0 (by linarith) hG.pairingHypotheses.isOpen_and_subset.2 hG.isRealization.seed_on_farZone hG.isPerturbedSolution.1 hG.norm_sub_le
      (by linarith [min_le_right θA (min (δ₂ / 2) (δ₀ / 2)), min_le_right (δ₂ / 2) (δ₀ / 2), hT.radius_pos_and_le.1])
    obtain ⟨ξc, hξs, hξe, hgf, w, hw, h6, hwn⟩ := exists_balancedGaugeCondition_pullback_slice T hd hBg hNpt hG.isPerturbedSolution.1 hirr hc2 hG.isRealization.isDeckGaugeIntertwiner hvgX
    have hOsub : T.farZone (R + 2) ⊆ T.farZone (R - 1) := fun p hp => by
      show R - 1 < T.radius p
      have : R + 2 < T.radius p := hp
      linarith
    have hOo := isOpen_farZone T hd (R + 2)
    have hθA' : θ₀ ≤ θA := min_le_left _ _
    obtain ⟨hψO, -, -⟩ := toFields_sub_isSmoothSectionOn_and_pullback T hd hOo (isSmoothConfigurationOn_of_isSmoothConfiguration hG.isPerturbedSolution.1) (isSmoothConfigurationOn_of_isSmoothConfiguration hc2)
    have hψeq : ∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone (R + 2)) a,
        ((S.metric.applyGauge gX c).toFields - z.toFields) a x = c.toFields a x - z.toFields a x := by
      intro a x hx
      obtain ⟨e1, e2⟩ := gaugeTransform_eq_of_eq_one_on (M := S.metric) (c := c) hOo (fun a y hy => hone a y hy.1 (le_of_lt hy.2)) a x hx
      simp only [Pi.sub_apply, toFields_eq_of_potential_eq_of_matterField_eq e1 e2]
    have hLA := hfar X 𝒜 B S Ω (T.farZone (R + 2)) lam Xp c₀ z ((S.metric.applyGauge gX c).toFields - z.toFields)
      (far_of_subset_of_le hG.pairingHypotheses hOsub hOo hθA') (isLocallySeedEquivalent_mono hG.isRealization.seed_on_farZone hOsub hOo) hG.isPerturbedSolution (isUnitaryGaugeOver_mono hG.unitaryGauge hOsub hθA')
      (fun a x hx => (hG.norm_sub_le a x (chartTargetOver_mono hOsub a hx)).trans hθA') hψO
      (Or.inl ⟨c, hc, isUnitaryGaugeOver_mono hcu hOsub hθA', hψeq⟩)
    have hψU := toFields_sub_isSmoothSectionOn_and_pullback T hd isOpen_univ (isSmoothConfigurationOn_of_isSmoothConfiguration hG.isPerturbedSolution.1) (isSmoothConfigurationOn_of_isSmoothConfiguration hc2)
    have hψs : B.configCocycle.IsSmoothSection ((S.metric.applyGauge gX c).toFields - z.toFields) := isSmoothSection_of_isSmoothSectionOn_univ hψU.1
    have hn : ∀ x ∈ tube ρ, ‖vg x‖ = ‖𝒜.globalize (fun a y => ‖((S.metric.applyGauge gX c).toFields - z.toFields) a y‖) (T.coveringMap x)‖ := by
      intro x hx
      have e := hψU.2.1 (mem_tube_inter_preimage_univ T hx)
      simp only [Pi.sub_apply] at e
      rw [hvgX x hx, ← e, norm_fieldSymmetryAction_one_one (Unitary.star_mem (hG.isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn.mem_unitary x hx)), norm_pullbackField_eq_globalize_norm T hd hψU.1 hx]
    have hmesh : L.mesh ≤ 1 / 10 := hG.isCloseToModel.mesh_le.trans (hθ10)
    have hvD := isDeckInvariant_norm_sq hBg hhY hvgs hvgE
    have hnI0 := hnIgen L ρ vg (by linarith) hmesh hvgs hvD
    have hint := integral_le_area_mul_mixedIntegralJetNormSq T hd hR0 (by linarith) hKA.le hD0 hD hVm0 hψs hLA hvgs hn hnI0
    have hA := deckLattice_area_pos L
    set Mg := DeckPeriodicTubeSolutions.mixedIntegralJetNormSq (box 1 (R + 3)) 8 vg with hMg
    have hM0 : 0 ≤ Mg := add_nonneg (integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _)
      (integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hL1 : L.normalizedIntegral 0 JS (fun x => ‖vg x‖ ^ 2) ≤ (6 * ((1 + KA * D ^ 2) * Vm) + 1) * Mg := by
      have h1 := normalizedIntegral_le_inv_area_mul_integral T hd (J := JS) (by linarith) hψs hvgs hn
      have h2 : L.area⁻¹ * S.metric.frameGeometry.integral (fun a x => ‖((S.metric.applyGauge gX c).toFields - z.toFields) a x‖ ^ 2) ≤
          (1 + KA * D ^ 2) * Vm * Mg := by
        rw [inv_mul_le_iff₀ hA]; linarith
      nlinarith
    have hinfs : ContDiffOn ℝ ∞ (infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame cc ξc) (tube ρ) :=
      (((Fact.out : DeformationOperatorCalculus).2 branchedCoverMetric.orthonormalFrame (tube ρ) N cc (orthonormalFrame_isSmoothOn_tube ρ) hBg.contDiffOn_rhs hccs.1 hBg.map_groupAction).2.2.2.2.1 ξc hξs).1
    have hL2 : L.normalizedIntegral 0 JS (fun x => ‖vg x - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame cc ξc x‖ ^ 2) ≤ (6 * ((1 + KA * D ^ 2) * Vm) + 1) * Mg := by
      have h1 := normalizedIntegral_le_inv_area_mul_integral T hd (J := JS) (by linarith) hw (hvgs.sub hinfs) hwn
      have h2 : L.area⁻¹ * S.metric.frameGeometry.integral (fun a x => ‖w a x‖ ^ 2) ≤ 6 * ((1 + KA * D ^ 2) * Vm) * Mg := by
        rw [inv_mul_le_iff₀ hA]; nlinarith
      nlinarith
    have hsup : ∀ x, threeHalvesRadius x ≤ JS → ‖vg x‖ ≤ θS := by
      intro x hx
      by_cases hx1 : threeHalvesRadius x ≤ R + 5 / 2
      · have hb := hCs L ρ branchedCoverMetric.orthonormalFrame N (typeIsotropy y) vg hBg hhY (by linarith) hmesh hvgs hvgE x hx1
        have hmv : Mg ≤ 19 * θ ^ 2 * volume.real (box 1 (R + 3)) := by
          refine hmg.trans ?_
          refine mixedIntegralJetNormSq_le_of_norm_iteratedFDeriv_le (isCompact_box 1 (R + 3)).measure_lt_top
            (fun x hx => hvs.contDiffAt ((isOpen_tube ρ).mem_nhds (show threeHalvesRadius x < ρ by linarith [hx.2.2]))) ?_
          intro x hx j hj
          rw [hvb x (by linarith [hx.2.2]) j]
          exact hcj x (box_mono (by norm_num) (by linarith) hx) j hj
        have hsq : ‖vg x‖ ^ 2 ≤ θS ^ 2 := by
          have hCs1 : Cs * Mg ≤ θS ^ 2 := by
            calc Cs * Mg ≤ Cs * (θS ^ 2 / (Cs + 1)) := mul_le_mul_of_nonneg_left (hmv.trans hθV') hCs0
              _ ≤ θS ^ 2 := by
                rw [mul_div_assoc']
                rw [div_le_iff₀ (by linarith)]
                nlinarith [sq_nonneg θS]
          linarith
        exact abs_le_of_sq_le_sq' hsq hθS.le |>.2 |> fun h => by
          simpa [abs_of_nonneg (norm_nonneg _)] using (abs_le_of_sq_le_sq' hsq hθS.le).2
      · have hxU : x ∈ {y | R + 2 < threeHalvesRadius y} ∩ tube ρ := ⟨by show R + 2 < threeHalvesRadius x; linarith,
          show threeHalvesRadius x < ρ by linarith⟩
        have hUo : IsOpen ({y | R + 2 < threeHalvesRadius y} ∩ tube ρ) := (isOpen_lt continuous_const continuous_threeHalvesRadius).inter (isOpen_tube ρ)
        have hvx : vg x = v x := by
          rw [hvgdef, Pi.sub_apply, fieldGaugeTransform_eq_of_eq_one_on_open hUo (fun y hy => hg.eq_one_of_le_threeHalvesRadius y hy.2 hy.1.le) hxU]
          simp
        rw [hvx]
        have hvD' := isDeckInvariant_norm_sq hBg hhY hvs (isDeckEquivariantField_sub hwe hcce)
        obtain ⟨x', hx1', hx3', hsx, hux⟩ := exists_abs_le_mesh_and_eq_of_isDeckInvariant hvD' (show threeHalvesRadius x < ρ by linarith)
        have hb := hcj x' ⟨hx1'.trans (hmesh.trans (by norm_num)), hx3'.trans (hmesh.trans (by norm_num)),
          by rw [hsx]; linarith⟩ 0 (by norm_num)
        rw [← hvb x' (by rw [hsx]; linarith) 0, norm_iteratedFDeriv_zero] at hb
        have : ‖v x‖ = ‖v x'‖ := by
          have h2 : ‖v x'‖ ^ 2 = ‖v x‖ ^ 2 := hux
          nlinarith [norm_nonneg (v x), norm_nonneg (v x'), sq_nonneg (‖v x‖ - ‖v x'‖), sq_nonneg (‖v x‖ + ‖v x'‖)]
        rw [this]; linarith
    refine ⟨ξc, hSlc L ρ N cc vg ξc Mg (by linarith) hBg (isCloseToModel_mono hG.isCloseToModel hθS' (by linarith)) hccs hcce
      (fun x hx => (hG.fieldGaugeTransform_eq_pullback x (show threeHalvesRadius x < J' + 1 by have : threeHalvesRadius x < JS + 1 := hx; linarith)))
      hvgS hvgE hξs hξe hgf hsup hM0 hL1 hL2⟩
  obtain ⟨g, hg, hgc⟩ := hU L ρ branchedCoverMetric.orthonormalFrame N cc v hRef hPP hmix hjv hS
  have hR0 : 0 ≤ R := by linarith [hM.radius_bounds.1, hM.radius_bounds.2.1, hM.radius_bounds.2.2]
  obtain ⟨gX, hgX, hone, hpush⟩ := exists_gaugeTransformation_pushforward T hd hBg hhY hG.isRealization.isDeckGaugeIntertwiner (r := R + 2) (by linarith) hg hc.1
  have hGA : S.metric.GaugeActionLaws firstRepCouplings := (@Fact.out HasGaugeActionLaws inferInstance) S.metric firstRepCouplings bifundamentalDoubletFirstRep_valid
  have hc2 : S.metric.IsSmoothConfiguration (S.metric.applyGauge gX c) := hGA.isSmoothConfiguration_gaugeTransform hgX hc.1
  have hTop := (Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hd
  have hpc : ∀ x ∈ tube (R + 3), T.pullbackConfig (S.metric.applyGauge gX c) x = T.pullbackConfig z x := by
    intro x hx
    have hxρ : x ∈ tube ρ := by
      have : threeHalvesRadius x < R + 3 := hx
      show threeHalvesRadius x < ρ; linarith
    have e1 := hpush x hxρ
    rw [← hccv, hgc x hx] at e1
    have e2 := fieldGaugeTransform_sub_eq hBg (contDiffOn_pullbackConfig_and_isDeckEquivariantField T hd hG.isPerturbedSolution.1).1 (isSmoothUnitaryOn_star hG.isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn) (T.pullbackConfig (S.metric.applyGauge gX c)) hxρ
    rw [← e1, sub_self] at e2
    have e3 := norm_fieldSymmetryAction_one_one (Unitary.star_mem (hG.isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn.mem_unitary x hxρ)) (T.pullbackConfig (S.metric.applyGauge gX c) x - T.pullbackConfig z x)
    rw [← e2, norm_zero] at e3
    exact sub_eq_zero.1 (norm_eq_zero.1 e3.symm)
  have hYo : IsOpen {p | T.radius p < R + 3} := isOpen_lt hTop.2.2.1 continuous_const
  obtain ⟨-, -, h3⟩ := toFields_sub_isSmoothSectionOn_and_pullback T hd hYo (isSmoothConfigurationOn_of_isSmoothConfiguration hG.isPerturbedSolution.1) (isSmoothConfigurationOn_of_isSmoothConfiguration hc2)
  have hEq := h3 (fun x hx => hpc x (by
    show threeHalvesRadius x < R + 3
    rw [← radius_coveringMap_eq_threeHalvesRadius T hd hx.1]; exact hx.2))
  have hcore : ∀ a, ∀ x ∈ 𝒜.chartTarget a, T.radius ((𝒜.chart a).symm x) < R + 3 →
      ((S.metric.applyGauge gX c).toFields - z.toFields) a x = 0 := by
    intro a x hx hs
    have hmem : x ∈ 𝒜.chartTargetOver ({p | T.radius p < R + 3} ∩ T.coveringMap '' tube ρ) a := ⟨hx, hs, by
      rw [← hTop.2.2.2.1 ρ le_rfl]; show T.radius _ < ρ; linarith⟩
    obtain ⟨e1, -, e2⟩ := hEq a x hmem
    simp only [Pi.sub_apply, toFields_eq_of_potential_eq_of_matterField_eq e1 e2, sub_self]
  have hOsub : T.farZone (R + 2) ⊆ T.farZone (R - 1) := fun p hp => by
    show R - 1 < T.radius p
    have : R + 2 < T.radius p := hp
    linarith
  have hOo := isOpen_farZone T hd (R + 2)
  have hθA' : θ₀ ≤ θA := min_le_left _ _
  obtain ⟨hψO, -, -⟩ := toFields_sub_isSmoothSectionOn_and_pullback T hd hOo (isSmoothConfigurationOn_of_isSmoothConfiguration hG.isPerturbedSolution.1) (isSmoothConfigurationOn_of_isSmoothConfiguration hc2)
  have hψeq : ∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone (R + 2)) a,
      ((S.metric.applyGauge gX c).toFields - z.toFields) a x = c.toFields a x - z.toFields a x := by
    intro a x hx
    obtain ⟨e1, e2⟩ := gaugeTransform_eq_of_eq_one_on (M := S.metric) (c := c) hOo (fun a y hy => hone a y hy.1 (le_of_lt hy.2)) a x hx
    simp only [Pi.sub_apply, toFields_eq_of_potential_eq_of_matterField_eq e1 e2]
  have hLA := hfar X 𝒜 B S Ω (T.farZone (R + 2)) lam Xp c₀ z ((S.metric.applyGauge gX c).toFields - z.toFields)
    (far_of_subset_of_le hG.pairingHypotheses hOsub hOo hθA') (isLocallySeedEquivalent_mono hG.isRealization.seed_on_farZone hOsub hOo) hG.isPerturbedSolution (isUnitaryGaugeOver_mono hG.unitaryGauge hOsub hθA')
    (fun a x hx => (hG.norm_sub_le a x (chartTargetOver_mono hOsub a hx)).trans hθA') hψO
    (Or.inl ⟨c, hc, isUnitaryGaugeOver_mono hcu hOsub hθA', hψeq⟩)
  have hψs : B.configCocycle.IsSmoothSection ((S.metric.applyGauge gX c).toFields - z.toFields) :=
    isSmoothSection_of_isSmoothSectionOn_univ (toFields_sub_isSmoothSectionOn_and_pullback T hd isOpen_univ (isSmoothConfigurationOn_of_isSmoothConfiguration hG.isPerturbedSolution.1) (isSmoothConfigurationOn_of_isSmoothConfiguration hc2)).1
  have hvan := eq_zero_of_eq_zero_inside_radius T hd hR0 (by linarith) hψs hLA hcore
  have hfe : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (S.metric.applyGauge gX c).toFields a x = z.toFields a x := fun a x hx =>
    sub_eq_zero.1 (hvan a x hx)
  have hGE : S.metric.IsGaugeEquivalent c z := ⟨gX, hgX, fun a x hx => (congrArg WithLp.fst (hfe a x hx)).symm,
    fun a x hx => (congrArg WithLp.snd (hfe a x hx)).symm⟩
  exact hGA.isGaugeEquivalent_equivalence.symm hGE

end TubeModelComparison

theorem gluedSolutionUnique [Fact UniqueUpToGaugeOnTube] [Fact SliceComponentSmallNearAxis] [Fact FarZoneL2Estimate] [Fact ExistsBalancedSliceProjection] [Fact IrreducibleNearSeed] [Fact PinnedPerturbationAdmissible] [Fact TubeChartPullbackViaAnyLift]
    [Fact TubeChartRadiusProperties] [Fact TubeChartIntegralFormula] [Fact TubeChartPullbackOperatorProperties] [Fact TubeChartPushforwardExists] [Fact RotatingSeedSliceProperties] [Fact SmoothEquivariantSliceCorrection] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance]
    [Fact NormalizedIntegralProperties] [Fact EquivariantJetBoxComparison] [Fact CoverCoordinateDeckProperties] [Fact FlatPointwiseJetBound] [Fact LocalJetEstimates]
    [Fact RightHandSideProperties] [Fact OperatorsGaugeEquivariant] [Fact RotatingSeedProperties] : GluedSolutionUnique :=
  TubeModelComparison.gluedSolutionUnique_of_facts

instance instFactGluedSolutionUnique
    [Fact UniqueUpToGaugeOnTube] [Fact SliceComponentSmallNearAxis] [Fact FarZoneL2Estimate] [Fact ExistsBalancedSliceProjection] [Fact IrreducibleNearSeed] [Fact PinnedPerturbationAdmissible] [Fact TubeChartPullbackViaAnyLift]
    [Fact TubeChartRadiusProperties] [Fact TubeChartIntegralFormula] [Fact TubeChartPullbackOperatorProperties] [Fact TubeChartPushforwardExists] [Fact RotatingSeedSliceProperties] [Fact SmoothEquivariantSliceCorrection] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance]
    [Fact NormalizedIntegralProperties] [Fact EquivariantJetBoxComparison] [Fact CoverCoordinateDeckProperties] [Fact FlatPointwiseJetBound] [Fact LocalJetEstimates]
    [Fact RightHandSideProperties] [Fact OperatorsGaugeEquivariant] [Fact RotatingSeedProperties] : Fact GluedSolutionUnique := ⟨gluedSolutionUnique⟩

end MonopoleEquations
