import MonopoleEquations.ThinTubeGluing.CutoffVolumeBound
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions ChartIndependentLocalBounds CutoffEnergyEstimate

theorem endGivesAprioriEstimates_of_properties [Fact APrioriEstimates] [Fact CompactModuliAlongPinnedPath] [Fact SeedOrbitPolynomialBound] [Fact TubeChartRadiusProperties] [Fact TubeChartIntegralFormula] [Fact TubeChartPullbackOperatorProperties]
    [Fact SeedCompatibleOnTube] [Fact ScalarsCurrentsChartIndependent] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] [Fact IntegralOfCompatibleFamily] [Fact LocalNotionsUnivIffAndRestrict] [Fact DoubletFirstMomentNormSqDecomp]
    [Fact AtlasPropertiesHold] [Fact VirtualDimensionFormulas] [Fact ConjSignEqOne] [Fact SeedAndUnitaryGaugeReduction] [Fact ReferencePotentialBounds] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] [Fact TwistedConnectionCovariance] : EndGivesAprioriEstimates := by
  intro δ₀ n hT C θ₀ hC hθ₀
  obtain ⟨cs, hcs0, hcs⟩ := exists_abs_deriv_smoothTransition_le
  set C' := max C (max 1 cs) with hC'
  have hCle : C ≤ C' := le_max_left _ _
  have h1C' : 1 ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hcsC' : ∀ t, |deriv Real.smoothTransition t| ≤ C' :=
    fun t => (hcs t).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨δa, hδa, ja, K₁a, Ka, hja, hKa, hApr⟩ := (Fact.out : APrioriEstimates) δ₀ n hT C'
  obtain ⟨δc, hδc, jc, K₁c, hjc, hCpt⟩ := (Fact.out : CompactModuliAlongPinnedPath) δ₀ n hT C'
  obtain ⟨⟨Kp, hKp, hpol⟩, -, hpol0, -⟩ := (Fact.out : SeedOrbitPolynomialBound)
  refine ⟨min δa δc, lt_min hδa hδc, max (max ja jc + 10) 10, fun δ hδ hδ1 hδ0 R hR RN hRN => ?_⟩
  obtain ⟨ηa, hηa, hApr'⟩ := hApr δ hδ (hδ1.trans (min_le_left _ _)) hδ0
  obtain ⟨ηc, hηc, hCpt'⟩ := hCpt δ hδ (hδ1.trans (min_le_right _ _)) hδ0
  have hKv2 : 0 < |normalizedBallVolume RN| + 2 := by positivity
  refine ⟨Ka + Ka * (|normalizedBallVolume RN| + 2) * (1 + Kp),
    min (min θ₀ (1 / (RN + 2))) (min (ηa / (|normalizedBallVolume RN| + 2)) (ηc / (|normalizedBallVolume RN| + 2))), by
      refine lt_min (lt_min hθ₀ (by positivity)) (lt_min (by positivity) (by positivity)), ?_⟩
  intro θ hθ hθ1 X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T hdiff htype ζ W ε v h
  have hθθ₀ : θ ≤ θ₀ := hθ1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hRNθ : RN + 2 ≤ 1 / θ := by
    have h2 : θ ≤ 1 / (RN + 2) := hθ1.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hθ]; rw [le_div_iff₀ (by linarith)] at h2; linarith
  have hηa' : (|normalizedBallVolume RN| + 2) * θ ≤ ηa := by
    have h2 : θ ≤ ηa / (|normalizedBallVolume RN| + 2) := hθ1.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hKv2] at h2; linarith
  have hηc' : (|normalizedBallVolume RN| + 2) * θ ≤ ηc := by
    have h2 : θ ≤ ηc / (|normalizedBallVolume RN| + 2) := hθ1.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hKv2] at h2; linarith
  have hρ : RN + 1 < ρ := by linarith [h.one_div_add_four_le_length]
  have hR10 : 10 ≤ R := (le_max_right _ _).trans hR
  have hRa : ja + 10 ≤ R := le_trans (by linarith [le_max_left ja jc]) ((le_max_left _ _).trans hR)
  have hRc : jc + 10 ≤ R := le_trans (by linarith [le_max_right ja jc]) ((le_max_left _ _).trans hR)
  have hok := h.quantitativeControl.qualitative
  have hd := hok.hasDiagonalTransitions
  have hconn : ConnectedSpace X := by
    obtain ⟨φ⟩ := hdiff
    have : ConnectedSpace UnitFourSphere := by
      refine isConnected_iff_connectedSpace.mp (isConnected_sphere ?_ _ zero_le_one)
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast
    exact φ.symm.toHomeomorph.surjective.connectedSpace φ.symm.toHomeomorph.continuous
  obtain ⟨Lb, hLb⟩ := exists_localScaleQuantity_le_of_le_depth (isSmoothStructureFamily_const hok) (fun _ => hok) (R - 3) (by linarith)
  have hQ : ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | R - 3 ≤ S.depth p} a, 1 + ‖quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ ^ 2 +
      ‖(S.metric.frame a).connectionFormJKPart x‖ ^ 2 + ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ ≤ Lb :=
    fun a x hx => hLb 0 ⟨le_rfl, zero_le_one⟩ a x hx
  refine ⟨max 1 (max (|K₁a| * Lb) (max (|K₁c| * Lb) (4 / θ₀ ^ 2 * Lb))), fun l hl => ?_⟩
  have hl1 : 1 ≤ l := (le_max_left _ _).trans hl
  have hla : |K₁a| * Lb ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have hlc : |K₁c| * Lb ≤ l :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hl
  have hl4 : 4 / θ₀ ^ 2 * Lb ≤ l :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hl
  have hcan : ∀ i : Fin 2, B.IsPositiveSpinFactor i := fun i a b x hx => by
    rw [hd a b x hx]
    fin_cases i <;> simp [diagonalGaugeElement]
  have htriv : B.CircleFactorsTrivial := fun a b x hx => by
    rw [hd a b x hx]
    simp [diagonalGaugeElement]
  have hpt0 := exists_depth_nonneg h (by linarith [h.one_div_add_four_le_length])
  show T.HasAprioriEstimates n (boostFactor S R l) δ _ RN θ₀ θ
  refine ⟨⟨hok, eventuallyConst_conformalFactor_and_cutoff_eq_zero h (by linarith), farZone_one_subset h⟩, ?_, index_eq_zero_of_hasDiagonalTransitions hd S.metric,
    ((Fact.out : ConjSignEqOne) X 𝒜).2.1 B S.metric (hcan 0) htriv, ⟨hθ, h.mesh_le, h.one_div_add_four_le_length, hRNθ⟩, hRN,
    fun p => ⟨depth_nonneg_of_sub_two_le_radius h p, fun h0 => inv_lt_radius_of_neg_four_lt_depth h p (by linarith)⟩,
    fun x hx => boostFactor_eq_one_of_depth_le S (by linarith [depth_coveringMap_le_two_of_mem_tube h hx]),
    ⟨contMDiff_boostFactor hok R l, fun p hp => mem_of_one_add_mul_smoothStepUp_ne_one hok (by linarith) hp⟩,
    fun R' hR' Xp hpt hXp => pairingHypotheses_boostFactor h hθ hθθ₀ hl1 (by linarith) hR' Xp hpt hXp (norm_gradient_add_norm_connectionForm_le hθ₀ hl1 hl4 hQ),
    fun Xp hX c hc hsol => ?_, fun Xp hpt hX => ?_⟩
  · obtain ⟨φ⟩ := hdiff
    haveI := ClassicalDifferentialTopology.ClassicalTopology.UnitSphere.simplyConnectedSpace_sphere_coordinateSpace 4 (by norm_num)
    exact φ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  · have hP := pinned_radiusCutoff_of_isThinTubeEnd h hθ hRN hRNθ hCle h1C' hcsC' hηa' hRa hl1 hla hQ Xp hX
    obtain ⟨h1, h2, -, h4⟩ := hApr' X 𝒜 B S Ω _ _ _ _ _ _ _ _ c hP hc hsol
    have hK0 : 0 ≤ Ka * (|normalizedBallVolume RN| + 2) * (1 + Kp) := by positivity
    refine ⟨fun a x hx => (h1 a x hx).trans (by linarith), fun a x hx => h4 a x ⟨hx.1, ?_⟩, fun ρ' hρ' => ?_⟩
    · have : 0 ≤ S.depth ((𝒜.chart a).symm x) := hx.2
      show -1 ≤ S.depth ((𝒜.chart a).symm x); linarith
    obtain ⟨i1, i2⟩ := normalizedIntegral_energy_le_of_defect_le hT h (by linarith) hRN hρ hja hKp.le hpol hpol0 c hc.1 h2 ρ' hρ'
    have har := deckLattice_area_pos L
    have hD : Ka * (normalizedBallVolume RN * L.area + 2 * L.area) / L.area ≤ Ka * (|normalizedBallVolume RN| + 2) := by
      rw [show Ka * (normalizedBallVolume RN * L.area + 2 * L.area) = (Ka * (normalizedBallVolume RN + 2)) * L.area by ring,
        mul_div_assoc, div_self har.ne', mul_one]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (normalizedBallVolume RN)]) hKa.le
    constructor
    · refine i1.trans (hD.trans ?_)
      nlinarith
    · refine i2.trans ?_
      calc (1 + Kp) * (Ka * (normalizedBallVolume RN * L.area + 2 * L.area) / L.area) ≤ (1 + Kp) * (Ka * (|normalizedBallVolume RN| + 2)) :=
            mul_le_mul_of_nonneg_left hD (by linarith)
        _ ≤ _ := by nlinarith
  · have hcp := hCpt' X 𝒜 B hconn (fun _ => S) Ω (fun _ => boostFactor S R l) Xp (isSmoothStructureFamily_const hok) (fun _ => hok)
      ((contMDiff_boostFactor hok R l).comp contMDiff_snd) (fun _ p hp => mem_of_one_add_mul_smoothStepUp_ne_one hok (by linarith) hp) hpt
      (fun s hs => ⟨hpt0, _, radiusCutoff T RN, R, W, 2 * L.area, normalizedBallVolume RN * L.area,
        pinned_radiusCutoff_of_isThinTubeEnd h hθ hRN hRNθ hCle h1C' hcsC' hηc' hRc hl1 hlc hQ (Xp s) (hX s hs)⟩)
    rw [univ_prod_eq_setOf_snd_mem]
    exact hcp

instance instFactEnvelopeExistence
    [Fact APrioriEstimates] [Fact CompactModuliAlongPinnedPath] [Fact SeedOrbitPolynomialBound] [Fact TubeChartRadiusProperties] [Fact TubeChartIntegralFormula] [Fact TubeChartPullbackOperatorProperties]
    [Fact SeedCompatibleOnTube] [Fact ScalarsCurrentsChartIndependent] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] [Fact IntegralOfCompatibleFamily] [Fact LocalNotionsUnivIffAndRestrict] [Fact DoubletFirstMomentNormSqDecomp]
    [Fact AtlasPropertiesHold] [Fact VirtualDimensionFormulas] [Fact ConjSignEqOne] [Fact SeedAndUnitaryGaugeReduction] [Fact ReferencePotentialBounds] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] [Fact TwistedConnectionCovariance] : Fact EndGivesAprioriEstimates := ⟨endGivesAprioriEstimates_of_properties⟩

end MonopoleEquations
