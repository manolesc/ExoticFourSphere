import MonopoleEquations.ThinTubeGluing.FarZoneLinearOperator
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.UnitaryPerturbationJetBounds
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

set_option maxHeartbeats 1600000 in
theorem exists_integralJetNormSq_annularBox_sub_le [hO : Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] [hTD : Fact DeformationOperatorContinuousInBackground]
    [hFE : Fact PerturbedInteriorEstimate] [hRB : Fact ExactZeroUniformBounds] [hTM : Fact LinearizationErrorBilinearFactorization] [hFO : Fact FarZoneOperatorRepresentation] :
    ∃ δF > 0, ∀ δ ≤ δF, ∀ {y : Fin 4 → ℝ} {R : ℝ} {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace}, IsModelData y δ R z N₀ →
    typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) → ∃ ε₀ > 0, ∃ C, 0 ≤ C ∧ ∀ {L : DeckLattice} {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace}
      {c v : RealFourSpace → FieldSpace} {κ : ℝ} {ξ : RealFourSpace → GaugeAlgebra}, IsSmallUnitaryPerturbation y δ R z N₀ ε₀ L ρ e N c v κ ξ →
      integralJetNormSq (annularBox 1 (R + 9 / 4) (R + 5)) 9 (v - infinitesimalGaugeAction e c ξ) ≤ C * κ := by
  obtain ⟨δF, hδF, hFar⟩ := hFO.out
  refine ⟨δF, hδF, ?_⟩
  intro δ hδ y R z N₀ hM hu
  obtain ⟨θF, hθF, CF, hFarI⟩ := hFar δ hδ y R z N₀ hM
  have hR : 0 ≤ R := by linarith [hM.two_le_radius]
  have hZ : ContDiff ℝ ∞ (pullback z) := contDiff_pullback hM.contDiff_field
  obtain ⟨b0, hb0, hT0⟩ := exists_deformationOperator_eq_symbolFrameOperator hZ hM.contDiff_rhs
  have hU := isOpen_farAnnulus R
  have nKK' : CompactNesting (annularBox 1 (R + 9 / 4) (R + 5)) (annularBox 2 (R + 17 / 8) (R + 11 / 2)) (farAnnulus R) :=
    (isCompact_and_compactNesting_annularBox 1 (R + 9 / 4) (R + 5)).2 2 (R + 17 / 8) (R + 11 / 2) (farAnnulus R) (by norm_num) (by linarith)
      (by linarith) hU (annularBox_subset_farAnnulus (by linarith) (by linarith))
  obtain ⟨θf, hθf, Cf, hCf, hFEf⟩ := hFE.out FieldSpace DeformationTarget (annularBox 1 (R + 9 / 4) (R + 5))
    (annularBox 2 (R + 17 / 8) (R + 11 / 2)) (farAnnulus R) 8 branchedCoverMetric.orthonormalFrame deformationSymbol b0 nKK' (isSmoothOn_orthonormalFrame_of_isOpen _ hU) hb0.contDiffOn hO.out.1
  set t := min (θf / 4) (1 / 4) with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨θT, hθT, hTDi⟩ := hTD.out 8 (R + 6) t N₀ (pullback z) ht0 hM.contDiff_rhs hZ
  obtain ⟨θR, hθR, CR, hRBi⟩ := hRB.out y δ R z N₀ 1 hM one_pos
  obtain ⟨CT, hCT, hTay⟩ := hTM.out MatterSpace EquationSpace (max CR 0)
  obtain ⟨C0, hC0, hl2⟩ := exists_integralJetNormSq_zero_sub_le R hR
  set Am := Real.sqrt (2 * CT) with hAm
  set K1 := ‖compMatterProjectionL‖ * (2 ^ 8 * Am) + ‖quadraticPartCLM‖ with hK1
  set AF := max CF 0 with hAF
  set KA := 2 ^ 8 * K1 * AF with hKA
  have hK10 : 0 ≤ K1 := by positivity
  have hKA0 : 0 ≤ KA := by positivity
  set εa := min 1 (t / (9 * (KA + 1) ^ 2)) with hεa
  refine ⟨min (min θT θR) (min θF (min (1 / 10) εa)), by positivity, Cf * C0, by positivity, ?_⟩
  intro L ρ e N c v κ ξ h
  set ε₀ := min (min θT θR) (min θF (min (1 / 10) εa)) with hε₀
  have eT : ε₀ ≤ θT := (min_le_left _ _).trans (min_le_left _ _)
  have eR : ε₀ ≤ θR := (min_le_left _ _).trans (min_le_right _ _)
  have eF : ε₀ ≤ θF := (min_le_right _ _).trans (min_le_left _ _)
  have e1 : ε₀ ≤ 1 / 10 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ea : ε₀ ≤ εa := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε0 : 0 < ε₀ := by positivity
  have hρ := h.add_six_lt_radius
  have hUT : farAnnulus R ⊆ tube ρ := (farAnnulus_subset_tube R).trans (tube_mono hρ.le)
  have hK'U := nKK'.subset_open
  have hK'4 : annularBox 2 (R + 17 / 8) (R + 11 / 2) ⊆ box 4 (R + 6) :=
    annularBox_subset_box.trans (box_mono (by norm_num) (by linarith))
  have hK'A : annularBox 2 (R + 17 / 8) (R + 11 / 2) ⊆ annularBox 4 (R + 2) (R + 6) :=
    annularBox_mono (by norm_num) (by linarith) (by linarith)
  obtain ⟨aT, bT, haT, hbT, hjT, hTeq⟩ := hTDi L ρ e N c hρ h.isExactZeroNearModel.isTubeBackground
    (isCloseToModel_of_le_order (isCloseToModel_mono h.isExactZeroNearModel.isCloseToModel eT) (by norm_num)) h.contDiffOn_exactZero (jetNormLeOn_mono h.isExactZeroNearModel.jetNormLeOn_sub_pullback (by norm_num) eT)
  obtain ⟨-, hcB, hNB, -⟩ := hRBi L ρ e N c (isExactZeroNearModel_mono h.isExactZeroNearModel eR)
  obtain ⟨aF, bF, X, haF, hbF, -, hjaF, hjbF, -, hrel⟩ := hFarI L ρ e N c (isExactZeroNearModel_mono h.isExactZeroNearModel eF)
  have hrel' := hrel v ξ h.isUnitaryPerturbedZero h.isBalancedSliceCorrection.contDiffOn
  have hcU : ContDiffOn ℝ ∞ (spinorPart c) (farAnnulus R) := ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn h.contDiffOn_exactZero).mono hUT
  have hφU : ContDiffOn ℝ ∞ (spinorPart v) (farAnnulus R) := ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn h.contDiffOn_perturbation).mono hUT
  have hvU : ContDiffOn ℝ ∞ v (farAnnulus R) := h.contDiffOn_perturbation.mono hUT
  obtain ⟨m, hm, hrem, hmB⟩ := hTay (farAnnulus R) N (spinorPart c) (spinorPart v) hU
    (h.isExactZeroNearModel.isTubeBackground.contDiffOn_rhs.mono (prod_mono hUT subset_rfl)) hcU hφU
  have hpU : ContDiffOn ℝ ∞ (v - infinitesimalGaugeAction e c ξ) (farAnnulus R) := h.contDiffOn_sub_infinitesimalGaugeAction.mono hUT
  have hLf : ContDiffOn ℝ ∞ (farZoneLinearOperator m (spinorPart v) v) (farAnnulus R) := contDiffOn_farZoneLinearOperator hm hφU hvU
  have haE' : ContDiffOn ℝ ∞ (fun y => equationInclusion.comp ((farZoneLinearOperator m (spinorPart v) v y).comp (aF y))) (farAnnulus R) :=
    contDiffOn_const.clm_comp (hLf.clm_comp haF)
  have hbE' : ContDiffOn ℝ ∞ (fun y => equationInclusion.comp ((farZoneLinearOperator m (spinorPart v) v y).comp (bF y))) (farAnnulus R) :=
    contDiffOn_const.clm_comp (hLf.clm_comp hbF)
  have heq : EqOn (fun x => symbolFrameOperator branchedCoverMetric.orthonormalFrame deformationSymbol b0 (v - infinitesimalGaugeAction e c ξ) x -
      firstOrderOp (fun y => aT y + equationInclusion.comp ((farZoneLinearOperator m (spinorPart v) v y).comp (aF y)))
      (fun y => bT y + equationInclusion.comp ((farZoneLinearOperator m (spinorPart v) v y).comp (bF y))) (v - infinitesimalGaugeAction e c ξ) x) (fun _ => (0 : DeformationTarget))
      (farAnnulus R) := fun x hx =>
    symbolFrameOperator_sub_firstOrderOp_eq_zero h hT0 hTeq hx (hUT hx) (hrem x hx) (hrel' x hx).2
  have hsmall : (((8 : ℕ) : ℝ) + 1) * (2 ^ 8 * (ε₀ * K1) * AF) ^ 2 ≤ t := by
    have h1 : 2 ^ 8 * (ε₀ * K1) * AF = ε₀ * KA := by rw [hKA]; ring
    rw [h1]
    have h2 : ε₀ ≤ t / (9 * (KA + 1) ^ 2) := ea.trans (min_le_right _ _)
    have h3 : ε₀ ≤ 1 := ea.trans (min_le_left _ _)
    have h4 : 0 < 9 * (KA + 1) ^ 2 := by positivity
    have h5 : ε₀ * (9 * (KA + 1) ^ 2) ≤ t := by rwa [le_div_iff₀ h4] at h2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ ε₀ * KA ^ 2)]
  have hjets : ∀ x ∈ annularBox 2 (R + 17 / 8) (R + 11 / 2),
      jetNormSq 8 (fun y => aT y + equationInclusion.comp ((farZoneLinearOperator m (spinorPart v) v y).comp (aF y))) x ≤ θf ∧
      jetNormSq 8 (fun y => bT y + equationInclusion.comp ((farZoneLinearOperator m (spinorPart v) v y).comp (bF y))) x ≤ 1 := by
    intro x hx
    have hxU : x ∈ farAnnulus R := hK'U hx
    have hxρ : x ∈ tube ρ := hUT hxU
    have hvJ : IteratedFDerivNormLeUpTo v x 8 ε₀ := fun j hj => h.jetNormLeOn x (hK'A hx) j (by omega)
    have hφJ : IteratedFDerivNormLeUpTo (spinorPart v) x 8 ε₀ := iteratedFDerivNormLeUpTo_spinorPart (contDiffAt_of_contDiffOn_of_isOpen (isOpen_tube ρ) h.contDiffOn_perturbation hxρ) hvJ
    have hj2 : ∀ i ≤ 8, jetNormSq i (spinorPart v) x ≤ 1 := fun i hi => by
      have h1 := jetNormSq_le_of_iteratedFDerivNormLeUpTo (hφJ.mono hi le_rfl)
      have hi' : ((i : ℕ) : ℝ) + 1 ≤ 9 := by exact_mod_cast (by omega : i + 1 ≤ 9)
      have h2 : ε₀ ^ 2 ≤ 1 / 100 := by nlinarith
      nlinarith [sq_nonneg ε₀]
    have hmJ : IteratedFDerivNormLeUpTo m x 8 Am := fun i hi => by
      have hb := hmB x hxU (fun w j hj => (hNB x (hK'4 hx) w j (by omega)).trans (le_max_left _ _))
        (fun j hj => iteratedFDerivNormLeUpTo_spinorPart (contDiffAt_of_contDiffOn_of_isOpen (isOpen_tube ρ) h.contDiffOn_exactZero hxρ)
          (fun i hi => (hcB x (hK'4 hx) i hi).trans (le_max_left _ _)) j (by omega)) (hj2 4 (by norm_num)) i hi
      exact Real.le_sqrt_of_sq_le (by nlinarith [hj2 i hi])
    have hLJ := iteratedFDerivNormLeUpTo_farZoneLinearOperator hU hxU hm hφU hvU hφJ hvJ hmJ
    have haFJ : IteratedFDerivNormLeUpTo aF x 8 AF := fun j hj => (hjaF x ⟨hxU, hK'4 hx⟩ j hj).trans (le_max_left _ _)
    have hbFJ : IteratedFDerivNormLeUpTo bF x 8 AF := fun j hj => (hjbF x ⟨hxU, hK'4 hx⟩ j hj).trans (le_max_left _ _)
    have t1 : t ≤ θf / 4 := min_le_left _ _
    have t2 : t ≤ 1 / 4 := min_le_right _ _
    have ja := jetNormSq_add_equationInclusion_comp_le hU hxU (contDiffAt_of_contDiffOn_of_isOpen (isOpen_tube ρ) haT hxρ) hLf haF ((hjT x (hK'4 hx)).1) hLJ haFJ hsmall
    have jb := jetNormSq_add_equationInclusion_comp_le hU hxU (contDiffAt_of_contDiffOn_of_isOpen (isOpen_tube ρ) hbT hxρ) hLf hbF ((hjT x (hK'4 hx)).2) hLJ hbFJ hsmall
    constructor <;> linarith
  have hest := hFEf _ _ ((haT.mono hUT).add haE') ((hbT.mono hUT).add hbE') hjets _ hpU
  rw [integralJetNormSq_congr hU nKK'.isCompact_outer hK'U heq, integralJetNormSq_zero] at hest
  obtain ⟨hκ, hl2p⟩ := hl2 h hu (e1.trans (by norm_num))
  have hp0 : integralJetNormSq (annularBox 2 (R + 17 / 8) (R + 11 / 2)) 0 (v - infinitesimalGaugeAction e c ξ) ≤ C0 * κ :=
    (integralJetNormSq_mono_set (isOpen_tube ρ) h.contDiffOn_sub_infinitesimalGaugeAction (isCompact_box 2 (R + 11 / 2)) (box_subset_tube_of_lt (by linarith))
      annularBox_subset_box 0).trans hl2p
  calc integralJetNormSq (annularBox 1 (R + 9 / 4) (R + 5)) 9 (v - infinitesimalGaugeAction e c ξ)
      ≤ Cf * (0 + integralJetNormSq (annularBox 2 (R + 17 / 8) (R + 11 / 2)) 0 (v - infinitesimalGaugeAction e c ξ)) := hest
    _ ≤ Cf * (0 + C0 * κ) := by gcongr
    _ = Cf * C0 * κ := by ring

end MonopoleEquations.UnitaryPerturbationJetBounds
