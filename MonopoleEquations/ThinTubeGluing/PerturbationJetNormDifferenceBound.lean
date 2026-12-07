import MonopoleEquations.ThinTubeGluing.UnitaryPerturbationJetNormBounds
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.UnitaryPerturbationJetBounds
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

set_option maxHeartbeats 1600000 in
theorem exists_integralJetNormSq_sub_le_add_mixed_sq [hO : Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] [Fact EquivariantJetBoxComparison] [Fact FrameChangeActionProperties]
    [hTD : Fact DeformationOperatorContinuousInBackground] [hFE : Fact PerturbedInteriorEstimate] [hNU : Fact LinearizationErrorQuadraticBound] [hFA : Fact JetNormProductEstimate] [hRB : Fact ExactZeroUniformBounds]
    {y : Fin 4 → ℝ} {δ R : ℝ} {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace} (hM : IsModelData y δ R z N₀)
    (hu : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    ∃ ε₀ > 0, ∃ C, 0 ≤ C ∧ ∀ {L : DeckLattice} {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace} {c v : RealFourSpace → FieldSpace} {κ : ℝ}
      {ξ : RealFourSpace → GaugeAlgebra}, IsSmallUnitaryPerturbation y δ R z N₀ ε₀ L ρ e N c v κ ξ →
      integralJetNormSq (box 1 (R + 5 / 2)) 9 (v - infinitesimalGaugeAction e c ξ) ≤ C * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ^ 2) := by
  have hR : 0 ≤ R := by linarith [hM.two_le_radius]
  have hZ : ContDiff ℝ ∞ (pullback z) := contDiff_pullback hM.contDiff_field
  obtain ⟨b0, hb0, hT0⟩ := exists_deformationOperator_eq_symbolFrameOperator hZ hM.contDiff_rhs
  have hU := isOpen_tube (R + 6)
  have nKK' : CompactNesting (box 1 (R + 5 / 2)) (box 2 (R + 11 / 4)) (tube (R + 6)) :=
    (isCompact_and_convex_and_compactNesting_box 1 (R + 5 / 2)).2.2 2 (R + 11 / 4) (R + 6) (by norm_num) (by linarith) (by linarith)
  have nK'K'' : CompactNesting (box 2 (R + 11 / 4)) (box 3 (R + 3)) (tube (R + 6)) :=
    (isCompact_and_convex_and_compactNesting_box 2 (R + 11 / 4)).2.2 3 (R + 3) (R + 6) (by norm_num) (by linarith) (by linarith)
  obtain ⟨θc, hθc, Cc, hCc, hFEc⟩ := hFE.out FieldSpace DeformationTarget (box 1 (R + 5 / 2)) (box 2 (R + 11 / 4)) (tube (R + 6)) 8
    branchedCoverMetric.orthonormalFrame deformationSymbol b0 nKK' (isSmoothOn_orthonormalFrame_of_isOpen _ hU) hb0.contDiffOn hO.out.1
  obtain ⟨θT, hθT, hTDi⟩ := hTD.out 8 (R + 6) (min θc 1) N₀ (pullback z) (by positivity) hM.contDiff_rhs hZ
  obtain ⟨θR, hθR, CR, hRBi⟩ := hRB.out y δ R z N₀ 1 hM one_pos
  obtain ⟨ηN, hηN, CN, hCN, hNem⟩ := hNU.out MatterSpace EquationSpace (box 2 (R + 11 / 4)) (box 3 (R + 3)) (tube (R + 6))
    (max CR 0) nK'K''
  obtain ⟨CA, hCA, hFAi⟩ := hFA.out FieldSpace FieldSpace EquationSpace (box 2 (R + 11 / 4)) (box 3 (R + 3)) (tube (R + 6)) 8
    (fun _ => quadraticPartCLM) nK'K'' le_rfl contDiffOn_const
  obtain ⟨C0, hC0, hl2⟩ := exists_integralJetNormSq_zero_sub_le R hR
  refine ⟨min (min θT θR) (min (ηN / 100) (1 / 10)), by positivity,
    Cc * (C0 + 2 * CN * 10 ^ 4 + 2 * CA * 200 ^ 2), by positivity, ?_⟩
  intro L ρ e N c v κ ξ h
  set ε₀ := min (min θT θR) (min (ηN / 100) (1 / 10)) with hε₀
  have eT : ε₀ ≤ θT := (min_le_left _ _).trans (min_le_left _ _)
  have eR : ε₀ ≤ θR := (min_le_left _ _).trans (min_le_right _ _)
  have eN : ε₀ ≤ ηN / 100 := (min_le_right _ _).trans (min_le_left _ _)
  have e1 : ε₀ ≤ 1 / 10 := (min_le_right _ _).trans (min_le_right _ _)
  have hρ := h.add_six_lt_radius
  have hmesh : L.mesh ≤ 1 / 10 := h.mesh_le.trans e1
  have hTρ : tube (R + 6) ⊆ tube ρ := tube_mono hρ.le
  obtain ⟨aT, bT, haT, hbT, hjT, hTeq⟩ := hTDi L ρ e N c hρ h.isExactZeroNearModel.isTubeBackground
    (isCloseToModel_of_le_order (isCloseToModel_mono h.isExactZeroNearModel.isCloseToModel eT) (by norm_num)) h.contDiffOn_exactZero (jetNormLeOn_mono h.isExactZeroNearModel.jetNormLeOn_sub_pullback (by norm_num) eT)
  obtain ⟨-, hcB, hNB, -⟩ := hRBi L ρ e N c (isExactZeroNearModel_mono h.isExactZeroNearModel eR)
  obtain ⟨-, -, -, hvO, -⟩ := hO.out.2 e (tube ρ) N c h.isExactZeroNearModel.frame_isSmoothOn h.isExactZeroNearModel.isTubeBackground.contDiffOn_rhs h.contDiffOn_exactZero h.isExactZeroNearModel.isTubeBackground.map_groupAction
  have hlin_sm : ContDiffOn ℝ ∞ (periodicLinearizedEquations e N c v) (tube ρ) := (hvO v h.contDiffOn_perturbation).2.1
  set p := v - infinitesimalGaugeAction e c ξ with hp
  have hpU : ContDiffOn ℝ ∞ p (tube (R + 6)) := h.contDiffOn_sub_infinitesimalGaugeAction.mono hTρ
  have hK'4 : box 2 (R + 11 / 4) ⊆ box 4 (R + 6) := box_mono (by norm_num) (by linarith)
  have hK''4 : box 3 (R + 3) ⊆ box 4 (R + 6) := box_mono (by norm_num) (by linarith)
  have heq : EqOn (fun x => symbolFrameOperator branchedCoverMetric.orthonormalFrame deformationSymbol b0 p x - firstOrderOp aT bT p x) (fun x => equationInclusion (periodicLinearizedEquations e N c v x)) (tube (R + 6)) := by
    intro x hx
    have hxρ : x ∈ tube ρ := hTρ hx
    have hd : DifferentiableAt ℝ p x :=
      (h.contDiffOn_sub_infinitesimalGaugeAction.contDiffAt ((isOpen_tube ρ).mem_nhds hxρ)).differentiableAt (by simp)
    show symbolFrameOperator branchedCoverMetric.orthonormalFrame deformationSymbol b0 p x - firstOrderOp aT bT p x = equationInclusion (periodicLinearizedEquations e N c v x)
    rw [← hT0 p x hd, ← h.deformationOperator_sub_infinitesimalGaugeAction x hx, hTeq p x hxρ hd]
  have hest := hFEc aT bT (haT.mono hTρ) (hbT.mono hTρ)
    (fun x hx => ⟨(hjT x (hK'4 hx)).1.trans (min_le_left _ _), (hjT x (hK'4 hx)).2.trans (min_le_right _ _)⟩)
    p hpU
  rw [integralJetNormSq_congr hU nKK'.isCompact_outer nKK'.subset_open heq] at hest
  have hcK' := nKK'.isCompact_outer
  have hK'U := nKK'.subset_open
  have hlinU : ContDiffOn ℝ ∞ (periodicLinearizedEquations e N c v) (tube (R + 6)) := hlin_sm.mono hTρ
  have hι := integralJetNormSq_comp_clm_le equationInclusion hU hlinU hcK' hK'U 8
  have hιn : ‖equationInclusion‖ ^ 2 ≤ 1 := by nlinarith [norm_equationInclusion_le_one, norm_nonneg equationInclusion]
  have hvU : ContDiffOn ℝ ∞ v (tube (R + 6)) := h.contDiffOn_perturbation.mono hTρ
  have hqU : ContDiffOn ℝ ∞ (fun x => quadraticPartCLM (v x) (v x)) (tube (R + 6)) :=
    (contDiff_const.clm_apply contDiff_id).comp_contDiffOn hvU |>.clm_apply hvU
  have hremU : ContDiffOn ℝ ∞ (linearizationError N (spinorPart c) (spinorPart v)) (tube (R + 6)) :=
    (hlinU.add hqU).congr fun x hx => by
      show linearizationError N (spinorPart c) (spinorPart v) x = periodicLinearizedEquations e N c v x + quadraticPartCLM (v x) (v x)
      rw [h.linearizedEquations_eq_remainder_sub_quadraticTerm x (hTρ hx)]; abel
  have hlinEq : EqOn (periodicLinearizedEquations e N c v) (fun x => linearizationError N (spinorPart c) (spinorPart v) x - quadraticPartCLM (v x) (v x)) (tube (R + 6)) :=
    fun x hx => h.linearizedEquations_eq_remainder_sub_quadraticTerm x (hTρ hx)
  have hsub := integralJetNormSq_sub_le hU hremU hqU hcK' hK'U 8
  rw [← integralJetNormSq_congr hU hcK' hK'U hlinEq] at hsub
  set N0 := mixedIntegralJetNormSq (box 1 (R + 3)) 8 v with hN0
  have hN0nn : 0 ≤ N0 := add_nonneg (integralJetNormSq_nonneg _ _ _) (integralJetNormSq_nonneg _ _ _)
  have hΦv : integralJetNormSq (box 3 (R + 3)) 9 (spinorPart v) ≤ 100 * N0 := by
    have := integralJetNormSq_box_spinorPart_le (a := 3) hu h.contDiffOn_perturbation h.isUnitaryPerturbedZero.isDeckEquivariantField hmesh (by linarith : R + 3 < ρ) (by norm_num) (by norm_num) 9
    have : integralJetNormSq (box 1 (R + 3)) 9 (spinorPart v) ≤ N0 := by
      rw [hN0]; unfold mixedIntegralJetNormSq; linarith [integralJetNormSq_nonneg (box 1 (R + 3)) 8 (potentialPart v)]
    linarith
  have hrem : integralJetNormSq (box 2 (R + 11 / 4)) 8 (linearizationError N (spinorPart c) (spinorPart v)) ≤ CN * (100 * N0) ^ 2 := by
    have hcsm := h.contDiffOn_exactZero
    have hb := hNem (tube ρ) N (spinorPart c) (spinorPart v) (isOpen_tube ρ) (nK'K''.subset_open.trans hTρ) h.isExactZeroNearModel.isTubeBackground.contDiffOn_rhs
      ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hcsm)
      ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn h.contDiffOn_perturbation)
      (fun x hx w j hj => (hNB x (hK''4 hx) w j (by omega)).trans (le_max_left _ _))
      (fun x hx j hj => (iteratedFDerivNormLeUpTo_spinorPart (contDiffAt_of_contDiffOn_of_isOpen (isOpen_tube ρ) hcsm (hTρ (nK'K''.subset_open hx)))
        (fun i hi => (hcB x (hK''4 hx) i hi).trans (le_max_left _ _)) j (by omega)))
      (hΦv.trans (by linarith [h.mixedIntegralJetNormSq_le]))
    calc _ ≤ CN * integralJetNormSq (box 3 (R + 3)) 9 (spinorPart v) ^ 2 := hb
      _ ≤ CN * (100 * N0) ^ 2 := by gcongr; exact integralJetNormSq_nonneg _ _ _
  have hvK'' : integralJetNormSq (box 3 (R + 3)) 8 v ≤ 200 * N0 := by
    have h1 := integralJetNormSq_box_le_of_isDeckEquivariantField (a := 3) hu h.contDiffOn_perturbation h.isUnitaryPerturbedZero.isDeckEquivariantField hmesh (by linarith : R + 3 < ρ) (by norm_num) (by norm_num) 8
    have h2 := integralJetNormSq_le_two_mul_mixedIntegralJetNormSq (isOpen_tube ρ) h.contDiffOn_perturbation (isCompact_box 1 (R + 3)) (box_subset_tube_of_lt (by linarith))
    linarith
  have hquad : integralJetNormSq (box 2 (R + 11 / 4)) 8 (fun x => quadraticPartCLM (v x) (v x)) ≤ CA * (200 * N0) ^ 2 := by
    have hb := hFAi v v hvU hvU
    have h0 := integralJetNormSq_nonneg (box 3 (R + 3)) 8 v
    calc _ ≤ CA * integralJetNormSq (box 3 (R + 3)) 8 v * integralJetNormSq (box 3 (R + 3)) 8 v := hb
      _ ≤ CA * (200 * N0) * (200 * N0) := by gcongr
      _ = CA * (200 * N0) ^ 2 := by ring
  obtain ⟨hκ, hl2p⟩ := hl2 h hu (e1.trans (by norm_num))
  have hp0 : integralJetNormSq (box 2 (R + 11 / 4)) 0 p ≤ C0 * κ :=
    (integralJetNormSq_mono_set (isOpen_tube ρ) h.contDiffOn_sub_infinitesimalGaugeAction (isCompact_box 2 (R + 11 / 2)) (box_subset_tube_of_lt (by linarith))
      (box_mono le_rfl (by linarith)) 0).trans hl2p
  have hlin0 := integralJetNormSq_nonneg (box 2 (R + 11 / 4)) 8 (periodicLinearizedEquations e N c v)
  have hι' : integralJetNormSq (box 2 (R + 11 / 4)) 8 (fun x => equationInclusion (periodicLinearizedEquations e N c v x)) ≤ integralJetNormSq (box 2 (R + 11 / 4)) 8 (periodicLinearizedEquations e N c v) := by
    nlinarith
  calc integralJetNormSq (box 1 (R + 5 / 2)) 9 p ≤ Cc * (integralJetNormSq (box 2 (R + 11 / 4)) 8 (fun x => equationInclusion (periodicLinearizedEquations e N c v x)) +
        integralJetNormSq (box 2 (R + 11 / 4)) 0 p) := hest
    _ ≤ Cc * (2 * (CN * (100 * N0) ^ 2) + 2 * (CA * (200 * N0) ^ 2) + C0 * κ) := by
        gcongr; linarith
    _ ≤ Cc * (C0 + 2 * CN * 10 ^ 4 + 2 * CA * 200 ^ 2) * (κ + N0 ^ 2) := by
        rw [mul_assoc]; gcongr; nlinarith [sq_nonneg N0]

end MonopoleEquations.UnitaryPerturbationJetBounds
