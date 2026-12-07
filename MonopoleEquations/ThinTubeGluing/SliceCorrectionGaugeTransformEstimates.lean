import MonopoleEquations.ThinTubeGluing.TruncatedGaugeMap
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TruncatedGaugeCorrection

theorem infinitesimalGaugeAction_neg (e : Frame) (c : RealFourSpace → FieldSpace) (ξ : RealFourSpace → GaugeAlgebra) : infinitesimalGaugeAction e c (-ξ) = -infinitesimalGaugeAction e c ξ := by
  funext x
  have h1 : covariantDeriv e (adjointConnection (potentialPart c)) (-ξ) x = -covariantDeriv e (adjointConnection (potentialPart c)) ξ x := by
    ext i; simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, fderiv_neg]; abel
  show WithLp.toLp 2 (-covariantDeriv e (adjointConnection (potentialPart c)) (-ξ) x, bifundamentalDoubletFirstRep.infinitesimalAction ((-ξ) x) (spinorPart c x)) =
    -WithLp.toLp 2 (-covariantDeriv e (adjointConnection (potentialPart c)) ξ x, bifundamentalDoubletFirstRep.infinitesimalAction (ξ x) (spinorPart c x))
  rw [h1, Pi.neg_apply, map_neg, ContinuousLinearMap.neg_apply]
  rfl

theorem isDeckGaugeIntertwiner_normalizedOneAdd_neg [Fact NormalizedOneAddIsGaugeChart] [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {ξ : RealFourSpace → GaugeAlgebra}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hξ : ContDiffOn ℝ ∞ ξ (tube ρ)) (he : IsDeckEquivariantGaugeAlgebra L ρ h ξ) :
    IsDeckGaugeIntertwiner L ρ h h (normalizedOneAdd ∘ (-ξ)) := by
  obtain ⟨hNs, -, -, hNN, hNAd⟩ := (Fact.out : NormalizedOneAddIsGaugeChart)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩ := (Fact.out : CoverCoordinateDeckProperties)
  refine ⟨⟨hNs.comp_contDiffOn hξ.neg, fun x _ => (hNN _).1⟩, 1, hG.2.1, 1, hG.2.1, fun x hx => ⟨?_, ?_⟩⟩
  · simp only [Function.comp_apply, Pi.neg_apply, one_mul]
    rw [(he x hx).1, ← map_neg, hNAd _ hh, mul_assoc, Unitary.star_mul_self_of_mem hh, mul_one]
  · simp only [Function.comp_apply, Pi.neg_apply, one_mul]
    rw [← (he x hx).2]

theorem exists_jetNormLeOn_of_jetNormLeOn_sub {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set RealFourSpace} (hK : IsCompact K)
    {g : RealFourSpace → W} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ (U : Set RealFourSpace) (f : RealFourSpace → W) (θ : ℝ), IsOpen U → K ⊆ U → ContDiffOn ℝ ∞ f U →
      JetNormLeOn K k θ (fun y => f y - g y) → JetNormLeOn K k (θ + M) f := by
  have hc : ContinuousOn (fun x => ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j g x‖) K :=
    (continuous_finsetSum _ fun j _ =>
      (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, fun U f θ hU hKU hf hfg x hx j hj => ?_⟩
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds (hKU hx))
  have e : f = (fun y => f y - g y) + g := by ext y; simp
  have h1 : iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j (fun y => f y - g y) x + iteratedFDeriv ℝ j g x := by
    conv_lhs => rw [e]
    exact iteratedFDeriv_add_apply ((hfx.sub hg.contDiffAt).of_le (by exact_mod_cast le_top))
      (hg.contDiffAt.of_le (by exact_mod_cast le_top))
  have h2 : ‖iteratedFDeriv ℝ j g x‖ ≤ max M 0 := by
    have := hM x hx
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at this
    have h3 := Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j g x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    exact (h3.trans this).trans (le_max_left _ _)
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add (hfg x hx j hj) h2)

theorem exists_jetNormLeOn_of_isExactZeroNearModel [Fact CoverCoordinateDeckProperties] {y : Fin 4 → ℝ} {δ R : ℝ} {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace}
    (hMod : IsModelData y δ R z N₀) : ∃ M, 0 ≤ M ∧ ∀ L ρ e N c, IsExactZeroNearModel y δ R 1 z N₀ L ρ e N c →
    JetNormLeOn (box 4 (R + 6)) 12 M e ∧ JetNormLeOn (box 4 (R + 6)) 12 M c := by
  obtain ⟨hwf, -, -, -, -, -, -, -, hpz, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hK := isCompact_box 4 (R + 6)
  obtain ⟨Mw, hMw, hw⟩ := exists_jetNormLeOn_of_jetNormLeOn_sub hK (g := branchedCoverMetric.orthonormalFrame) (contDiffOn_univ.1 hwf.contDiffOn) 12
  obtain ⟨Mz, hMz, hz⟩ := exists_jetNormLeOn_of_jetNormLeOn_sub hK (g := pullback z) (hMod.contDiff_field.comp hpz) 12
  refine ⟨1 + Mw + Mz, by linarith, fun L ρ e N c hRef => ⟨?_, ?_⟩⟩
  · have hKO : box 4 (R + 6) ⊆ tube ρ := box_subset_tube hRef.add_six_lt_radius
    exact jetNormLeOn_mono (hw (tube ρ) e 1 (isOpen_tube ρ) hKO hRef.frame_isSmoothOn.contDiffOn hRef.isCloseToModel.norm_iteratedFDeriv_frame_sub_le) subset_rfl le_rfl (by linarith)
  · have hKO : box 4 (R + 6) ⊆ tube ρ := box_subset_tube hRef.add_six_lt_radius
    exact jetNormLeOn_mono (hz (tube ρ) c 1 (isOpen_tube ρ) hKO hRef.solvesOn.1 hRef.jetNormLeOn_sub_pullback) subset_rfl le_rfl (by linarith)

theorem exists_mixedIntegralJetNormSq_fieldGaugeTransform_le [Fact GaugeActionExpansionBound] [Fact CoverCoordinateDeckProperties] {y : Fin 4 → ℝ} {δ R : ℝ} {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace}
    (hMod : IsModelData y δ R z N₀) : ∃ η₀ > 0, ∃ C, 0 ≤ C ∧ ∀ L ρ e N c (dv : RealFourSpace → FieldSpace) (η : RealFourSpace → GaugeAlgebra),
    IsExactZeroNearModel y δ R 1 z N₀ L ρ e N c → ContDiffOn ℝ ∞ dv (tube ρ) → ContDiffOn ℝ ∞ η (tube (R + 15 / 4)) →
    integralJetNormSq (box 2 (R + 7 / 2)) 9 η ≤ η₀ → mixedIntegralJetNormSq (box 2 (R + 7 / 2)) 8 dv ≤ η₀ →
    mixedIntegralJetNormSq (box 1 (R + 3)) 8 (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + dv) - c) ≤
      C * (integralJetNormSq (box 2 (R + 7 / 2)) 9 η + mixedIntegralJetNormSq (box 2 (R + 7 / 2)) 8 dv) := by
  obtain ⟨M, hM, hjet⟩ := exists_jetNormLeOn_of_isExactZeroNearModel hMod
  obtain ⟨η₀, hη₀, C, hC, hG⟩ := (Fact.out : GaugeActionExpansionBound) (box 1 (R + 3)) (box 2 (R + 7 / 2)) (tube (R + 15 / 4)) M
    (compactNesting_box (by norm_num) (by linarith) (by linarith))
  refine ⟨η₀, hη₀, C, hC, fun L ρ e N c dv η hRef hv1 hη hfη hmv => ?_⟩
  have hsub : tube (R + 15 / 4) ⊆ tube ρ := tube_mono (by linarith [hRef.add_six_lt_radius])
  have hKb : box 2 (R + 7 / 2) ⊆ box 4 (R + 6) := fun x hx => by
    simp only [box, mem_setOf_eq] at hx ⊢; exact ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2]⟩
  exact (hG (tube (R + 15 / 4)) e c dv η (box_subset_tube (by linarith)) (isSmoothOn_mono hRef.frame_isSmoothOn (isOpen_tube _) hsub)
    (hRef.solvesOn.1.mono hsub) (hv1.mono hsub) hη (jetNormLeOn_mono (hjet L ρ e N c hRef).1 hKb (by norm_num) le_rfl)
    (jetNormLeOn_mono (hjet L ρ e N c hRef).2 hKb (by norm_num) le_rfl) hfη hmv).2

theorem exists_sliceCorrection_gaugeTransform_estimates [Fact GaugeActionExpansionBound] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact EquivariantJetBoxComparison] [Fact CoverCoordinateDeckProperties] [Fact LocalJetEstimates]
    [Fact NormalizedOneAddIsGaugeChart] [Fact FrameChangeActionProperties] {y : Fin 4 → ℝ} {δ R : ℝ} {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace} {εU CU : ℝ}
    (hMod : IsModelData y δ R z N₀) (hεU : 0 < εU) (hCU : 0 ≤ CU) (hu : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hU : ∀ L ρ e N c v, IsExactZeroNearModel y δ R εU z N₀ L ρ e N c → IsUnitaryPerturbedZero y δ R L ρ e N c v → mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ≤ εU →
      JetNormLeOn (annularBox 4 (R + 2) (R + 6)) 9 εU v → ∀ κ ξ, κ ≤ εU → IsBalancedSliceCorrection y R κ L ρ e c v ξ →
      integralJetNormSq (box 1 (R + 5)) 9 (v - infinitesimalGaugeAction e c ξ) ≤ CU * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ^ 2) ∧
      mixedIntegralJetNormSq (box 1 (R + 5)) 8 v + integralJetNormSq (box 1 (R + 5)) 9 ξ ≤ CU * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v)) :
    ∃ ε₀ > 0, ∃ C, 0 ≤ C ∧ ∀ L ρ e N c v κ ξ, IsExactZeroNearModel y δ R ε₀ z N₀ L ρ e N c → IsUnitaryPerturbedZero y δ R L ρ e N c v →
      mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ≤ ε₀ → JetNormLeOn (annularBox 4 (R + 2) (R + 6)) 9 ε₀ v → κ ≤ ε₀ →
      IsBalancedSliceCorrection y R κ L ρ e c v ξ →
      mixedIntegralJetNormSq (box 1 (R + 4)) 8 (fieldGaugeTransform e (normalizedOneAdd ∘ (-ξ)) (c + v) - c) ≤ C * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ^ 2) ∧
      integralJetNormSq (box 1 (R + 4)) 9 ξ ≤ C * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v) ∧
      ContDiffOn ℝ ∞ (fieldGaugeTransform e (normalizedOneAdd ∘ (-ξ)) (c + v) - c) (tube ρ) ∧
      IsDeckEquivariantField L ρ (typeIsotropy y) (fieldGaugeTransform e (normalizedOneAdd ∘ (-ξ)) (c + v) - c) := by
  obtain ⟨M, hM, hjet⟩ := exists_jetNormLeOn_of_isExactZeroNearModel hMod
  obtain ⟨η₀, hη₀, CG, hCG, hGE⟩ := (Fact.out : GaugeActionExpansionBound) (box 1 (R + 4)) (box 2 (R + 9 / 2)) (tube (R + 5)) M
    (compactNesting_box (by norm_num) (by linarith) (by linarith))
  obtain ⟨hNs, -, -, hNN, -⟩ := (Fact.out : NormalizedOneAddIsGaugeChart)
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = min (min εU 1) (min (1 / 10) (η₀ / (200 * (CU + 1)))) := ⟨_, rfl⟩
  have hε0 : 0 < ε₀ := by
    rw [hε₀]; exact lt_min (lt_min hεU one_pos) (lt_min (by norm_num) (by positivity))
  have hεU' : ε₀ ≤ εU := by rw [hε₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε₀ ≤ 1 := by rw [hε₀]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε10 : ε₀ ≤ 1 / 10 := by rw [hε₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hεη : ε₀ ≤ η₀ / (200 * (CU + 1)) := by rw [hε₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hεη' : 200 * (CU + 1) * ε₀ ≤ η₀ := by
    have := mul_le_mul_of_nonneg_left hεη (by positivity : (0 : ℝ) ≤ 200 * (CU + 1))
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  refine ⟨ε₀, hε0, 4 * 10 ^ 4 * CG * CU ^ 2 + 4 * CU + CU, by positivity, ?_⟩
  intro L ρ e N c v κ ξ hRef hPP hmix hjv hκ hSlc
  have hRρ : R + 6 < ρ := hRef.add_six_lt_radius
  have hm : L.mesh ≤ 1 / 10 := hRef.isCloseToModel.mesh_le.trans hε10
  have hκ0 : 0 ≤ κ := nonneg_of_slice hSlc
  have hN0 := mixedIntegralJetNormSq_nonneg (box 1 (R + 3)) 8 v
  have hO := isOpen_tube ρ
  have hc : ContDiffOn ℝ ∞ c (tube ρ) := hRef.solvesOn.1
  have hcv : ContDiffOn ℝ ∞ (c + v) (tube ρ) := hPP.solvesOn_add.1
  have hv : ContDiffOn ℝ ∞ v (tube ρ) := by
    refine (hcv.sub hc).congr fun x _ => ?_
    simp
  have hξ := hSlc.contDiffOn
  have hOc := (Fact.out : DeformationOperatorCalculus).2 e (tube ρ) N c hRef.frame_isSmoothOn hRef.isTubeBackground.contDiffOn_rhs hc hRef.isTubeBackground.map_groupAction
  have hOcv := (Fact.out : DeformationOperatorCalculus).2 e (tube ρ) N (c + v) hRef.frame_isSmoothOn hRef.isTubeBackground.contDiffOn_rhs hcv hRef.isTubeBackground.map_groupAction
  have hg1 : IsSmoothUnitaryOn (normalizedOneAdd ∘ (-ξ)) (tube ρ) := ⟨hNs.comp_contDiffOn hξ.neg, fun x _ => (hNN _).1⟩
  have hga : ContDiffOn ℝ ∞ (fieldGaugeTransform e (normalizedOneAdd ∘ (-ξ)) (c + v)) (tube ρ) := (hOcv.2.2.2.2.2 _ hg1).1
  have hinf : ContDiffOn ℝ ∞ (infinitesimalGaugeAction e c ξ) (tube ρ) := (hOc.2.2.2.2.1 ξ hξ).1
  have hv1 : ContDiffOn ℝ ∞ (fieldGaugeTransform e (normalizedOneAdd ∘ (-ξ)) (c + v) - c) (tube ρ) := hga.sub hc
  have hEv := ((Fact.out : DeformationOperatorDeckEquivariance) L ρ e N hRef.isTubeBackground).2 (typeIsotropy y) hu (c + v) hcv (isDeckEquivariantField_add hRef.isDeckEquivariantField hPP.isDeckEquivariantField)
  have hEq1 : IsDeckEquivariantField L ρ (typeIsotropy y) (fieldGaugeTransform e (normalizedOneAdd ∘ (-ξ)) (c + v)) :=
    (hEv.2.2.2.2.2.2.2.2 (typeIsotropy y) hu _ (isDeckGaugeIntertwiner_normalizedOneAdd_neg hu hξ hSlc.isDeckEquivariantGaugeAlgebra)).1
  obtain ⟨hP1, hright⟩ := hU L ρ e N c v (isExactZeroNearModel_mono hRef hεU') hPP (hmix.trans hεU')
    (jetNormLeOn_mono hjv subset_rfl le_rfl hεU') κ ξ (hκ.trans hεU') hSlc
  have hK5 := isCompact_box 1 (R + 5)
  have hK5O : box 1 (R + 5) ⊆ tube ρ := box_subset_tube (by linarith)
  have hfξ5 := NonlinearCompositionEstimate.integralJetNormSq_nonneg (box 1 (R + 5)) 9 ξ
  have hmv5 := mixedIntegralJetNormSq_nonneg (box 1 (R + 5)) 8 v
  have hCle : CU ≤ 4 * 10 ^ 4 * CG * CU ^ 2 + 4 * CU + CU := by
    have : 0 ≤ 4 * 10 ^ 4 * CG * CU ^ 2 := by positivity
    linarith
  refine ⟨?_, ?_, hv1, isDeckEquivariantField_sub hEq1 hRef.isDeckEquivariantField⟩
  rotate_left
  · have h1 := NonlinearCompositionEstimate.integralJetNormSq_mono_set hK5 hO hK5O (box_mono le_rfl (by linarith : R + 4 ≤ R + 5)) 9 hξ
    have h2 : integralJetNormSq (box 1 (R + 5)) 9 ξ ≤ CU * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v) := by linarith
    have h3 := mul_le_mul_of_nonneg_right hCle (by linarith : 0 ≤ κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v)
    linarith
  · have hξK' := integralJetNormSq_box_le_of_isDeckEquivariantGaugeAlgebra hu hξ hSlc.isDeckEquivariantGaugeAlgebra hm (ρ₂ := R + 9 / 2) (a := 2) (by linarith) (by norm_num) (by norm_num) 9
    have hvK' := (box_norms_le_of_isDeckEquivariantField hu hv hPP.isDeckEquivariantField hm (ρ₂ := R + 9 / 2) (a := 2) (by linarith) (by norm_num) (by norm_num) 8).1
    have hξm := NonlinearCompositionEstimate.integralJetNormSq_mono_set hK5 hO hK5O (box_mono le_rfl (by linarith : R + 9 / 2 ≤ R + 5)) 9 hξ
    have hvm := mixedIntegralJetNormSq_mono_set hK5 hO hK5O (box_mono le_rfl (by linarith : R + 9 / 2 ≤ R + 5)) 8 hv
    have hS : integralJetNormSq (box 2 (R + 9 / 2)) 9 ξ + mixedIntegralJetNormSq (box 2 (R + 9 / 2)) 8 v ≤
        100 * CU * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v) := by linarith
    have hS0 : 0 ≤ integralJetNormSq (box 2 (R + 9 / 2)) 9 ξ + mixedIntegralJetNormSq (box 2 (R + 9 / 2)) 8 v :=
      add_nonneg (NonlinearCompositionEstimate.integralJetNormSq_nonneg _ _ _) (mixedIntegralJetNormSq_nonneg _ _ _)
    have hsum : κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ≤ 2 * ε₀ := by linarith
    have hη1 : 100 * CU * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v) ≤ η₀ := by
      have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 100 * CU); linarith
    have hK'O : box 2 (R + 9 / 2) ⊆ tube ρ := box_subset_tube (by linarith)
    have hK'4 : box 2 (R + 9 / 2) ⊆ box 4 (R + 6) := box_mono (by norm_num) (by linarith)
    obtain ⟨hje, hjc⟩ := hjet L ρ e N c (isExactZeroNearModel_mono hRef hε1)
    have hGE1 := (hGE (tube ρ) e c v (-ξ) hK'O hRef.frame_isSmoothOn hc hv hξ.neg (jetNormLeOn_mono hje hK'4 (by norm_num) le_rfl)
      (jetNormLeOn_mono hjc hK'4 (by norm_num) le_rfl) (by rw [integralJetNormSq_neg]; linarith [mixedIntegralJetNormSq_nonneg (box 2 (R + 9 / 2)) 8 v])
      (by linarith [NonlinearCompositionEstimate.integralJetNormSq_nonneg (box 2 (R + 9 / 2)) 9 ξ])).1
    rw [integralJetNormSq_neg] at hGE1
    have hinfn : ContDiffOn ℝ ∞ (infinitesimalGaugeAction e c (-ξ)) (tube ρ) := (hOc.2.2.2.2.1 (-ξ) hξ.neg).1
    have hr : ContDiffOn ℝ ∞ (fieldGaugeTransform e (normalizedOneAdd ∘ (-ξ)) (c + v) - c - v - infinitesimalGaugeAction e c (-ξ)) (tube ρ) :=
      ((hga.sub hc).sub hv).sub hinfn
    have hp : ContDiffOn ℝ ∞ (v - infinitesimalGaugeAction e c ξ) (tube ρ) := hv.sub hinf
    have hdec : fieldGaugeTransform e (normalizedOneAdd ∘ (-ξ)) (c + v) - c =
        (fieldGaugeTransform e (normalizedOneAdd ∘ (-ξ)) (c + v) - c - v - infinitesimalGaugeAction e c (-ξ)) + (v - infinitesimalGaugeAction e c ξ) := by
      rw [infinitesimalGaugeAction_neg]; abel
    have hK4 := isCompact_box 1 (R + 4)
    have hK4O : box 1 (R + 4) ⊆ tube ρ := box_subset_tube (by linarith)
    have hadd := mixedIntegralJetNormSq_add_le hK4 hO hK4O 8 hr hp
    rw [← hdec] at hadd
    have hp1 := mixedIntegralJetNormSq_le_two_mul_integralJetNormSq hK4 hO hK4O 8 hp
    have hp2 := NonlinearCompositionEstimate.integralJetNormSq_mono_set hK5 hO hK5O (box_mono le_rfl (by linarith : R + 4 ≤ R + 5)) 9 hp
    have hsq : (integralJetNormSq (box 2 (R + 9 / 2)) 9 ξ + mixedIntegralJetNormSq (box 2 (R + 9 / 2)) 8 v) ^ 2 ≤
        (100 * CU * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v)) ^ 2 := pow_le_pow_left₀ hS0 hS 2
    have hκ1 : κ ≤ 1 := hκ.trans hε1
    have hsq2 : (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v) ^ 2 ≤ 2 * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ^ 2) := by
      nlinarith
    have hr2 : CG * (integralJetNormSq (box 2 (R + 9 / 2)) 9 ξ + mixedIntegralJetNormSq (box 2 (R + 9 / 2)) 8 v) ^ 2 ≤
        CG * (10 ^ 4 * CU ^ 2 * (2 * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ^ 2))) := by
      refine mul_le_mul_of_nonneg_left (hsq.trans ?_) hCG
      have : (100 * CU * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v)) ^ 2 =
          10 ^ 4 * CU ^ 2 * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hsq2 (by positivity)
    have hfin : mixedIntegralJetNormSq (box 1 (R + 4)) 8 (fieldGaugeTransform e (normalizedOneAdd ∘ (-ξ)) (c + v) - c) ≤
        (4 * 10 ^ 4 * CG * CU ^ 2 + 4 * CU) * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ^ 2) := by linarith
    have hnn : 0 ≤ κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ^ 2 := by positivity
    linarith [mul_nonneg hCU hnn]

end TruncatedGaugeCorrection
end MonopoleEquations
