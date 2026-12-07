import MonopoleEquations.ThinTubeGluing.UnitaryPerturbationJetNormBounds
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.UnitaryPerturbationJetBounds
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

theorem setIntegral_le_mul_setIntegral_of_le_mul {F G : RealFourSpace → ℝ} {K : Set RealFourSpace} (hK : IsCompact K) (hG : IntegrableOn G K)
    (hF : ∀ x, 0 ≤ F x) (a : ℝ) (h : ∀ x ∈ K, F x ≤ a * G x) : ∫ x in K, F x ≤ a * ∫ x in K, G x := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall hF) (hG.const_mul a) ?_
  exact (ae_restrict_iff' hK.isClosed.measurableSet).2 (Eventually.of_forall h)

theorem contDiffOn_firstOrderOp {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
    [NormedSpace ℝ W'] {U : Set RealFourSpace} (hU : IsOpen U) {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'}
    {b : RealFourSpace → W →L[ℝ] W'} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) {f : RealFourSpace → W}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (firstOrderOp a b f) U :=
  (ha.clm_apply (hf.fderiv_of_isOpen hU (by simp))).add (hb.clm_apply hf)

theorem contDiffOn_adjointConnection {U : Set RealFourSpace} {A : GaugePotential 2 2} (h : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (adjointConnection A) U := by
  refine contDiffOn_pi.2 fun i => ?_
  have hi : ContDiffOn ℝ ∞ (fun x => A x i) U := (piLpProj GaugeAlgebra i).contDiff.comp_contDiffOn h
  exact (InfinitesimalGaugeAlgebra.bracket : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra).contDiff.comp_contDiffOn hi

theorem inner_adjointConnection_apply_self (A : GaugePotential 2 2) (x : RealFourSpace) (i : Fin 4) (w : GaugeAlgebra) : ⟪adjointConnection A x i w, w⟫ = 0 := by
  have h := InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket (A x i) w w
  have h3 := real_inner_comm (InfinitesimalGaugeAlgebra.bracket (A x i) w) w
  show ⟪InfinitesimalGaugeAlgebra.bracket (A x i) w, w⟫ = 0
  linarith

def injectivityDomain (R : ℝ) : Set RealFourSpace := {x | |x 1| < 1 ∧ |x 3| < 1 ∧ R + 1 / 4 < threeHalvesRadius x ∧ threeHalvesRadius x < R + 3 / 4}

theorem isOpen_nonempty_subset_box_and_radius_bounds [hC : Fact CoverCoordinateDeckProperties] (R : ℝ) (hR : 0 ≤ R) : IsOpen (injectivityDomain R) ∧ (injectivityDomain R).Nonempty ∧
    injectivityDomain R ⊆ box 2 (R + 5) ∧ ∀ x ∈ injectivityDomain R, R + 1 / 4 < threeHalvesRadius x ∧ threeHalvesRadius x < R + 3 / 4 := by
  obtain ⟨-, -, -, -, -, h6, h7, -⟩ := hC.out
  have c1 : Continuous fun x : RealFourSpace => x 1 := (EuclideanSpace.proj (1 : Fin 4) : RealFourSpace →L[ℝ] ℝ).continuous
  have c3 : Continuous fun x : RealFourSpace => x 3 := (EuclideanSpace.proj (3 : Fin 4) : RealFourSpace →L[ℝ] ℝ).continuous
  refine ⟨?_, ?_, ?_, fun x hx => ⟨hx.2.2.1, hx.2.2.2⟩⟩
  · show IsOpen ({x : RealFourSpace | |x 1| < 1} ∩ ({x : RealFourSpace | |x 3| < 1} ∩
      ({x : RealFourSpace | R + 1 / 4 < threeHalvesRadius x} ∩ {x : RealFourSpace | threeHalvesRadius x < R + 3 / 4})))
    exact (isOpen_lt c1.abs continuous_const).inter ((isOpen_lt c3.abs continuous_const).inter
      ((isOpen_lt continuous_const continuous_threeHalvesRadius).inter (isOpen_lt continuous_threeHalvesRadius continuous_const)))
  · set t : ℝ := (R + 1 / 2) ^ (2 / 3 : ℝ) with ht
    have ht0 : 0 ≤ t := Real.rpow_nonneg (by linarith) _
    obtain ⟨p1, p2, p3⟩ := h7 (t : ℂ) 0 0
    have hs : threeHalvesRadius (ofCoords (t : ℂ) 0 0) = R + 1 / 2 := by
      rw [(h6 _).1, p1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0, ht,
        ← Real.rpow_mul (by linarith)]
      norm_num
    refine ⟨ofCoords (t : ℂ) 0 0, ?_⟩
    simp only [injectivityDomain, mem_ofPred_eq, p2, p3, hs, abs_zero]
    refine ⟨by norm_num, by norm_num, by linarith, by linarith⟩
  · intro x hx
    simp only [injectivityDomain, box, mem_ofPred_eq] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2.2]⟩

theorem exists_injective_gaugeAction_pullback [hUA : Fact RotatingSeedSliceProperties] : ∃ δ₂ > 0, ∀ {δ : ℝ}, δ ≤ δ₂ → ∀ {y : Fin 4 → ℝ} {R : ℝ}
    {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace}, IsModelData y δ R z N₀ →
    ∀ x, R ≤ threeHalvesRadius x → threeHalvesRadius x ≤ R + 6 → Function.Injective (infinitesimalRepresentation.flip ((pullback z x).snd)) := by
  obtain ⟨δ₁, hδ₁, K, hK, hU⟩ := hUA.out
  refine ⟨δ₁, hδ₁, fun {δ} hδ {y R z N₀} hM x h1 h2 => ?_⟩
  obtain ⟨-, -, -, -, -, hinj, -⟩ := hU y hM.mem_positiveClassTypes
  have hw : ‖(pullback z x).snd - rotatingSeedOfType y x‖ < δ₁ := (hM.norm_sub_rotatingSeed_lt x h1 h2).trans_le hδ
  intro ξ η hξη
  have hξη' : infinitesimalRepresentation ξ ((pullback z x).snd) = infinitesimalRepresentation η ((pullback z x).snd) := hξη
  have e : infinitesimalRepresentation (ξ - η) (rotatingSeedOfType y x + ((pullback z x).snd - rotatingSeedOfType y x)) = 0 := by
    rw [add_sub_cancel, map_sub, sub_apply, sub_eq_zero]; exact hξη'
  have := (hinj x _ hw (ξ - η)).1
  rw [e, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem exists_integralJetNormSq_le_covariantDeriv_add_gaugeAction [hCP : Fact CovariantCoercivityEstimate] [Fact CoverCoordinateDeckProperties] [Fact RotatingSeedSliceProperties] : ∃ δ₂ > 0, ∀ {δ : ℝ}, δ ≤ δ₂ →
    ∀ {y : Fin 4 → ℝ} {R : ℝ} {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace}, IsModelData y δ R z N₀ →
    ∃ Cp, 0 ≤ Cp ∧ ∀ ξ : RealFourSpace → GaugeAlgebra, ContDiffOn ℝ ∞ ξ (tube (R + 6)) →
      integralJetNormSq (box 1 (R + 4)) 9 ξ ≤ Cp * (integralJetNormSq (box 2 (R + 5)) 8 (covariantDeriv branchedCoverMetric.orthonormalFrame (adjointConnection (potentialPart (pullback z))) ξ) +
        integralJetNormSq (box 2 (R + 5)) 0 (fun x => infinitesimalRepresentation (ξ x) ((pullback z x).snd))) := by
  obtain ⟨δ₂, hδ₂, hI⟩ := exists_injective_gaugeAction_pullback
  refine ⟨δ₂, hδ₂, fun {δ} hδ {y R z N₀} hM => ?_⟩
  have hR : 0 ≤ R := by linarith [hM.two_le_radius]
  have hZ : ContDiff ℝ ∞ (pullback z) := contDiff_pullback hM.contDiff_field
  have hU := isOpen_tube (R + 6)
  have nest : CompactNesting (box 1 (R + 4)) (box 2 (R + 5)) (tube (R + 6)) :=
    (isCompact_and_convex_and_compactNesting_box 1 (R + 4)).2.2 2 (R + 5) (R + 6) (by norm_num) (by linarith) (by linarith)
  have hA : ContDiffOn ℝ ∞ (potentialPart (pullback z)) (tube (R + 6)) :=
    ((orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp hZ).contDiffOn
  have hb : ContDiffOn ℝ ∞ (fun x => infinitesimalRepresentation.flip ((pullback z x).snd)) (tube (R + 6)) :=
    (infinitesimalRepresentation.flip.contDiff.comp ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp hZ)).contDiffOn
  obtain ⟨O1, O2, O3, O4⟩ := isOpen_nonempty_subset_box_and_radius_bounds R hR
  obtain ⟨Cp, hCp, H⟩ := hCP.out GaugeAlgebra MatterSpace (box 1 (R + 4)) (box 2 (R + 5)) (tube (R + 6)) (injectivityDomain R) 8 branchedCoverMetric.orthonormalFrame
    (adjointConnection (potentialPart (pullback z))) (fun x => infinitesimalRepresentation.flip ((pullback z x).snd)) nest (isCompact_and_convex_and_compactNesting_box 2 (R + 5)).2.1 (isSmoothOn_orthonormalFrame_of_isOpen _ hU)
    (contDiffOn_adjointConnection hA) (fun x _ i w => inner_adjointConnection_apply_self _ x i w) hb O1 O2 O3
    (fun x hx => hI hδ hM x (by linarith [(O4 x hx).1]) (by linarith [(O4 x hx).2]))
  exact ⟨Cp, hCp, fun ξ hξ => H ξ hξ⟩

set_option maxHeartbeats 1600000 in
theorem exists_integralJetNormSq_le_mul_of_annularBox_le [Fact CovariantCoercivityEstimate] [hUA : Fact RotatingSeedSliceProperties] [hMB : Fact JetProductRuleBound] [hRB : Fact ExactZeroUniformBounds] [Fact EquivariantJetBoxComparison]
    [Fact FrameChangeActionProperties] [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] :
    ∃ δ₂ > 0, ∀ {δ : ℝ}, δ ≤ δ₂ → ∀ {y : Fin 4 → ℝ} {R : ℝ} {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace},
    IsModelData y δ R z N₀ → ∃ ε₀ > 0, ∃ C, 0 ≤ C ∧ ∀ {L : DeckLattice} {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace}
      {c v : RealFourSpace → FieldSpace} {κ : ℝ} {ξ : RealFourSpace → GaugeAlgebra} (B : ℝ), IsSmallUnitaryPerturbation y δ R z N₀ ε₀ L ρ e N c v κ ξ →
      integralJetNormSq (box 1 (R + 5)) 9 (v - infinitesimalGaugeAction e c ξ) ≤ B → mixedIntegralJetNormSq (box 1 (R + 5)) 8 v ≤ B →
      integralJetNormSq (annularBox 1 (R + 9 / 4) (R + 5)) 9 ξ ≤ B → integralJetNormSq (box 1 (R + 5)) 9 ξ ≤ C * B := by
  obtain ⟨δ₂, hδ₂, hCP⟩ := exists_integralJetNormSq_le_covariantDeriv_add_gaugeAction
  obtain ⟨δ₁', -, K₁', -, hUy⟩ := hUA.out
  refine ⟨δ₂, hδ₂, fun {δ} hδ {y R z N₀} hM => ?_⟩
  have hu : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) := (hUy y hM.mem_positiveClassTypes).2.1
  have hZ : ContDiff ℝ ∞ (pullback z) := contDiff_pullback hM.contDiff_field
  obtain ⟨Cp, hCp, HCP⟩ := hCP hδ hM
  obtain ⟨Cm, hCm, HM⟩ := hMB.out GaugeAlgebra (CotangentTensor GaugeAlgebra) 8
  set θ' : ℝ := 1 / (800 * (Cp * Cm + 1)) with hθ'
  have hθ'0 : 0 < θ' := by positivity
  obtain ⟨θ, hθ, CR, HR⟩ := hRB.out y δ R z N₀ θ' hM hθ'0
  set r2 : ℝ := ‖(infinitesimalRepresentation : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace)‖ ^ 2 with hr2
  have hr20 : 0 ≤ r2 := by positivity
  set ε₀ : ℝ := min θ (min (1 / 10) (1 / (800 * (Cp * r2 + 1)))) with hε₀
  have e0 : 0 < ε₀ := by positivity
  have eθ : ε₀ ≤ θ := min_le_left _ _
  have e1 : ε₀ ≤ 1 / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have e2 : ε₀ ≤ 1 / (800 * (Cp * r2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have sθ : 200 * Cp * (Cm * θ' ^ 2) ≤ 1 / 4 := by
    have h1 : (Cp * Cm + 1) * θ' = 1 / 800 := by rw [hθ']; field_simp
    have h2 : θ' ≤ 1 := by
      rw [hθ', div_le_one (by positivity)]; nlinarith [mul_nonneg hCp hCm]
    have h3 : Cp * Cm * θ' ≤ 1 / 800 := by nlinarith [mul_nonneg hCp hCm]
    have h4 : Cp * Cm * θ' ^ 2 ≤ Cp * Cm * θ' := by
      have := mul_nonneg hCp hCm
      have : θ' ^ 2 ≤ θ' := by nlinarith
      nlinarith
    nlinarith
  have sε : 200 * Cp * (r2 * ε₀ ^ 2) ≤ 1 / 4 := by
    have h1 : (Cp * r2 + 1) * (1 / (800 * (Cp * r2 + 1))) = 1 / 800 := by field_simp
    have h3 : Cp * r2 * ε₀ ≤ 1 / 800 := by
      have := mul_nonneg hCp hr20
      have : (Cp * r2 + 1) * ε₀ ≤ (Cp * r2 + 1) * (1 / (800 * (Cp * r2 + 1))) :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
      nlinarith
    have h4 : Cp * r2 * ε₀ ^ 2 ≤ Cp * r2 * ε₀ := by
      have := mul_nonneg hCp hr20
      have : ε₀ ^ 2 ≤ ε₀ := by nlinarith
      nlinarith
    nlinarith
  refine ⟨ε₀, e0, 2400 * Cp + 2, by positivity, ?_⟩
  intro L ρ e N c v κ ξ B h hp hv hJ
  have hρ := h.add_six_lt_radius
  have hmesh : L.mesh ≤ 1 / 10 := h.mesh_le.trans e1
  have hUo := isOpen_tube ρ
  obtain ⟨-, -, -, a, b, ha, hb, hja, hjb, hcov⟩ := HR L ρ e N c (isExactZeroNearModel_mono h.isExactZeroNearModel eθ)
  have hξ := h.isBalancedSliceCorrection.contDiffOn
  have hvs := h.contDiffOn_perturbation
  set p := v - infinitesimalGaugeAction e c ξ with hpdef
  have hps : ContDiffOn ℝ ∞ p (tube ρ) := h.contDiffOn_sub_infinitesimalGaugeAction
  set K' := box 2 (R + 5) with hK'
  have cK' : IsCompact K' := isCompact_box _ _
  have sK' : K' ⊆ tube ρ := box_subset_tube_of_lt (by linarith)
  have sK'4 : K' ⊆ box 4 (R + 6) := box_mono (by norm_num) (by linarith)
  have Pξ : integralJetNormSq K' 9 ξ ≤ 100 * integralJetNormSq (box 1 (R + 5)) 9 ξ :=
    integralJetNormSq_box_le_of_isDeckEquivariantGaugeAlgebra hu hξ h.isBalancedSliceCorrection.isDeckEquivariantGaugeAlgebra hmesh (by linarith) (by norm_num) (by norm_num) 9
  have Pp : integralJetNormSq K' 9 p ≤ 100 * integralJetNormSq (box 1 (R + 5)) 9 p :=
    integralJetNormSq_box_le_of_isDeckEquivariantField hu hps (h.isDeckEquivariantField_sub hu) hmesh (by linarith) (by norm_num) (by norm_num) 9
  have PvA : integralJetNormSq K' 8 (potentialPart v) ≤ 100 * integralJetNormSq (box 1 (R + 5)) 8 (potentialPart v) :=
    integralJetNormSq_box_potentialPart_le hu hvs h.isUnitaryPerturbedZero.isDeckEquivariantField hmesh (by linarith) (by norm_num) (by norm_num) 8
  have PvΦ : integralJetNormSq K' 9 (spinorPart v) ≤ 100 * integralJetNormSq (box 1 (R + 5)) 9 (spinorPart v) :=
    integralJetNormSq_box_spinorPart_le hu hvs h.isUnitaryPerturbedZero.isDeckEquivariantField hmesh (by linarith) (by norm_num) (by norm_num) 9
  have hmix : integralJetNormSq (box 1 (R + 5)) 8 (potentialPart v) + integralJetNormSq (box 1 (R + 5)) 9 (spinorPart v) ≤ B := hv
  have nA := integralJetNormSq_nonneg (box 1 (R + 5)) 8 (potentialPart v)
  have nΦ := integralJetNormSq_nonneg (box 1 (R + 5)) 9 (spinorPart v)
  have hpA : ContDiffOn ℝ ∞ (potentialPart p) (tube ρ) := (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hps
  have hvA : ContDiffOn ℝ ∞ (potentialPart v) (tube ρ) := (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hvs
  have hpΦ : ContDiffOn ℝ ∞ (spinorPart p) (tube ρ) := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hps
  have hvΦ : ContDiffOn ℝ ∞ (spinorPart v) (tube ρ) := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hvs
  have hop : ContDiffOn ℝ ∞ (firstOrderOp a b ξ) (tube ρ) := contDiffOn_firstOrderOp hUo ha hb hξ
  have hw : ContDiffOn ℝ ∞ (fun x => (pullback z x).snd - (c x).snd) (tube ρ) :=
    ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp hZ).contDiffOn.sub
      ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn h.contDiffOn_exactZero)
  have hρw : ContDiffOn ℝ ∞ (fun x => infinitesimalRepresentation (ξ x) ((pullback z x).snd - (c x).snd)) (tube ρ) :=
    (infinitesimalRepresentation.contDiff.comp_contDiffOn hξ).clm_apply hw
  have pA : integralJetNormSq K' 8 (potentialPart p) ≤ integralJetNormSq K' 9 p := by
    have h1 := integralJetNormSq_comp_clm_le (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) hUo hps cK' sK' 8
    have h2 := integralJetNormSq_mono_order hUo hps cK' sK' (show 8 ≤ 9 by norm_num)
    have h3 : ‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ ^ 2 ≤ 1 := by nlinarith [norm_orthogonalSumFst_le_one (α := CotangentTensor GaugeAlgebra) (β := MatterSpace), norm_nonneg (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace)]
    have h4 := integralJetNormSq_nonneg K' 8 p
    have : integralJetNormSq K' 8 (potentialPart p) ≤ ‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ ^ 2 * integralJetNormSq K' 8 p := h1
    nlinarith
  have pΦ : integralJetNormSq K' 0 (spinorPart p) ≤ integralJetNormSq K' 9 p := by
    have h1 := integralJetNormSq_comp_clm_le (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace) hUo hps cK' sK' 0
    have h2 := integralJetNormSq_mono_order hUo hps cK' sK' (show 0 ≤ 9 by norm_num)
    have h3 : ‖orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace‖ ^ 2 ≤ 1 := by nlinarith [norm_orthogonalSumSnd_le_one (α := CotangentTensor GaugeAlgebra) (β := MatterSpace), norm_nonneg (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace)]
    have h4 := integralJetNormSq_nonneg K' 0 p
    have : integralJetNormSq K' 0 (spinorPart p) ≤ ‖orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace‖ ^ 2 * integralJetNormSq K' 0 p := h1
    nlinarith
  have vΦ : integralJetNormSq K' 0 (spinorPart v) ≤ integralJetNormSq K' 9 (spinorPart v) := integralJetNormSq_mono_order hUo hvΦ cK' sK' (by norm_num)
  have ξ0 : integralJetNormSq K' 0 ξ ≤ integralJetNormSq K' 9 ξ := integralJetNormSq_mono_order hUo hξ cK' sK' (by norm_num)
  have X1e : integralJetNormSq K' 8 (covariantDeriv branchedCoverMetric.orthonormalFrame (adjointConnection (potentialPart (pullback z))) ξ) =
      integralJetNormSq K' 8 (fun x => (potentialPart p x - potentialPart v x) + firstOrderOp a b ξ x) := by
    refine integralJetNormSq_congr hUo cK' sK' (fun x hx => ?_) 8
    have h1 := hcov ξ x hx
    have e1' : potentialPart p x = potentialPart v x - (-covariantDeriv e (adjointConnection (potentialPart c)) ξ x) :=
      map_sub (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) (v x) (infinitesimalGaugeAction e c ξ x)
    show covariantDeriv branchedCoverMetric.orthonormalFrame (adjointConnection (potentialPart (pullback z))) ξ x = (potentialPart p x - potentialPart v x) + firstOrderOp a b ξ x
    rw [e1', h1]; abel
  have X1b : integralJetNormSq K' 8 (fun x => (potentialPart p x - potentialPart v x) + firstOrderOp a b ξ x) ≤
      4 * integralJetNormSq K' 8 (potentialPart p) + 4 * integralJetNormSq K' 8 (potentialPart v) + 2 * integralJetNormSq K' 8 (firstOrderOp a b ξ) := by
    have h1 := integralJetNormSq_add_le (f := fun x => potentialPart p x - potentialPart v x) (g := firstOrderOp a b ξ) hUo (hpA.sub hvA) hop cK' sK' 8
    have h2 := integralJetNormSq_sub_le (f := potentialPart p) (g := potentialPart v) hUo hpA hvA cK' sK' 8
    linarith
  have Opb : integralJetNormSq K' 8 (firstOrderOp a b ξ) ≤ Cm * θ' ^ 2 * integralJetNormSq K' 9 ξ := by
    unfold integralJetNormSq
    refine setIntegral_le_mul_setIntegral_of_le_mul cK' (integrableOn_jetNormSq hUo hξ cK' sK' 9) (jetNormSq_nonneg 8 _) _ fun x hx => ?_
    exact (HM (tube ρ) θ' ξ x hUo (sK' hx) hξ).2 a b ha hb
      (fun j hj => ⟨hja x (sK'4 hx) j hj, hjb x (sK'4 hx) j hj⟩)
  have X2e : integralJetNormSq K' 0 (fun x => infinitesimalRepresentation (ξ x) ((pullback z x).snd)) =
      integralJetNormSq K' 0 (fun x => (spinorPart v x - spinorPart p x) + infinitesimalRepresentation (ξ x) ((pullback z x).snd - (c x).snd)) := by
    refine integralJetNormSq_congr hUo cK' sK' (fun x _ => ?_) 0
    have e2' : spinorPart p x = spinorPart v x - infinitesimalRepresentation (ξ x) ((c x).snd) :=
      map_sub (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace) (v x) (infinitesimalGaugeAction e c ξ x)
    show infinitesimalRepresentation (ξ x) ((pullback z x).snd) = (spinorPart v x - spinorPart p x) + infinitesimalRepresentation (ξ x) ((pullback z x).snd - (c x).snd)
    rw [e2', map_sub]; abel
  have X2b : integralJetNormSq K' 0 (fun x => (spinorPart v x - spinorPart p x) + infinitesimalRepresentation (ξ x) ((pullback z x).snd - (c x).snd)) ≤
      4 * integralJetNormSq K' 0 (spinorPart v) + 4 * integralJetNormSq K' 0 (spinorPart p) +
        2 * integralJetNormSq K' 0 (fun x => infinitesimalRepresentation (ξ x) ((pullback z x).snd - (c x).snd)) := by
    have h1 := integralJetNormSq_add_le (f := fun x => spinorPart v x - spinorPart p x)
      (g := fun x => infinitesimalRepresentation (ξ x) ((pullback z x).snd - (c x).snd)) hUo (hvΦ.sub hpΦ) hρw cK' sK' 0
    have h2 := integralJetNormSq_sub_le (f := spinorPart v) (g := spinorPart p) hUo hvΦ hpΦ cK' sK' 0
    linarith
  have Rb : integralJetNormSq K' 0 (fun x => infinitesimalRepresentation (ξ x) ((pullback z x).snd - (c x).snd)) ≤ r2 * ε₀ ^ 2 * integralJetNormSq K' 0 ξ := by
    unfold integralJetNormSq
    refine setIntegral_le_mul_setIntegral_of_le_mul cK' (integrableOn_jetNormSq hUo hξ cK' sK' 0) (jetNormSq_nonneg 0 _) _ fun x hx => ?_
    rw [jetNormSq_zero, jetNormSq_zero]
    have hn : ‖c x - pullback z x‖ ≤ ε₀ := by
      have := h.isExactZeroNearModel.jetNormLeOn_sub_pullback x (sK'4 hx) 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero] at this
    have hwn : ‖(pullback z x).snd - (c x).snd‖ ≤ ε₀ := by
      have : (pullback z x).snd - (c x).snd = orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace (pullback z x - c x) :=
        (map_sub (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace) (pullback z x) (c x)).symm
      rw [this, ← norm_neg, ← map_neg, neg_sub]
      exact (WithLp.norm_snd_le (x := c x - pullback z x)).trans hn
    have hb1 : ‖infinitesimalRepresentation (ξ x) ((pullback z x).snd - (c x).snd)‖ ≤ ‖(infinitesimalRepresentation : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace)‖ * ‖ξ x‖ * ε₀ := by
      refine ((infinitesimalRepresentation (ξ x)).le_opNorm _).trans ?_
      refine (mul_le_mul (infinitesimalRepresentation.le_opNorm (ξ x)) hwn (norm_nonneg _) (by positivity))
    have h0 := norm_nonneg (infinitesimalRepresentation (ξ x) ((pullback z x).snd - (c x).snd))
    calc ‖infinitesimalRepresentation (ξ x) ((pullback z x).snd - (c x).snd)‖ ^ 2 ≤ (‖(infinitesimalRepresentation : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace)‖ * ‖ξ x‖ * ε₀) ^ 2 :=
          pow_le_pow_left₀ h0 hb1 2
      _ = r2 * ε₀ ^ 2 * ‖ξ x‖ ^ 2 := by rw [hr2]; ring
  have hcp := HCP ξ (hξ.mono (tube_mono hρ.le))
  rw [X1e, X2e] at hcp
  have hY1 : integralJetNormSq (box 1 (R + 5)) 9 ξ ≤ integralJetNormSq (box 1 (R + 4)) 9 ξ + integralJetNormSq (annularBox 1 (R + 9 / 4) (R + 5)) 9 ξ :=
    integralJetNormSq_le_add_of_subset_union hUo hξ (isCompact_box _ _) (isCompact_annularBox _ _ _) (box_subset_tube_of_lt (by linarith))
      (annularBox_subset_box.trans (box_subset_tube_of_lt (by linarith))) (box_subset_box_union_annularBox (by linarith)) 9
  set Y := integralJetNormSq (box 1 (R + 5)) 9 ξ with hYdef
  have nY : 0 ≤ Y := integralJetNormSq_nonneg _ _ _
  have nB : 0 ≤ B := le_trans (integralJetNormSq_nonneg _ _ _) hJ
  have hsum : integralJetNormSq K' 8 (fun x => (potentialPart p x - potentialPart v x) + firstOrderOp a b ξ x) +
      integralJetNormSq K' 0 (fun x => (spinorPart v x - spinorPart p x) + infinitesimalRepresentation (ξ x) ((pullback z x).snd - (c x).snd)) ≤
      1200 * B + 200 * (Cm * θ' ^ 2 + r2 * ε₀ ^ 2) * Y := by
    have q1 : Cm * θ' ^ 2 * integralJetNormSq K' 9 ξ ≤ Cm * θ' ^ 2 * (100 * Y) :=
      mul_le_mul_of_nonneg_left Pξ (by positivity)
    have q2 : r2 * ε₀ ^ 2 * integralJetNormSq K' 0 ξ ≤ r2 * ε₀ ^ 2 * (100 * Y) :=
      mul_le_mul_of_nonneg_left (ξ0.trans Pξ) (by positivity)
    nlinarith
  have hT : integralJetNormSq (box 1 (R + 4)) 9 ξ ≤ 1200 * Cp * B + Y / 2 := by
    have q := mul_le_mul_of_nonneg_left hsum hCp
    have q3 : 200 * Cp * (Cm * θ' ^ 2 + r2 * ε₀ ^ 2) * Y ≤ 1 / 2 * Y :=
      mul_le_mul_of_nonneg_right (by linarith) nY
    nlinarith
  nlinarith

end MonopoleEquations.UnitaryPerturbationJetBounds
