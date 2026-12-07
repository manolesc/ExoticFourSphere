import MonopoleEquations.ThinTubeGluing.RadialCutoffSpinorCorrection
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TruncatedGaugeCorrection

def superpositionOperator (Ze : RealFourSpace × MatterSpace → GaugeAlgebra) (y : Fin 4 → ℝ) (R : ℝ) (z : ℂ → FieldSpace) (p : RealFourSpace × MatterSpace × MatterSpace) : GaugeAlgebra :=
  shiftedRadialCutoff R p.1 • (Ze (p.1, (pullback z p.1).snd - rotatingSeedOfType y p.1 + p.2.1 + p.2.2) - Ze (p.1, (pullback z p.1).snd - rotatingSeedOfType y p.1 + p.2.1))

theorem isCompact_annularBox [Fact CoverCoordinateDeckProperties] (a ρ₁ ρ₂ : ℝ) : IsCompact (annularBox a ρ₁ ρ₂) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties); exact (h a ρ₁ ρ₂).1

theorem compactNesting_annularBox [Fact CoverCoordinateDeckProperties] {a ρ₁ ρ₂ a' ρ₁' ρ₂' : ℝ} {U : Set RealFourSpace} (h1 : a < a') (h2 : ρ₁' < ρ₁)
    (h3 : ρ₂ < ρ₂') (hU : IsOpen U) (hsub : annularBox a' ρ₁' ρ₂' ⊆ U) :
    CompactNesting (annularBox a ρ₁ ρ₂) (annularBox a' ρ₁' ρ₂') U := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (h a ρ₁ ρ₂).2 a' ρ₁' ρ₂' U h1 h2 h3 hU hsub

theorem contDiff_pullback_snd [Fact CoverCoordinateDeckProperties] {z : ℂ → FieldSpace} (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun x => (pullback z x).snd) := by
  obtain ⟨-, -, -, -, -, -, -, -, hpz, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp (hz.comp hpz)

theorem contDiffOn_superpositionOperator [Fact CoverCoordinateDeckProperties] {y : Fin 4 → ℝ} {δ₁ K : ℝ} {Ze : RealFourSpace × MatterSpace → GaugeAlgebra} (hA : SeedSliceProperties y δ₁ K Ze)
    {δ R : ℝ} {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace} (hMod : IsModelData y δ R z N₀) (hδ : δ ≤ δ₁ / 3) :
    ContDiffOn ℝ ∞ (superpositionOperator Ze y R z)
      ({x | R < threeHalvesRadius x ∧ threeHalvesRadius x < R + 6} ×ˢ ball (0 : MatterSpace) (δ₁ / 3) ×ˢ ball (0 : MatterSpace) (δ₁ / 3)) := by
  obtain ⟨-, -, -, -, hss, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hR : 0 ≤ R := by linarith [hMod.two_le_radius]
  set S := {x | R < threeHalvesRadius x ∧ threeHalvesRadius x < R + 6} ×ˢ ball (0 : MatterSpace) (δ₁ / 3) ×ˢ ball (0 : MatterSpace) (δ₁ / 3)
  have hpz : ∀ p ∈ S, planeComplexCoord p.1 ≠ 0 := fun p hp => complexCoord_ne_zero (lt_of_le_of_lt hR hp.1.1)
  have hsub : Prod.fst '' S ⊆ {x | planeComplexCoord x ≠ 0} := by rintro _ ⟨p, hp, rfl⟩; exact hpz p hp
  have hfst : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace × MatterSpace => p.1) S := contDiffOn_fst
  have hA1 : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace × MatterSpace => (pullback z p.1).snd - rotatingSeedOfType y p.1) S :=
    ((contDiff_pullback_snd hMod.contDiff_field).comp_contDiffOn hfst).sub
      (hA.contDiffOn_rotatingSeed.comp hfst fun p hp => hpz p hp)
  have hfar : ∀ p ∈ S, ‖(pullback z p.1).snd - rotatingSeedOfType y p.1‖ < δ := fun p hp =>
    hMod.norm_sub_rotatingSeed_lt p.1 hp.1.1.le hp.1.2.le
  have hze : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace × MatterSpace => shiftedRadialCutoff R p.1) S :=
    Real.smoothTransition.contDiff.comp_contDiffOn
      (((hss.comp hfst fun p hp => hpz p hp).sub contDiffOn_const).sub contDiffOn_const)
  have hZ1 : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace × MatterSpace =>
      Ze (p.1, (pullback z p.1).snd - rotatingSeedOfType y p.1 + p.2.1 + p.2.2)) S := by
    refine hA.contDiffOn_sliceCorrection.comp (hfst.prodMk ((hA1.add (contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _))).add
      (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)))) fun p hp => ⟨hpz p hp, ?_⟩
    rw [mem_ball_zero_iff]
    have h1 := hfar p hp
    have h2 : ‖p.2.1‖ < δ₁ / 3 := mem_ball_zero_iff.1 hp.2.1
    have h3 : ‖p.2.2‖ < δ₁ / 3 := mem_ball_zero_iff.1 hp.2.2
    have h4 := norm_add_le ((pullback z p.1).snd - rotatingSeedOfType y p.1 + p.2.1) p.2.2
    have h5 := norm_add_le ((pullback z p.1).snd - rotatingSeedOfType y p.1) p.2.1
    linarith [norm_nonneg p.2.1]
  have hZ2 : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace × MatterSpace => Ze (p.1, (pullback z p.1).snd - rotatingSeedOfType y p.1 + p.2.1)) S := by
    refine hA.contDiffOn_sliceCorrection.comp (hfst.prodMk (hA1.add (contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _))))
      fun p hp => ⟨hpz p hp, ?_⟩
    rw [mem_ball_zero_iff]
    have h1 := hfar p hp
    have h2 : ‖p.2.1‖ < δ₁ / 3 := mem_ball_zero_iff.1 hp.2.1
    have := norm_add_le ((pullback z p.1).snd - rotatingSeedOfType y p.1) p.2.1
    linarith [norm_nonneg p.2.1]
  exact hze.smul (hZ1.sub hZ2)

theorem integralJetNormSq_le_of_jetNormLeOn [Fact LocalJetEstimates] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {f : RealFourSpace → W}
    (hf : ContDiffOn ℝ ∞ f U) {k : ℕ} {θ : ℝ} (h : JetNormLeOn K k θ f) (hθ : 0 ≤ θ) :
    integralJetNormSq K k f ≤ volume.real K * ((k + 1) * θ ^ 2) := by
  have hb : ∀ x ∈ K, jetNormSq k f x ≤ (k + 1) * θ ^ 2 := fun x hx => by
    unfold jetNormSq
    calc ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f x‖ ^ 2
        ≤ ∑ _j ∈ Finset.range (k + 1), θ ^ 2 := Finset.sum_le_sum fun j hj =>
          pow_le_pow_left₀ (norm_nonneg _) (h x hx j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) 2
      _ = (k + 1) * θ ^ 2 := by simp
  calc integralJetNormSq K k f = ∫ x in K, jetNormSq k f x := rfl
    _ ≤ ∫ _x in K, ((k : ℝ) + 1) * θ ^ 2 :=
        setIntegral_mono_on (NonlinearCompositionEstimate.integrableOn_jetNormSq hK hU hKU k hf)
          (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet hb
    _ = volume.real K * ((k + 1) * θ ^ 2) := by rw [setIntegral_const, smul_eq_mul]

theorem jetNormSq_eq_zero_of_eventuallyEq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : RealFourSpace → W} {x : RealFourSpace}
    (h : f =ᶠ[𝓝 x] 0) (k : ℕ) : jetNormSq k f x = 0 := by
  unfold jetNormSq
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero]; simp

theorem exists_integralJetNormSq_spinorCorrection_le [Fact ParametricVanishingCompositionBound] [Fact CoverCoordinateDeckProperties] [Fact LocalJetEstimates] [Fact EquivariantJetBoxComparison] [Fact FrameChangeActionProperties] [Fact NormalizedOneAddIsGaugeChart]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {y : Fin 4 → ℝ} {δ₁ K : ℝ} {Ze : RealFourSpace × MatterSpace → GaugeAlgebra} {δ R : ℝ} {z : ℂ → FieldSpace}
    {N₀ : RealFourSpace → MatterSpace → EquationSpace} (hA : SeedSliceProperties y δ₁ K Ze) (hδ₁ : 0 < δ₁) (hK : 0 < K) (hδ : δ ≤ farZoneThreshold δ₁ K / 2)
    (hMod : IsModelData y δ R z N₀) : ∃ ε₀ > 0, ∃ C, 0 ≤ C ∧ ∀ L ρ e N c (dv : RealFourSpace → FieldSpace),
    IsExactZeroNearModel y δ R ε₀ z N₀ L ρ e N c → ContDiffOn ℝ ∞ dv (tube ρ) → IsDeckEquivariantField L ρ (typeIsotropy y) dv →
    (∀ x ∈ tube (R + 15 / 4), ‖(dv x).snd‖ < farZoneThreshold δ₁ K / 2) → integralJetNormSq (box 1 (R + 4)) 9 (spinorPart dv) ≤ ε₀ →
    ContDiffOn ℝ ∞ (spinorCorrection Ze y R (spinorPart (c + dv))) (tube (R + 15 / 4)) ∧
      IsDeckEquivariantGaugeAlgebra L (R + 15 / 4) (typeIsotropy y) (spinorCorrection Ze y R (spinorPart (c + dv))) ∧
      integralJetNormSq (box 2 (R + 7 / 2)) 9 (spinorCorrection Ze y R (spinorPart (c + dv))) ≤ C * integralJetNormSq (box 1 (R + 4)) 9 (spinorPart dv) := by
  obtain ⟨-, -, -, hsc, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  obtain ⟨-, hN0, -, -, -⟩ := (Fact.out : NormalizedOneAddIsGaugeChart)
  have hR : 0 ≤ R := by linarith [hMod.two_le_radius]
  have htK := farZoneThreshold_le hδ₁ hK
  have htKm := min_le_left (δ₁ / 2) (1 / 4)
  have hδ3 : δ ≤ δ₁ / 3 := by linarith
  have hUo : IsOpen {x | R < threeHalvesRadius x ∧ threeHalvesRadius x < R + 6} :=
    (isOpen_lt continuous_const hsc).inter (isOpen_lt hsc continuous_const)
  obtain ⟨ηF, hηF, CF, hCF, hFL⟩ := (Fact.out : ParametricVanishingCompositionBound) MatterSpace MatterSpace GaugeAlgebra (annularBox 2 (R + 1 / 4) (R + 7 / 2))
    (annularBox 3 (R + 1 / 8) (R + 29 / 8)) {x | R < threeHalvesRadius x ∧ threeHalvesRadius x < R + 6} 9 (δ₁ / 3) (superpositionOperator Ze y R z)
    (compactNesting_annularBox (by norm_num) (by linarith) (by linarith) hUo
      (fun x hx => ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩))
    (by norm_num) (by linarith) (contDiffOn_superpositionOperator hA hMod hδ3) (fun x _ w _ => by simp [superpositionOperator])
  obtain ⟨vK, hvK⟩ : ∃ vK, vK = volume.real (annularBox 3 (R + 1 / 8) (R + 29 / 8)) := ⟨_, rfl⟩
  have hvK0 : 0 ≤ vK := by rw [hvK]; exact measureReal_nonneg
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = min (1 / 10) (ηF / (100 + 10 * (vK + 1))) := ⟨_, rfl⟩
  have hε0 : 0 < ε₀ := by rw [hε₀]; exact lt_min (by norm_num) (by positivity)
  have hε10 : ε₀ ≤ 1 / 10 := by rw [hε₀]; exact min_le_left _ _
  have hεη : ε₀ ≤ ηF / (100 + 10 * (vK + 1)) := by rw [hε₀]; exact min_le_right _ _
  have hεη' : (100 + 10 * (vK + 1)) * ε₀ ≤ ηF := by
    have := mul_le_mul_of_nonneg_left hεη (by positivity : (0 : ℝ) ≤ 100 + 10 * (vK + 1))
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  refine ⟨ε₀, hε0, 100 * CF, by positivity, fun L ρ e N c dv hRef hv1 hv1e hv1pt hfn => ?_⟩
  have hRρ : R + 6 < ρ := hRef.add_six_lt_radius
  have hm : L.mesh ≤ 1 / 10 := hRef.isCloseToModel.mesh_le.trans hε10
  have hO := isOpen_tube ρ
  have hc : ContDiffOn ℝ ∞ c (tube ρ) := hRef.solvesOn.1
  have hΨs : ContDiffOn ℝ ∞ (spinorPart (c + dv)) (tube ρ) := contDiffOn_spinorPart (hc.add hv1)
  have hsub : tube (R + 15 / 4) ⊆ tube ρ := tube_mono (by linarith)
  have hcl : ∀ x, R ≤ threeHalvesRadius x → threeHalvesRadius x ≤ R + 6 →
      (c x).snd - rotatingSeedOfType y x ∈ seedSlice y x ∧ ‖(c x).snd - rotatingSeedOfType y x‖ < δ := fun x h1 h2 =>
    (hA.isUnitaryGauge_iff δ x _).1 (hRef.isUnitaryGauge x h1 h2)
  have hΨe : ∀ x, spinorPart (c + dv) x - rotatingSeedOfType y x = ((c x).snd - rotatingSeedOfType y x) + (dv x).snd := fun x => by
    show (c x + dv x).snd - _ = _; rw [WithLp.add_snd]; abel
  have hdom : ∀ x ∈ tube (R + 15 / 4), R < threeHalvesRadius x → ‖spinorPart (c + dv) x - rotatingSeedOfType y x‖ < δ₁ := by
    intro x hx hs
    have hx6 : threeHalvesRadius x ≤ R + 6 := by have : threeHalvesRadius x < R + 15 / 4 := hx; linarith
    rw [hΨe]
    have := norm_add_le ((c x).snd - rotatingSeedOfType y x) (dv x).snd
    have := (hcl x hs.le hx6).2
    have := hv1pt x hx
    linarith
  refine ⟨contDiffOn_spinorCorrection hA hR (hΨs.mono hsub) hdom, ?_, ?_⟩
  · exact isDeckEquivariantGaugeAlgebra_spinorCorrection hA hK hR (fun x hx => spinorPart_equivariant_of_isDeckEquivariantField (isDeckEquivariantField_add hRef.isDeckEquivariantField hv1e) x (hsub hx)) hdom
  · set K := annularBox 2 (R + 1 / 4) (R + 7 / 2)
    set K' := annularBox 3 (R + 1 / 8) (R + 29 / 8)
    have hK'c : IsCompact K' := isCompact_annularBox _ _ _
    have hKc : IsCompact K := isCompact_annularBox _ _ _
    have hK'O : K' ⊆ tube ρ := fun x hx => by show threeHalvesRadius x < ρ; linarith [hx.2.2.2]
    have hK'4 : K' ⊆ box 4 (R + 6) := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2.2]⟩
    have hK'3 : K' ⊆ box 3 (R + 4) := fun x hx => ⟨hx.1, hx.2.1, by linarith [hx.2.2.2]⟩
    have hcz : ContDiffOn ℝ ∞ (c - pullback z) (tube ρ) := by
      obtain ⟨-, -, -, -, -, -, -, -, hpz, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
      exact hc.sub (hMod.contDiff_field.comp hpz).contDiffOn
    have hw1 : integralJetNormSq K' 9 (spinorPart (c - pullback z)) ≤ integralJetNormSq K' 9 (c - pullback z) :=
      integralJetNormSq_le_of_jetNormSq_le hK'c hO hK'O hcz fun x hx => jetNormSq_clm_comp_le_of_norm_le _ norm_orthogonalSumSnd_le hO hcz hx 9
    have hw2 : integralJetNormSq K' 9 (c - pullback z) ≤ vK * ((9 + 1) * ε₀ ^ 2) := by
      rw [hvK]
      exact integralJetNormSq_le_of_jetNormLeOn hK'c hO hK'O hcz (jetNormLeOn_mono hRef.jetNormLeOn_sub_pullback hK'4 (by norm_num) le_rfl) hε0.le
    have hw3 : integralJetNormSq K' 9 (spinorPart (c - pullback z)) ≤ ηF := by
      have h1 : ε₀ ^ 2 ≤ ε₀ := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 hvK0
      have : vK * ((9 + 1) * ε₀ ^ 2) ≤ 10 * (vK + 1) * ε₀ := by nlinarith
      nlinarith
    have hf1 : integralJetNormSq K' 9 (spinorPart dv) ≤ integralJetNormSq (box 3 (R + 4)) 9 (spinorPart dv) :=
      NonlinearCompositionEstimate.integralJetNormSq_mono_set (isCompact_box 3 (R + 4)) hO (box_subset_tube (by linarith)) hK'3 9 (contDiffOn_spinorPart hv1)
    have hf2 := (box_norms_le_of_isDeckEquivariantField hA.typeIsotropy_mem_unitary hv1 hv1e hm (ρ₂ := R + 4) (a := 3) (by linarith) (by norm_num) (by norm_num) 8).2
    have hf3 : integralJetNormSq K' 9 (spinorPart dv) ≤ ηF := by nlinarith
    have hFL' := hFL (tube ρ) (spinorPart (c - pullback z)) (spinorPart dv) hO hK'O (contDiffOn_spinorPart hcz) (contDiffOn_spinorPart hv1) hw3 hf3
    have hid : EqOn (fun x => superpositionOperator Ze y R z (x, spinorPart (c - pullback z) x, spinorPart dv x)) (spinorCorrection Ze y R (spinorPart (c + dv)))
        {x | R < threeHalvesRadius x ∧ threeHalvesRadius x < R + 15 / 4} := by
      intro x hx
      have hx6 : threeHalvesRadius x ≤ R + 6 := by linarith [hx.2]
      have hpz : planeComplexCoord x ≠ 0 := complexCoord_ne_zero (lt_of_le_of_lt hR hx.1)
      obtain ⟨hs0, hn0⟩ := hcl x hx.1.le hx6
      have hZ0 : Ze (x, (c x).snd - rotatingSeedOfType y x) = 0 := by
        refine ((hA.sliceCorrection_mem_seedSlice_unique x _ hpz (by linarith)).2.2.2 0 (by simp; positivity) ?_).symm
        rw [hN0, (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary).groupAction_one, add_sub_cancel]
        exact hs0
      have e1 : (pullback z x).snd - rotatingSeedOfType y x + spinorPart (c - pullback z) x + spinorPart dv x = spinorPart (c + dv) x - rotatingSeedOfType y x := by
        rw [hΨe]; show _ + ((c x - pullback z x).snd) + (dv x).snd = _; rw [WithLp.sub_snd]; abel
      have e2 : (pullback z x).snd - rotatingSeedOfType y x + spinorPart (c - pullback z) x = (c x).snd - rotatingSeedOfType y x := by
        show _ + ((c x - pullback z x).snd) = _; rw [WithLp.sub_snd]; abel
      simp only [superpositionOperator]
      rw [e1, e2, hZ0, sub_zero]
      simp only [spinorCorrection, if_pos hx.1]
    have hOo : IsOpen {x | R < threeHalvesRadius x ∧ threeHalvesRadius x < R + 15 / 4} :=
      (isOpen_lt continuous_const hsc).inter (isOpen_lt hsc continuous_const)
    have hKO : K ⊆ {x | R < threeHalvesRadius x ∧ threeHalvesRadius x < R + 15 / 4} := fun x hx =>
      ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
    have hcongr := NonlinearCompositionEstimate.integralJetNormSq_congr_of_eqOn hKc hOo hKO hid 9
    have hbox : integralJetNormSq (box 2 (R + 7 / 2)) 9 (spinorCorrection Ze y R (spinorPart (c + dv))) = integralJetNormSq K 9 (spinorCorrection Ze y R (spinorPart (c + dv))) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isCompact_box 2 (R + 7 / 2)).measurableSet
        (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩) fun x hx => ?_
      have hlt : threeHalvesRadius x < R + 1 / 4 := by
        by_contra hge
        exact hx.2 ⟨hx.1.1, hx.1.2.1, le_of_not_gt hge, hx.1.2.2⟩
      refine jetNormSq_eq_zero_of_eventuallyEq ?_ 9
      filter_upwards [(isOpen_lt hsc continuous_const).mem_nhds (show threeHalvesRadius x < R + 1 / 2 by linarith)]
        with x' hx'
      exact spinorCorrection_eq_zero_of_le hx'.le
    rw [hbox, ← hcongr]
    calc integralJetNormSq K 9 (fun x => superpositionOperator Ze y R z (x, spinorPart (c - pullback z) x, spinorPart dv x)) ≤ CF * integralJetNormSq K' 9 (spinorPart dv) := hFL'
      _ ≤ CF * (100 * integralJetNormSq (box 1 (R + 4)) 9 (spinorPart dv)) :=
          mul_le_mul_of_nonneg_left (hf1.trans hf2) hCF
      _ = 100 * CF * integralJetNormSq (box 1 (R + 4)) 9 (spinorPart dv) := by ring

end TruncatedGaugeCorrection
end MonopoleEquations
