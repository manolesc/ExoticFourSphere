import MonopoleEquations.ExponentialDecay.InvariantSpinorDefectDensity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SpinConnectionCoefficientBounds
open PlanarFieldEquations

theorem apply_zero_le_of_hasDerivAt_bounds {p k p' k' : ℝ → ℝ} {s₀ ε N : ℝ} (hs₀ : 0 < s₀) (hN : 0 ≤ N)
    (hp : ∀ s ∈ Icc 0 s₀, HasDerivAt p (p' s) s) (hk : ∀ s ∈ Icc 0 s₀, HasDerivAt k (k' s) s)
    (hpb : ∀ s ∈ Icc 0 s₀, |p s| ≤ ε * N) (hp' : ∀ s ∈ Icc 0 s₀, k s ≤ p' s + ε * N)
    (hk' : ∀ s ∈ Icc 0 s₀, -(2 * N * N) ≤ k' s) :
    k 0 ≤ 2 * ε * N / s₀ + ε * N + 2 * N * N * s₀ := by
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope p p' hs₀
    (fun s hs => (hp s hs).continuousAt.continuousWithinAt)
    (fun s hs => hp s (Ioo_subset_Icc_self hs))
  have hξI : ξ ∈ Icc 0 s₀ := Ioo_subset_Icc_self hξ
  have h1 : p' ξ ≤ 2 * ε * N / s₀ := by
    rw [hξe, sub_zero, div_le_div_iff_of_pos_right hs₀]
    have a := abs_le.1 (hpb s₀ ⟨hs₀.le, le_rfl⟩)
    have b := abs_le.1 (hpb 0 ⟨le_rfl, hs₀.le⟩)
    linarith
  have h2 := hp' ξ hξI
  obtain ⟨ζ, hζ, hζe⟩ := exists_hasDerivAt_eq_slope k k' hξ.1
    (fun s hs => (hk s ⟨hs.1, hs.2.trans hξI.2⟩).continuousAt.continuousWithinAt)
    (fun s hs => hk s ⟨hs.1.le, hs.2.le.trans hξI.2⟩)
  have h3 := hk' ζ ⟨hζ.1.le, hζ.2.le.trans hξI.2⟩
  rw [hζe, sub_zero, le_div_iff₀ hξ.1] at h3
  have h4 : 2 * N * N * ξ ≤ 2 * N * N * s₀ := by
    have : 0 ≤ 2 * N * N := by positivity
    exact mul_le_mul_of_nonneg_left hξI.2 this
  linarith

theorem covariantDerivAlong_liftedSpinor_complexEmbedding_complexCoord (hLI : InvariantUnderFiberTranslations) (z₀ : ℂ) (c : ℂ → FieldSpace) (j : Fin 4) (x : RealFourSpace) :
    covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) j (liftedSpinor c) x =
      covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) j (liftedSpinor c) (complexEmbedding (planeComplexCoord x)) := by
  have h1 := (hLI (normalizedHyperbolicProductMetric z₀) (doubletCouplings 1 3) c c (spinorField c) x).2.2.2.1
  have h2 := (hLI (normalizedHyperbolicProductMetric z₀) (doubletCouplings 1 3) c c (spinorField c) (complexEmbedding (planeComplexCoord x))).2.2.2.1
  rw [complexCoord_complexEmbedding] at h2
  have := congrArg (fun v => v j) (h1.trans h2.symm)
  simp only [covariantDeriv, PiLp.toLp_apply] at this
  exact this

theorem complexCoord_complexEmbedding_add_smul_single (z₀ : ℂ) (i : Fin 4) (s : ℝ) :
    planeComplexCoord (complexEmbedding z₀ + s • EuclideanSpace.single i 1) = z₀ + s • ![1, 0, Complex.I, 0] i := by
  rw [complexCoord_add, complexCoord_smul, complexCoord_complexEmbedding, complexCoord_single]

theorem complexCoord_add_smul_single_mem_ball (z₀ : ℂ) (i : Fin 4) {s : ℝ} (hs : |s| < 1) :
    planeComplexCoord (complexEmbedding z₀ + s • EuclideanSpace.single i 1) ∈ ball z₀ 1 := by
  rw [complexCoord_complexEmbedding_add_smul_single, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have : ‖(![1, 0, Complex.I, 0] : Fin 4 → ℂ) i‖ ≤ 1 := by fin_cases i <;> simp
  nlinarith [abs_nonneg s]

theorem frameScales_complexCoord_add_smul_single (z₀ : ℂ) (i : Fin 4) (s : ℝ) :
    (normalizedHyperbolicProductMetric z₀).frameScales (planeComplexCoord (complexEmbedding z₀ + s • EuclideanSpace.single i 1)) i = 1 := by
  rw [complexCoord_complexEmbedding_add_smul_single]
  fin_cases i
  · exact (frameScales_zero_eq_one_and_two_eq_one z₀ _).1
  · simpa using (normalized_frameScales_fiber_eq_one z₀).1
  · exact (frameScales_zero_eq_one_and_two_eq_one z₀ _).2
  · simpa using (normalized_frameScales_fiber_eq_one z₀).2

theorem exists_norm_second_covariantDerivAlong_liftedSpinor_le [Fact RepresentationBracketIdentities] (hW : WarpedFrameFormulas) (hLA : NormalizedMetricIdentities) (hcomm : CovariantDerivCommutatorIdentities) (hMZ : InterpolatedMetricFamilyProperties)
    (hLI : InvariantUnderFiberTranslations) {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') (U₀ T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b > 0, ∀ z₀ c e, SmallDefectDiscSolution t₀ t' U₀ b z₀ c e → (localConfigurationOnDisc z₀ c).IsSmooth →
      (∀ x, planeComplexCoord x ∈ ball z₀ 4 → (localConfigurationOnDisc z₀ c).FieldJetBound bifundamentalDoubletFirstRep 5 x T) → ∀ i j,
      ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i
        (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) j (liftedSpinor c)) (complexEmbedding z₀)‖ ≤ δ := by
  obtain ⟨Cs, hCs0, hCs⟩ := exists_bound_spinConnectionCoeffs_fderiv hMZ
  set N := 4 * (1 + Cs) * (1 + T) ^ 4 with hN
  have hN0 : 0 ≤ N := by positivity
  set s₀ := min (1 / 2 : ℝ) (δ ^ 2 / (6 * N ^ 2 + 1)) with hs₀
  have hs₀0 : 0 < s₀ := lt_min (by norm_num) (by positivity)
  set ε := s₀ * δ ^ 2 / (9 * N + 9) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨b, hb, H⟩ := exists_norm_covariantDerivAlong_liftedSpinor_le hW hLA hcomm hMZ h₀ h' U₀ T hε0
  refine ⟨b, hb, fun z₀ c e hD hok hjet i j => ?_⟩
  have hT : 0 ≤ T := (norm_nonneg _).trans
    (norm_covariantDerivs_le_of_fieldJetBound (hjet (complexEmbedding z₀) (complexCoord_complexEmbedding_mem_ball (mem_ball_self (by norm_num))))).1
  set e0 := (normalizedHyperbolicProductMetric z₀).orthonormalFrame
  set Γ := bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)
  set ψ := covariantDerivAlong e0 (bifundamentalDoubletFirstRep.positiveSpinorConnection e0 (liftedPotential c)) j (liftedSpinor c) with hψdef
  set w := covariantDerivAlong e0 Γ i ψ with hwdef
  set v := covariantDerivAlong e0 Γ i w with hvdef
  have hU := isOpen_preimage_complexCoord_ball z₀
  have he : e0.IsSmoothOn (planeComplexCoord ⁻¹' ball z₀ 5) := hok.frame_isSmoothOn
  have hA : ContDiffOn ℝ ∞ (liftedPotential c) (planeComplexCoord ⁻¹' ball z₀ 5) := hok.potential_contDiffOn
  have hΦ : ContDiffOn ℝ ∞ (liftedSpinor c) (planeComplexCoord ⁻¹' ball z₀ 5) := hok.spinor_contDiffOn
  have hψs : ContDiffOn ℝ ∞ ψ (planeComplexCoord ⁻¹' ball z₀ 5) :=
    (hcomm MatterSpace _ _ _ _ he (contDiffOn_positiveSpinorConnection hW hLA z₀ hA) hΦ).1 [j]
  have hws : ContDiffOn ℝ ∞ w (planeComplexCoord ⁻¹' ball z₀ 5) :=
    (hcomm MatterSpace _ _ _ _ he (contDiffOn_gaugeConnection hA) hψs).1 [i]
  set γ : ℝ → RealFourSpace := fun s => complexEmbedding z₀ + s • EuclideanSpace.single i 1 with hγ
  have hin : ∀ s ∈ Icc 0 s₀, planeComplexCoord (γ s) ∈ ball z₀ 1 := fun s hs =>
    complexCoord_add_smul_single_mem_ball z₀ i (by rw [abs_of_nonneg hs.1]; linarith [hs.2, min_le_left (1 / 2 : ℝ) (δ ^ 2 / (6 * N ^ 2 + 1))])
  have hU5 : ∀ s ∈ Icc 0 s₀, γ s ∈ planeComplexCoord ⁻¹' ball z₀ 5 := fun s hs =>
    ball_subset_ball (by norm_num) (hin s hs)
  have h4 : ∀ s ∈ Icc 0 s₀, planeComplexCoord (γ s) ∈ ball z₀ 4 := fun s hs =>
    ball_subset_ball (by norm_num) (hin s hs)
  have hψe : ∀ s ∈ Icc 0 s₀, ‖ψ (γ s)‖ ≤ ε := fun s hs => by
    rw [hψdef, covariantDerivAlong_liftedSpinor_complexEmbedding_complexCoord hLI]; exact H z₀ c e hD hok hjet _ (hin s hs) j
  have hnb : ∀ s ∈ Icc 0 s₀, ‖w (γ s)‖ ≤ N ∧ ‖v (γ s)‖ ≤ N := fun s hs => by
    obtain ⟨-, n1, n2⟩ := norm_positiveSpinorDerivs_le_of_fieldJetBound hW hLA hcomm hCs0 hCs hT hok (hU5 s hs) (hjet _ (h4 s hs)) i j
    exact ⟨n1, n2⟩
  have key := apply_zero_le_of_hasDerivAt_bounds (p := fun s => ⟪ψ (γ s), w (γ s)⟫) (k := fun s => ‖w (γ s)‖ ^ 2)
    (p' := fun s => ‖w (γ s)‖ ^ 2 + ⟪ψ (γ s), v (γ s)⟫) (k' := fun s => 2 * ⟪w (γ s), v (γ s)⟫)
    (ε := ε) hs₀0 hN0 ?_ ?_ ?_ ?_ ?_
  · have hk0 : ‖w (complexEmbedding z₀)‖ ^ 2 ≤ δ ^ 2 := by
      have e1 : γ 0 = complexEmbedding z₀ := by simp [hγ]
      simp only [e1] at key
      refine key.trans ?_
      have hB : N / (9 * N + 9) ≤ 1 / 9 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hB0 : 0 ≤ N / (9 * N + 9) := by positivity
      have hd0 : 0 ≤ δ ^ 2 := by positivity
      have a1 : 2 * ε * N / s₀ ≤ 2 * δ ^ 2 / 9 := by
        have e : 2 * ε * N / s₀ = 2 * δ ^ 2 * (N / (9 * N + 9)) := by
          rw [hε]; field_simp
        rw [e]; nlinarith
      have a2 : ε * N ≤ δ ^ 2 / 18 := by
        have e2 : ε * N = δ ^ 2 * (s₀ * (N / (9 * N + 9))) := by rw [hε]; ring
        have : s₀ * (N / (9 * N + 9)) ≤ 1 / 2 * (1 / 9) :=
          mul_le_mul (min_le_left _ _) hB hB0 (by norm_num)
        rw [e2]; nlinarith
      have a3 : 2 * N * N * s₀ ≤ δ ^ 2 / 3 := by
        have : s₀ ≤ δ ^ 2 / (6 * N ^ 2 + 1) := min_le_right _ _
        have h5 : 2 * N * N * s₀ ≤ 2 * N * N * (δ ^ 2 / (6 * N ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        refine h5.trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg δ, sq_nonneg N, mul_nonneg (sq_nonneg δ) (sq_nonneg N)]
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hδ.le (by norm_num)).1 hk0
  · intro s hs
    have hd1 := differentiableAt_of_contDiffOn hU hψs (hU5 s hs)
    have hd2 := differentiableAt_of_contDiffOn hU hws (hU5 s hs)
    have := hasDerivAt_comp_line_of_frameScales_eq_one z₀ (G := fun y => ⟪ψ y, w y⟫) (complexEmbedding z₀) i s (hd1.inner ℝ hd2)
      (frameScales_complexCoord_add_smul_single z₀ i s)
    rw [directionalDeriv_inner (inner_gaugeConnection_left_eq_neg (liftedPotential c) _) i hd1 hd2, real_inner_self_eq_norm_sq] at this
    exact this
  · intro s hs
    have hd2 := differentiableAt_of_contDiffOn hU hws (hU5 s hs)
    have := hasDerivAt_comp_line_of_frameScales_eq_one z₀ (G := fun y => ‖w y‖ ^ 2) (complexEmbedding z₀) i s (hd2.norm_sq ℝ)
      (frameScales_complexCoord_add_smul_single z₀ i s)
    rw [directionalDeriv_norm_sq (inner_gaugeConnection_left_eq_neg (liftedPotential c) _) i hd2] at this
    exact this
  · intro s hs
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul (hψe s hs) (hnb s hs).1 (norm_nonneg _) hε0.le
  · intro s hs
    have h1 := abs_real_inner_le_norm (ψ (γ s)) (v (γ s))
    have h2 := mul_le_mul (hψe s hs) (hnb s hs).2 (norm_nonneg _) hε0.le
    have h3 := (abs_le.1 h1).1
    linarith
  · intro s hs
    have h1 := abs_real_inner_le_norm (w (γ s)) (v (γ s))
    have h2 := mul_le_mul (hnb s hs).1 (hnb s hs).2 (norm_nonneg _) hN0
    have h3 := (abs_le.1 h1).1
    linarith

end SpinConnectionCoefficientBounds
end MonopoleEquations
