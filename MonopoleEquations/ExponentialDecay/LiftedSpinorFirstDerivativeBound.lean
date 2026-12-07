import MonopoleEquations.ExponentialDecay.DefectDensityLocalLowerBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SpinConnectionCoefficientBounds
open PlanarFieldEquations

theorem ball_one_subset_ball_five {z₀ z : ℂ} (hz : z ∈ ball z₀ 1) : ball z 1 ⊆ ball z₀ 5 := by
  intro w hw
  rw [mem_ball] at hw hz ⊢
  linarith [dist_triangle w z z₀]

theorem complexCoord_complexEmbedding_mem_ball {z₀ w : ℂ} {r : ℝ} (hw : w ∈ ball z₀ r) : planeComplexCoord (complexEmbedding w) ∈ ball z₀ r := by
  rwa [complexCoord_complexEmbedding]

theorem exists_norm_covariantDerivAlong_liftedSpinor_le [Fact RepresentationBracketIdentities] (hW : WarpedFrameFormulas) (hLA : NormalizedMetricIdentities) (hcomm : CovariantDerivCommutatorIdentities) (hMZ : InterpolatedMetricFamilyProperties)
    {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') (U₀ T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > 0, ∀ z₀ c e, SmallDefectDiscSolution t₀ t' U₀ b z₀ c e → (localConfigurationOnDisc z₀ c).IsSmooth →
      (∀ x, planeComplexCoord x ∈ ball z₀ 4 → (localConfigurationOnDisc z₀ c).FieldJetBound bifundamentalDoubletFirstRep 5 x T) → ∀ z ∈ ball z₀ 1, ∀ j,
      ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) j (liftedSpinor c) (complexEmbedding z)‖ ≤ ε := by
  obtain ⟨Cs, hCs0, hCs⟩ := exists_bound_spinConnectionCoeffs_fderiv hMZ
  set N := 4 * (1 + Cs) * (1 + T) ^ 4 with hN
  obtain ⟨b, hb, H⟩ := exists_le_of_integral_le_of_deriv_bounded (η := ε ^ 2) (K := 2 * N * N + 1) (by positivity) (by positivity)
  refine ⟨b, hb, fun z₀ c e hD hok hjet z hz j => ?_⟩
  have hT : 0 ≤ T := (norm_nonneg _).trans
    (norm_covariantDerivs_le_of_fieldJetBound (hjet (complexEmbedding z₀) (complexCoord_complexEmbedding_mem_ball (mem_ball_self (by norm_num))))).1
  set ψ := covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) j (liftedSpinor c) with hψdef
  have hU := isOpen_preimage_complexCoord_ball z₀
  have he : (normalizedHyperbolicProductMetric z₀).orthonormalFrame.IsSmoothOn (planeComplexCoord ⁻¹' ball z₀ 5) := hok.frame_isSmoothOn
  have hA : ContDiffOn ℝ ∞ (liftedPotential c) (planeComplexCoord ⁻¹' ball z₀ 5) := hok.potential_contDiffOn
  have hΦ : ContDiffOn ℝ ∞ (liftedSpinor c) (planeComplexCoord ⁻¹' ball z₀ 5) := hok.spinor_contDiffOn
  have hψs : ContDiffOn ℝ ∞ ψ (planeComplexCoord ⁻¹' ball z₀ 5) :=
    (hcomm MatterSpace _ _ _ _ he (contDiffOn_positiveSpinorConnection hW hLA z₀ hA) hΦ).1 [j]
  have hsub := ball_one_subset_ball_five hz
  have key := H z₀ (fun x => ‖ψ x‖ ^ 2) (fun w => planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c w) z hz ?_
    (hD.integrableOn_defectDensity.mono_set hsub) ?_ ?_
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le (by norm_num)).1 key
  · intro w hw
    have hw5 : complexEmbedding w ∈ planeComplexCoord ⁻¹' ball z₀ 5 := complexCoord_complexEmbedding_mem_ball (ball_subset_ball (by norm_num) hw)
    have hw4 : planeComplexCoord (complexEmbedding w) ∈ ball z₀ 4 := complexCoord_complexEmbedding_mem_ball (ball_subset_ball (by norm_num) hw)
    have hd := differentiableAt_of_contDiffOn hU hψs hw5
    have hbd : ∀ k, |(normalizedHyperbolicProductMetric z₀).orthonormalFrame.directionalDeriv k (fun x => ‖ψ x‖ ^ 2) (complexEmbedding w)| ≤ 2 * N * N + 1 := by
      intro k
      obtain ⟨n0, n1, -⟩ := norm_positiveSpinorDerivs_le_of_fieldJetBound hW hLA hcomm hCs0 hCs hT hok hw5 (hjet _ hw4) k j
      rw [directionalDeriv_norm_sq (inner_gaugeConnection_left_eq_neg (liftedPotential c) (complexEmbedding w)) k hd, abs_mul]
      have h1 := abs_real_inner_le_norm (ψ (complexEmbedding w))
        (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) k ψ (complexEmbedding w))
      have h2 := mul_le_mul n0 n1 (norm_nonneg _) (by positivity)
      norm_num
      nlinarith
    exact ⟨hd.norm_sq ℝ, hbd 0, hbd 2⟩
  · intro w hw
    have hw5 : w ∈ ball z₀ 5 := hsub hw
    obtain ⟨d0, d1, -, -⟩ := defectDensity_lower_bounds hMZ h₀ h' c w
    refine ⟨d0, ?_⟩
    have e1 := ((hLA z₀).2 c (ball z₀ 5) isOpen_ball hD.contDiffOn_field w hw5).2.1
    have e2 : ‖ψ (complexEmbedding w)‖ ^ 2 ≤ ‖spinorCovariantDeriv (normalizedHyperbolicProductMetric z₀) c (spinorField c) w‖ ^ 2 := by
      have : spinorCovariantDeriv (normalizedHyperbolicProductMetric z₀) c (spinorField c) w = covariantDeriv (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) (liftedSpinor c)
          (complexEmbedding w) := rfl
      rw [this, PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => MatterSpace) (covariantDeriv (normalizedHyperbolicProductMetric z₀).orthonormalFrame
        (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding w))]
      have := Finset.single_le_sum (f := fun i => ‖covariantDeriv (normalizedHyperbolicProductMetric z₀).orthonormalFrame
        (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding w) i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      simpa [covariantDeriv, hψdef] using this
    rw [e1] at e2
    nlinarith [sq_nonneg ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) w‖]
  · refine le_trans ?_ hD.integral_defectDensity_le
    refine setIntegral_mono_set hD.integrableOn_defectDensity ?_ (Eventually.of_forall hsub)
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun w _ =>
      (defectDensity_lower_bounds hMZ h₀ h' c w).1)

end SpinConnectionCoefficientBounds
end MonopoleEquations
