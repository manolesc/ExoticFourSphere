import MonopoleEquations.ExponentialDecay.LiftedSpinorSecondDerivativeBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SpinConnectionCoefficientBounds
open PlanarFieldEquations

theorem smallDefectDiscSolution_mono {t₀ t' U₀ b b' : ℝ} {z₀ : ℂ} {c : ℂ → FieldSpace} {e : ℂ → BoundedPolynomialMap}
    (h : SmallDefectDiscSolution t₀ t' U₀ b z₀ c e) (hb : b ≤ b') : SmallDefectDiscSolution t₀ t' U₀ b' z₀ c e :=
  ⟨h.contDiffOn_field, h.contDiffOn_perturbation, h.isEquivariant, fun i hi x hx => (h.iteratedFDerivBoundedOn_perturbation i hi x hx).trans hb, h.perturbedEquations_eq_zero_and_norm_le, h.integrableOn_defectDensity,
    h.integral_defectDensity_le.trans hb⟩

theorem norm_curvature_liftedSpinor_le [Fact RepresentationBracketIdentities] (hW : WarpedFrameFormulas) (hLA : NormalizedMetricIdentities) (hcomm : CovariantDerivCommutatorIdentities) {Cs Cc δ ε : ℝ}
    (hCs : ∀ i z, ‖spinConnectionCoeffs i z‖ ≤ Cs) (hCc : ∀ (z₀ : ℂ) (x : RealFourSpace) (i j k : Fin 4),
      |(normalizedHyperbolicProductMetric z₀).orthonormalFrame.structureCoeff i j k x| ≤ Cc) {z₀ : ℂ} {c : ℂ → FieldSpace} (hok : (localConfigurationOnDisc z₀ c).IsSmooth)
    (hψ : ∀ j, ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) j (liftedSpinor c) (complexEmbedding z₀)‖ ≤ ε)
    (hdψ : ∀ i j, ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i
      (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) j (liftedSpinor c)) (complexEmbedding z₀)‖ ≤ δ)
    (i j : Fin 4) :
    ‖curvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) (complexEmbedding z₀) i j (liftedSpinor c (complexEmbedding z₀))‖ ≤
      2 * δ + 2 * Cs * ε + 4 * Cc * ε := by
  set e0 := (normalizedHyperbolicProductMetric z₀).orthonormalFrame
  set Γ := bifundamentalDoubletFirstRep.positiveSpinorConnection e0 (liftedPotential c)
  set x₀ := complexEmbedding z₀
  have hx₀ : x₀ ∈ planeComplexCoord ⁻¹' ball z₀ 5 := complexCoord_complexEmbedding_mem_ball (mem_ball_self (by norm_num))
  have he : e0.IsSmoothOn (planeComplexCoord ⁻¹' ball z₀ 5) := hok.frame_isSmoothOn
  have hA : ContDiffOn ℝ ∞ (liftedPotential c) (planeComplexCoord ⁻¹' ball z₀ 5) := hok.potential_contDiffOn
  have hΦ : ContDiffOn ℝ ∞ (liftedSpinor c) (planeComplexCoord ⁻¹' ball z₀ 5) := hok.spinor_contDiffOn
  have hcc := (hcomm MatterSpace e0 _ Γ (liftedSpinor c) he (contDiffOn_positiveSpinorConnection hW hLA z₀ hA) hΦ).2.1 x₀ hx₀ i j
  have hsplit : ∀ a (f : RealFourSpace → MatterSpace), covariantDerivAlong e0 Γ a f x₀ =
      covariantDerivAlong e0 (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) a f x₀ + bifundamentalDoubletFirstRep.quaternionMul (spinConnectionCoeffs a (planeComplexCoord x₀)) (f x₀) := by
    intro a f
    simp only [Γ, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, QuaternionicRepresentation.gaugeConnection, ContinuousLinearMap.add_apply]
    rw [show e0.selfDualConnectionForm x₀ a = spinConnectionCoeffs a (planeComplexCoord x₀) from selfDualConnectionForm_normalized_eq hW hLA z₀ x₀ a]
    abel
  have hcurv : curvature e0 Γ x₀ i j (liftedSpinor c x₀) =
      (covariantDerivAlong e0 Γ i (covariantDerivAlong e0 Γ j (liftedSpinor c)) x₀ - covariantDerivAlong e0 Γ j (covariantDerivAlong e0 Γ i (liftedSpinor c)) x₀) -
        ∑ k, e0.structureCoeff i j k x₀ • covariantDerivAlong e0 Γ k (liftedSpinor c) x₀ := by
    rw [hcc]; abel
  rw [hcurv, hsplit i (covariantDerivAlong e0 Γ j (liftedSpinor c)), hsplit j (covariantDerivAlong e0 Γ i (liftedSpinor c))]
  have qn := norm_quaternionMul QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hψ 0)
  have hCs0 : 0 ≤ Cs := (norm_nonneg _).trans (hCs 0 0)
  have hsum : ‖∑ k, e0.structureCoeff i j k x₀ • covariantDerivAlong e0 Γ k (liftedSpinor c) x₀‖ ≤ 4 * Cc * ε := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ (Finset.univ : Finset (Fin 4)),
        ‖e0.structureCoeff i j k x₀ • covariantDerivAlong e0 Γ k (liftedSpinor c) x₀‖ ≤ Cc * ε := by
      intro k _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hCc z₀ x₀ i j k) (hψ k) (norm_nonneg _)
        ((abs_nonneg _).trans (hCc z₀ x₀ i j k))
    refine (Finset.sum_le_sum this).trans ?_
    simp
    linarith
  have t1 := norm_sub_le (covariantDerivAlong e0 (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i (covariantDerivAlong e0 Γ j (liftedSpinor c)) x₀ +
        bifundamentalDoubletFirstRep.quaternionMul (spinConnectionCoeffs i (planeComplexCoord x₀)) (covariantDerivAlong e0 Γ j (liftedSpinor c) x₀) -
      (covariantDerivAlong e0 (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) j (covariantDerivAlong e0 Γ i (liftedSpinor c)) x₀ +
        bifundamentalDoubletFirstRep.quaternionMul (spinConnectionCoeffs j (planeComplexCoord x₀)) (covariantDerivAlong e0 Γ i (liftedSpinor c) x₀)))
    (∑ k, e0.structureCoeff i j k x₀ • covariantDerivAlong e0 Γ k (liftedSpinor c) x₀)
  have t2 := norm_sub_le (covariantDerivAlong e0 (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i (covariantDerivAlong e0 Γ j (liftedSpinor c)) x₀ +
        bifundamentalDoubletFirstRep.quaternionMul (spinConnectionCoeffs i (planeComplexCoord x₀)) (covariantDerivAlong e0 Γ j (liftedSpinor c) x₀))
      (covariantDerivAlong e0 (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) j (covariantDerivAlong e0 Γ i (liftedSpinor c)) x₀ +
        bifundamentalDoubletFirstRep.quaternionMul (spinConnectionCoeffs j (planeComplexCoord x₀)) (covariantDerivAlong e0 Γ i (liftedSpinor c) x₀))
  have t3 := norm_add_le (covariantDerivAlong e0 (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i (covariantDerivAlong e0 Γ j (liftedSpinor c)) x₀)
      (bifundamentalDoubletFirstRep.quaternionMul (spinConnectionCoeffs i (planeComplexCoord x₀)) (covariantDerivAlong e0 Γ j (liftedSpinor c) x₀))
  have hnorm_add := norm_add_le (covariantDerivAlong e0 (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) j (covariantDerivAlong e0 Γ i (liftedSpinor c)) x₀)
      (bifundamentalDoubletFirstRep.quaternionMul (spinConnectionCoeffs j (planeComplexCoord x₀)) (covariantDerivAlong e0 Γ i (liftedSpinor c) x₀))
  rw [qn] at t3 hnorm_add
  have u1 := mul_le_mul (hCs i (planeComplexCoord x₀)) (hψ j) (norm_nonneg _) hCs0
  have u2 := mul_le_mul (hCs j (planeComplexCoord x₀)) (hψ i) (norm_nonneg _) hCs0
  have hij := hdψ i j
  have hji := hdψ j i
  linarith

end SpinConnectionCoefficientBounds

open PlanarFieldEquations SpinConnectionCoefficientBounds

theorem farDiscSmallnessOfJetBounds_holds [Fact RepresentationBracketIdentities] [Fact NormalizedMetricIdentities] [Fact InvariantUnderFiberTranslations] [Fact WarpedFrameFormulas] [Fact CovariantDerivCommutatorIdentities]
    [Fact InterpolatedMetricFamilyProperties] [Fact FrameChangeActionProperties] : FarDiscSmallnessOfJetBounds := by
  have hW : WarpedFrameFormulas := Fact.out
  have hLA : NormalizedMetricIdentities := Fact.out
  have hLI : InvariantUnderFiberTranslations := Fact.out
  have hcomm : CovariantDerivCommutatorIdentities := Fact.out
  have hMZ : InterpolatedMetricFamilyProperties := Fact.out
  have hAA : FrameChangeActionProperties := Fact.out
  intro t₀ t' h₀ h' U₀ T η hη
  obtain ⟨Cs, hCs0, hCs⟩ := exists_bound_spinConnectionCoeffs_fderiv hMZ
  obtain ⟨Cc, hCc0, hCc⟩ := exists_bound_abs_structureCoeff hW hLA hMZ
  set ε := η / (8 * (Cs + Cc + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨b1, hb1, H1⟩ := exists_norm_covariantDerivAlong_liftedSpinor_le hW hLA hcomm hMZ h₀ h' U₀ T hε
  obtain ⟨b2, hb2, H2⟩ := exists_invariant_spinorField_le_of_le_defectDensity hMZ h₀ h' U₀ T (contDiff_doubletFirstDefect t₀ t') (doubletFirstDefect_groupAction hAA t₀ t') one_pos
    (fun c z => by simpa using (defectDensity_lower_bounds hMZ h₀ h' c z).2.2.1) hη
  obtain ⟨b3, hb3, H3⟩ := exists_invariant_spinorField_le_of_le_defectDensity hMZ h₀ h' U₀ T contDiff_sq_norm_sq_sub_three sq_norm_sq_sub_three_groupAction (κ := 3) (by norm_num)
    (fun c z => (defectDensity_lower_bounds hMZ h₀ h' c z).2.2.2) (ε := η ^ 2) (by positivity)
  obtain ⟨b4, hb4, H4⟩ := exists_norm_second_covariantDerivAlong_liftedSpinor_le hW hLA hcomm hMZ hLI h₀ h' U₀ T (δ := η / 4) (by positivity)
  refine ⟨min (min b1 b2) (min b3 b4), by positivity, fun z₀ c e hD hok hjet => ?_⟩
  have hD1 := smallDefectDiscSolution_mono hD ((min_le_left _ _).trans (min_le_left _ _))
  have hD2 := smallDefectDiscSolution_mono hD ((min_le_left _ _).trans (min_le_right _ _))
  have hD3 := smallDefectDiscSolution_mono hD ((min_le_right _ _).trans (min_le_left _ _))
  have hD4 := smallDefectDiscSolution_mono hD ((min_le_right _ _).trans (min_le_right _ _))
  have hψ : ∀ j, ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) j (liftedSpinor c) (complexEmbedding z₀)‖ ≤ ε :=
    H1 z₀ c e hD1 hok hjet z₀ (mem_ball_self one_pos)
  have hεη : ε ≤ η / 8 := by
    rw [hεdef, div_le_div_iff_of_pos_left hη (by positivity) (by norm_num)]
    linarith
  have hph : spinorField c z₀ = liftedSpinor c (complexEmbedding z₀) := by
    show (c z₀).snd = (c (planeComplexCoord (complexEmbedding z₀))).snd
    rw [complexCoord_complexEmbedding]
  refine ⟨?_, H2 z₀ c e hD2 hok hjet, ?_, fun i j => ?_⟩
  · have e1 := ((hLA z₀).2 c (ball z₀ 5) isOpen_ball hD.contDiffOn_field z₀ (mem_ball_self (by norm_num))).2.1
    rw [← e1]
    have e2 : spinorCovariantDeriv (normalizedHyperbolicProductMetric z₀) c (spinorField c) z₀ = covariantDeriv (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) (liftedSpinor c)
        (complexEmbedding z₀) := rfl
    have hsq : ‖spinorCovariantDeriv (normalizedHyperbolicProductMetric z₀) c (spinorField c) z₀‖ ^ 2 ≤ η ^ 2 := by
      rw [e2, PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => MatterSpace)]
      simp only [covariantDeriv, PiLp.toLp_apply, Fin.sum_univ_four]
      have a0 := pow_le_pow_left₀ (norm_nonneg _) (hψ 0) 2
      have a1 := pow_le_pow_left₀ (norm_nonneg _) (hψ 1) 2
      have a2 := pow_le_pow_left₀ (norm_nonneg _) (hψ 2) 2
      have a3 := pow_le_pow_left₀ (norm_nonneg _) (hψ 3) 2
      have : ε ^ 2 ≤ (η / 8) ^ 2 := pow_le_pow_left₀ hε.le hεη 2
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hη.le (by norm_num)).1 hsq
  · have h3 := H3 z₀ c e hD3 hok hjet
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) hη.le two_ne_zero).1 (by rw [sq_abs]; exact h3)
  · rw [hph]
    refine (norm_curvature_liftedSpinor_le hW hLA hcomm (fun i z => (hCs i z 0 0).1) hCc hok hψ
      (H4 z₀ c e hD4 hok hjet) i j).trans ?_
    have : (2 * Cs + 4 * Cc) * ε ≤ η / 2 := by
      rw [hεdef, mul_div_assoc']
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith

instance instFactFarDiscSmallnessOfJetBounds
    [Fact RepresentationBracketIdentities] [Fact NormalizedMetricIdentities] [Fact InvariantUnderFiberTranslations] [Fact WarpedFrameFormulas] [Fact CovariantDerivCommutatorIdentities] [Fact InterpolatedMetricFamilyProperties]
    [Fact FrameChangeActionProperties] : Fact FarDiscSmallnessOfJetBounds := ⟨farDiscSmallnessOfJetBounds_holds⟩

end MonopoleEquations
