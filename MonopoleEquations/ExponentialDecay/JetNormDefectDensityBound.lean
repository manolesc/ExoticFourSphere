import MonopoleEquations.ExponentialDecay.NormalizedMetricConnectionDerivatives
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbationJets
open PlanarFieldEquations

theorem norm_scaledMomentMap_le (τ : GaugeFactor 2 2 → ℝ) (v : MatterSpace) (a : Fin 3) :
    ‖(bifundamentalDoubletFirstRep.scaledMomentMap τ v v) a‖ ≤ ‖InfinitesimalGaugeAlgebra.couplingScale τ‖ * (‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖ * ‖v‖ * ‖v‖) := by
  simp only [QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm₂ _ _ _) (norm_nonneg _))

theorem norm_sq_spinorCovariantDeriv_add_le_defectDensity {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t') (c : ℂ → FieldSpace) (z : ℂ) :
    2 * ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ ^ 2 + couplingWeightedNormSq (doubletCouplings t₀ t') (antiSelfDualFieldStrength hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential c) (complexEmbedding z)) ≤ planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z := by
  have hq := (QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp t₀ t' (c z).snd).2 h0 h1.le
  have : 0 ≤ (‖(c z).snd‖ ^ 2 + 3 / 4 * hyperbolicPlaneProductMetric.scalarCurvature z) ^ 2 / 3 := by positivity
  unfold planarDefectDensity
  show _ ≤ 2 * ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ ^ 2 + _ + _ + _
  linarith

theorem exists_jetNormSq_le_defectDensity [Fact NormalizedMetricIdentities] [Fact InvariantUnderFiberTranslations] [Fact WarpedFrameFormulas] [Fact FrameChangeActionProperties] (t₀ t' U₀ : ℝ) (h0 : 1 ≤ t₀)
    (h1 : 2 < t') : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ b ≤ (1 : ℝ), ∀ z₀ c e, SmallDefectDiscSolution t₀ t' U₀ b z₀ c e →
      ∀ y, planeComplexCoord y ∈ ball z₀ 5 → (localConfigurationOnDisc z₀ c).jetNormSq bifundamentalDoubletFirstRep 0 y ≤ C₁ + C₂ * planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c (planeComplexCoord y) := by
  obtain ⟨MB, hMB0, hMB⟩ := exists_norm_iteratedFDeriv_evalPolynomial_le U₀
  set τ := doubletCouplings t₀ t'
  set Lsum := ∑ a : Fin 3, ‖equationGaugeComponent a‖
  set Cm := ‖InfinitesimalGaugeAlgebra.couplingScale τ‖ * (∑ a : Fin 3, ‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖) * U₀ ^ 2
  set P0 := Lsum * MB + Cm
  set Cs := ‖bifundamentalDoubletFirstRep.quaternionMul‖ * ‖imaginaryUnits 0‖ * U₀
  set T := 1 + t₀ + t'
  have hT : 0 ≤ T := by positivity
  refine ⟨3 * P0 ^ 2 + 8 * Cs ^ 2, T + 4, by positivity, by positivity, fun b hb z₀ c e hD y hy => ?_⟩
  set z := planeComplexCoord y
  have hΦ : ‖(c z).snd‖ ≤ U₀ := (hD.perturbedEquations_eq_zero_and_norm_le z hy).2
  have hU₀ : 0 ≤ U₀ := (norm_nonneg _).trans hΦ
  have hsw : bifundamentalDoubletFirstRep.curvatureResidual τ (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (liftedSpinor c) y = ((e z).eval (c z).snd).fst := by
    have e1 := ((Fact.out : InvariantUnderFiberTranslations) (normalizedHyperbolicProductMetric z₀) τ c c (spinorField c) y).1
    have e2 := (((Fact.out : NormalizedMetricIdentities) z₀).2 c (ball z₀ 5) isOpen_ball hD.contDiffOn_field z hy).1 τ
    have e3 := (hD.perturbedEquations_eq_zero_and_norm_le z hy).1
    simp only [perturbedEquations, sub_eq_zero] at e3
    rw [e1, e2, e3]
  have hfP : ∀ a, ‖selfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) y a‖ ≤ P0 := fun a => by
    have : selfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) y a = ((e z).eval (c z).snd).fst a + (bifundamentalDoubletFirstRep.scaledMomentMap τ (c z).snd (c z).snd) a := by
      rw [← hsw]; simp only [QuaternionicRepresentation.curvatureResidual, liftedSpinor, PiLp.sub_apply]; exact (sub_add_cancel _ _).symm
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hq : ‖e z‖ ≤ 1 := by
        have := hD.iteratedFDerivBoundedOn_perturbation 0 (Nat.zero_le _) z hy
        rw [norm_iteratedFDeriv_zero] at this; exact this.trans hb
      have hev : ‖(e z).eval (c z).snd‖ ≤ MB := by
        have := hMB 0 (Nat.zero_le _) (e z) (c z).snd hq hΦ
        rwa [norm_iteratedFDeriv_zero] at this
      calc ‖((e z).eval (c z).snd).fst a‖ = ‖equationGaugeComponent a ((e z).eval (c z).snd)‖ := rfl
        _ ≤ ‖equationGaugeComponent a‖ * MB := (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left hev (norm_nonneg _))
        _ ≤ Lsum * MB := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun a => ‖equationGaugeComponent a‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ a)) hMB0
    · refine (norm_scaledMomentMap_le τ _ a).trans ?_
      have hm : ‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖ ≤ ∑ a : Fin 3, ‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖ := Finset.single_le_sum
        (f := fun a => ‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
      have hv2 : ‖(c z).snd‖ * ‖(c z).snd‖ ≤ U₀ ^ 2 := by nlinarith [norm_nonneg (c z).snd]
      calc ‖InfinitesimalGaugeAlgebra.couplingScale τ‖ * (‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖ * ‖(c z).snd‖ * ‖(c z).snd‖)
          = ‖InfinitesimalGaugeAlgebra.couplingScale τ‖ * (‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖ * (‖(c z).snd‖ * ‖(c z).snd‖)) := by ring
        _ ≤ ‖InfinitesimalGaugeAlgebra.couplingScale τ‖ * ((∑ a : Fin 3, ‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖) * U₀ ^ 2) := by
          gcongr
        _ = Cm := by ring
  have hfM : ∑ a, ‖antiSelfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) y a‖ ^ 2 ≤ T * couplingWeightedNormSq τ (antiSelfDualFieldStrength hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential c) (complexEmbedding z)) := by
    have e1 : fieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) y = fieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z) :=
      ((Fact.out : InvariantUnderFiberTranslations) (normalizedHyperbolicProductMetric z₀) τ c c (spinorField c) y).2.2.1
    have e2 := (((Fact.out : NormalizedMetricIdentities) z₀).2 c (ball z₀ 5) isOpen_ball hD.contDiffOn_field z hy).2.2.1
    have : antiSelfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) y = antiSelfDualFieldStrength hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential c) (complexEmbedding z) := by
      rw [← e2]; simp only [antiSelfDualFieldStrength, e1]
    rw [this]; exact sum_norm_sq_le_couplingWeightedNormSq h0 h1 _
  have hCs : 0 ≤ Cs := by positivity
  have hcov : ∀ i, ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i (liftedSpinor c) y‖ ≤ ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ + Cs :=
    fun i => by
    have e0 := covariantDerivAlong_positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (liftedSpinor c) i y
    have e1 : covariantDeriv (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) (liftedSpinor c) y = spinorCovariantDeriv (normalizedHyperbolicProductMetric z₀) c (spinorField c) z :=
      ((Fact.out : InvariantUnderFiberTranslations) (normalizedHyperbolicProductMetric z₀) τ c c (spinorField c) y).2.2.2.1
    have e2 := (((Fact.out : NormalizedMetricIdentities) z₀).2 c (ball z₀ 5) isOpen_ball hD.contDiffOn_field z hy).2.1
    have hci : ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) i (liftedSpinor c) y‖ ≤
        ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ := by
      rw [← e2, ← e1]
      exact PiLp.norm_apply_le (covariantDeriv (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) (liftedSpinor c) y) i
    have hqs : ‖bifundamentalDoubletFirstRep.quaternionMul ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm y i) (liftedSpinor c y)‖ ≤ Cs := by
      calc _ ≤ ‖bifundamentalDoubletFirstRep.quaternionMul ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm y i)‖ * ‖liftedSpinor c y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖bifundamentalDoubletFirstRep.quaternionMul‖ * ‖(normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm y i‖) * ‖liftedSpinor c y‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (‖bifundamentalDoubletFirstRep.quaternionMul‖ * ‖imaginaryUnits 0‖) * U₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (norm_selfDualConnectionForm_le z₀ y hy i) (norm_nonneg _)) hΦ (norm_nonneg _)
            (by positivity)
    have : covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i (liftedSpinor c) y =
        covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) i (liftedSpinor c) y -
          bifundamentalDoubletFirstRep.quaternionMul ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm y i) (liftedSpinor c y) := by rw [e0]; abel
    rw [this]; exact (norm_sub_le _ _).trans (add_le_add hci hqs)
  rw [jetNormSq_zero_eq]
  show ∑ i, ∑ j, ‖fieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) y i j‖ ^ 2 +
    ∑ i, ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i (liftedSpinor c) y‖ ^ 2 ≤ _
  rw [sum_norm_fieldStrength_sq, Finset.sum_add_distrib]
  have hsdSum : ∑ a : Fin 3, ‖selfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) y a‖ ^ 2 ≤ 3 * P0 ^ 2 := by
    calc _ ≤ ∑ _a : Fin 3, P0 ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hfP a) 2
      _ = 3 * P0 ^ 2 := by simp
  have hC2 : ∑ i : Fin 4, ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i (liftedSpinor c) y‖ ^ 2 ≤
      8 * ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ ^ 2 + 8 * Cs ^ 2 := by
    calc _ ≤ ∑ _i : Fin 4, (2 * ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ ^ 2 + 2 * Cs ^ 2) := Finset.sum_le_sum fun i _ => by
          have h1 := hcov i
          have h2 := norm_nonneg (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i (liftedSpinor c) y)
          have h3 := norm_nonneg (spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z)
          nlinarith [sq_nonneg (‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ - Cs)]
      _ = 8 * ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ ^ 2 + 8 * Cs ^ 2 := by simp; ring
  have hdfc := norm_sq_spinorCovariantDeriv_add_le_defectDensity h0 h1 c z
  have hns := couplingWeightedNormSq_nonneg h0 h1 (antiSelfDualFieldStrength hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential c) (complexEmbedding z))
  have hn2 := sq_nonneg ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖
  have key : T * couplingWeightedNormSq τ (antiSelfDualFieldStrength hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential c) (complexEmbedding z)) + 8 * ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ ^ 2 ≤
      (T + 4) * planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z := by
    have := mul_le_mul_of_nonneg_left hdfc (by positivity : (0 : ℝ) ≤ T + 4)
    nlinarith [mul_nonneg hT hn2]
  linarith

end PolynomialPerturbationJets
end MonopoleEquations
