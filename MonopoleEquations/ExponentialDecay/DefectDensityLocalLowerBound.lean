import MonopoleEquations.ExponentialDecay.CovariantDerivativeJetBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SpinConnectionCoefficientBounds
open PlanarFieldEquations

theorem exists_le_of_integral_le_of_deriv_bounded {η K : ℝ} (hη : 0 < η) (hK : 0 < K) : ∃ b > 0, ∀ (z₀ : ℂ) (G : RealFourSpace → ℝ)
    (g : ℂ → ℝ) (z : ℂ), z ∈ ball z₀ 1 →
    (∀ w ∈ ball z₀ 2, DifferentiableAt ℝ G (complexEmbedding w) ∧ |(normalizedHyperbolicProductMetric z₀).orthonormalFrame.directionalDeriv 0 G (complexEmbedding w)| ≤ K ∧
      |(normalizedHyperbolicProductMetric z₀).orthonormalFrame.directionalDeriv 2 G (complexEmbedding w)| ≤ K) →
    IntegrableOn g (ball z 1) → (∀ w ∈ ball z 1, 0 ≤ g w ∧ G (complexEmbedding w) ≤ g w) →
    ∫ w in ball z 1, g w ≤ b → G (complexEmbedding z) ≤ η := by
  obtain ⟨b, hb, H⟩ := exists_pos_le_of_integral_le_of_linear_lower_bound (volume : Measure ℂ) hη (by positivity : (0 : ℝ) < 2 * K) one_pos
  refine ⟨b, hb, fun z₀ G g z hz hG hg hgg hint => ?_⟩
  have hsub : ball z 1 ⊆ ball z₀ 2 := by
    intro w hw
    rw [mem_ball] at hw hz ⊢
    linarith [dist_triangle w z z₀]
  refine H z (fun w => G (complexEmbedding w)) g hg (fun w hw => (hgg w hw).1) (fun w hw => (hgg w hw).2)
    (fun w hw => ?_) hint
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w => G (complexEmbedding w)) (f' := fun w => (fderiv ℝ G (complexEmbedding w)).comp complexEmbeddingL)
    (s := ball z₀ 2) (fun w hw => (hasFDerivAt_comp_complexEmbedding z₀ w (hG w hw).1).hasFDerivWithinAt)
    (fun w hw => norm_fderiv_comp_complexEmbeddingL_le z₀ w (hG w hw).2.1 (hG w hw).2.2) (convex_ball _ _)
    (hsub (mem_ball_self one_pos)) (hsub hw)
  rw [Real.norm_eq_abs] at this
  have := (abs_le.1 this).1
  linarith

theorem doubletCouplings_pos {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') (f : GaugeFactor 2 2) : 0 < doubletCouplings t₀ t' f := by
  rcases f with f | f <;> fin_cases f <;> simp [doubletCouplings] <;> linarith

theorem defectDensity_lower_bounds (hMZ : InterpolatedMetricFamilyProperties) {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') (c : ℂ → FieldSpace) (z : ℂ) :
    0 ≤ planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z ∧ 2 * ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ ^ 2 ≤ planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z ∧
    doubletFirstDefect t₀ t' (spinorField c z) ≤ planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z ∧ (‖spinorField c z‖ ^ 2 - 3) ^ 2 ≤ 3 * planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z := by
  obtain ⟨-, -, -, -, hsc, -⟩ := hMZ
  have hq : 0 ≤ doubletFirstDefect t₀ t' (spinorField c z) := (QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp t₀ t' (spinorField c z)).2 h₀ h'.le
  have hn : 0 ≤ couplingWeightedNormSq (doubletCouplings t₀ t') (antiSelfDualFieldStrength hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential c) (complexEmbedding z)) := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun α _ => ?_
    exact div_nonneg (sq_nonneg _) (doubletCouplings_pos h₀ h' _).le
  have e : planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z = 2 * ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ ^ 2 +
      couplingWeightedNormSq (doubletCouplings t₀ t') (antiSelfDualFieldStrength hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential c) (complexEmbedding z)) + doubletFirstDefect t₀ t' (spinorField c z) +
      (‖spinorField c z‖ ^ 2 - 3) ^ 2 / 3 := by
    simp only [planarDefectDensity, (hsc z).1]
    congr 2
    simp only [spinorField]
    ring
  rw [e]
  have h1 := sq_nonneg (‖spinorField c z‖ ^ 2 - 3)
  have h2 := sq_nonneg ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖
  refine ⟨by positivity, by linarith, by linarith, by linarith⟩

end SpinConnectionCoefficientBounds
end MonopoleEquations
