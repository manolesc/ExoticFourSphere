import MonopoleEquations.BubblingCompactness.RayQuaternionInverseBounds
open scoped ContDiff Topology Quaternion
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace RayVelocityDifferenceBounds
variable {r s : ℕ}

theorem continuousAt_rayVelocity {Y θ : RealFourSpace} {R τ : ℝ} (hne : rayQuaternion Y θ R τ ≠ 0) : ContinuousAt (rayVelocity Y θ R) τ := by
  have hqc : Continuous (fun t => rayQuaternion Y θ R t) := toQuaternionCLM.continuous.comp (by fun_prop)
  have hinv : ContinuousAt (fun t => (rayQuaternion Y θ R t)⁻¹) τ := hqc.continuousAt.inv₀ hne
  have h2 : ContinuousAt (fun t => -(rayQuaternion Y θ R t)⁻¹ + t • ((rayQuaternion Y θ R t)⁻¹ * toQuaternion Y * (rayQuaternion Y θ R t)⁻¹)) τ :=
    hinv.neg.add (continuousAt_id.smul ((hinv.mul continuousAt_const).mul hinv))
  exact (ofQuaternionCLM.continuous.continuousAt.comp h2 : _)

theorem parallelTransport_deriv_eq_rayVelocity [Fact OrderedExponentialProperties] {A : GaugePotential r s} (hA : Continuous A) {Y θ : RealFourSpace} {ρ R : ℝ}
    (hY : ‖Y‖ ≤ ρ) (hθ : ‖θ‖ = 1) (hR : ρ + 1 ≤ R) :
    ContinuousOn (fun τ => contract (rayVelocity Y θ R τ) (A (rayInChartAtInfinity Y θ R τ))) (Icc 0 1) ∧
    (parallelTransport fun τ => contract (deriv (rayInChartAtInfinity Y θ R) τ) (A (rayInChartAtInfinity Y θ R τ))) =
      parallelTransport fun τ => contract (rayVelocity Y θ R τ) (A (rayInChartAtInfinity Y θ R τ)) := by
  have hne : ∀ τ ∈ Icc (0 : ℝ) 1, rayQuaternion Y θ R τ ≠ 0 := fun τ hτ => ne_zero_of_one_le_norm (one_le_norm_rayQuaternion hY hθ hR hτ)
  have hcr : ContinuousOn (rayInChartAtInfinity Y θ R) (Icc 0 1) := fun τ hτ =>
    (hasDerivAt_rayInChartAtInfinity (hne τ hτ)).continuousAt.continuousWithinAt
  have hcd : ContinuousOn (rayVelocity Y θ R) (Icc 0 1) := fun τ hτ =>
    (continuousAt_rayVelocity (hne τ hτ)).continuousWithinAt
  have hc := continuousOn_contract hcd (hA.comp_continuousOn hcr)
  refine ⟨hc, ?_⟩
  obtain ⟨-, -, h3, -⟩ := (Fact.out : OrderedExponentialProperties) r s _ hc
  refine (h3 _ (fun τ hτ => ?_)).symm
  dsimp only
  rw [(hasDerivAt_rayInChartAtInfinity (hne τ hτ)).deriv]
  rfl

theorem norm_rayInChartAtInfinity_le_one {Y θ : RealFourSpace} {ρ R τ : ℝ} (hY : ‖Y‖ ≤ ρ) (hθ : ‖θ‖ = 1) (hR : ρ + 1 ≤ R)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : ‖rayInChartAtInfinity Y θ R τ‖ ≤ 1 := by
  have ha := one_le_norm_rayQuaternion hY hθ hR hτ
  show ‖ofQuaternion (-(τ • (rayQuaternion Y θ R τ)⁻¹))‖ ≤ 1
  rw [norm_ofQuaternion, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
  have := norm_inv_le_one_of_one_le_norm ha
  nlinarith [hτ.2, norm_nonneg (rayQuaternion Y θ R τ)⁻¹]

theorem norm_rayInChartAtInfinity_sub_le {Y θ θ' : RealFourSpace} {ρ R τ : ℝ} (hY : ‖Y‖ ≤ ρ) (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1)
    (hR : ρ + 1 ≤ R) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖rayInChartAtInfinity Y θ R τ - rayInChartAtInfinity Y θ' R τ‖ ≤ R * ‖θ - θ'‖ := by
  have ha := one_le_norm_rayQuaternion hY hθ hR hτ
  have hb := one_le_norm_rayQuaternion hY hθ' hR hτ
  have hR0 : 0 ≤ R := by linarith [(norm_nonneg Y).trans hY]
  show ‖ofQuaternion (-(τ • (rayQuaternion Y θ R τ)⁻¹)) - ofQuaternion (-(τ • (rayQuaternion Y θ' R τ)⁻¹))‖ ≤ R * ‖θ - θ'‖
  rw [← ofQuaternion_sub, norm_ofQuaternion, neg_sub_neg, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hτ.1, norm_sub_rev]
  have h1 := norm_inv_sub_inv_le_of_one_le_norm ha hb
  rw [norm_rayQuaternion_sub, abs_of_nonneg hR0] at h1
  nlinarith [hτ.2, norm_nonneg ((rayQuaternion Y θ R τ)⁻¹ - (rayQuaternion Y θ' R τ)⁻¹), norm_nonneg (θ - θ')]

theorem norm_rayVelocity_le {Y θ : RealFourSpace} {ρ R τ : ℝ} (hY : ‖Y‖ ≤ ρ) (hθ : ‖θ‖ = 1) (hR : ρ + 1 ≤ R)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : ‖rayVelocity Y θ R τ‖ ≤ 1 + ρ := by
  rw [rayVelocity, norm_ofQuaternion]
  refine (norm_neg_inv_add_smul_inv_mul_inv_le _ (one_le_norm_rayQuaternion hY hθ hR hτ) hτ).trans ?_
  rw [norm_toQuaternion]; linarith

theorem norm_rayVelocity_sub_le {Y θ θ' : RealFourSpace} {ρ R τ : ℝ} (hY : ‖Y‖ ≤ ρ) (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1)
    (hR : ρ + 1 ≤ R) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖rayVelocity Y θ R τ - rayVelocity Y θ' R τ‖ ≤ (1 + 2 * ρ) * (R * ‖θ - θ'‖) := by
  have hR0 : 0 ≤ R := by linarith [(norm_nonneg Y).trans hY]
  rw [rayVelocity, rayVelocity, ← ofQuaternion_sub, norm_ofQuaternion]
  refine (norm_neg_inv_add_smul_inv_mul_inv_sub_le _ (one_le_norm_rayQuaternion hY hθ hR hτ) (one_le_norm_rayQuaternion hY hθ' hR hτ) hτ).trans ?_
  rw [norm_toQuaternion, norm_rayQuaternion_sub, abs_of_nonneg hR0]
  gcongr

theorem norm_parallelTransport_along_ray_sub_le [Fact OrderedExponentialProperties] {A A' : GaugePotential r s} (hA : Continuous A) (hA' : Continuous A')
    {Y θ θ' : RealFourSpace} {ρ R M K dd : ℝ} (hY : ‖Y‖ ≤ ρ) (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) (hR : ρ + 1 ≤ R)
    (hM : ∀ p ∈ closedBall (0 : RealFourSpace) 1, ‖A p‖ ≤ M)
    (hK : ∀ p ∈ closedBall (0 : RealFourSpace) 1, ∀ p' ∈ closedBall (0 : RealFourSpace) 1, ‖A p - A' p'‖ ≤ K * (dd + ‖p - p'‖))
    (hK0 : 0 ≤ K) :
    ‖parallelTransport fun τ => contract (deriv (rayInChartAtInfinity Y θ R) τ) (A (rayInChartAtInfinity Y θ R τ))‖ ≤ 1 ∧
    ‖(parallelTransport fun τ => contract (deriv (rayInChartAtInfinity Y θ R) τ) (A (rayInChartAtInfinity Y θ R τ))) -
      parallelTransport fun τ => contract (deriv (rayInChartAtInfinity Y θ' R) τ) (A' (rayInChartAtInfinity Y θ' R τ))‖ ≤
      (1 + 2 * ρ) * (R * ‖θ - θ'‖) * M + (1 + ρ) * (K * (dd + R * ‖θ - θ'‖)) := by
  obtain ⟨hc, he⟩ := parallelTransport_deriv_eq_rayVelocity hA hY hθ hR
  obtain ⟨hc', he'⟩ := parallelTransport_deriv_eq_rayVelocity hA' hY hθ' hR
  rw [he, he']
  refine ⟨norm_parallelTransport_le_one _ hc, norm_parallelTransport_sub_le _ _ hc hc' fun τ hτ => ?_⟩
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hY
  have hp : rayInChartAtInfinity Y θ R τ ∈ closedBall (0 : RealFourSpace) 1 := by
    rw [mem_closedBall, dist_zero_right]; exact norm_rayInChartAtInfinity_le_one hY hθ hR hτ
  have hp' : rayInChartAtInfinity Y θ' R τ ∈ closedBall (0 : RealFourSpace) 1 := by
    rw [mem_closedBall, dist_zero_right]; exact norm_rayInChartAtInfinity_le_one hY hθ' hR hτ
  refine (norm_contract_sub_contract_le _ _ _ _).trans (add_le_add ?_ ?_)
  · exact mul_le_mul (norm_rayVelocity_sub_le hY hθ hθ' hR hτ) (hM _ hp) (norm_nonneg _)
      (by have := norm_nonneg (θ - θ'); have : 0 ≤ R := by linarith
          positivity)
  · refine mul_le_mul (norm_rayVelocity_le hY hθ' hR hτ) ((hK _ hp _ hp').trans ?_) (norm_nonneg _)
      (by positivity)
    gcongr
    exact norm_rayInChartAtInfinity_sub_le hY hθ hθ' hR hτ

theorem norm_segmentParallelTransport_le_one_and_norm_sub_le [Fact OrderedExponentialProperties] {A A' : GaugePotential r s} (hA : Continuous A) (hA' : Continuous A')
    {Y θ θ' : RealFourSpace} {ρ R M K dd : ℝ} (hY : ‖Y‖ ≤ ρ) (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) (hR : 0 ≤ R)
    (hM : ∀ p ∈ closedBall (0 : RealFourSpace) (ρ + R), ‖A p‖ ≤ M)
    (hK : ∀ p ∈ closedBall (0 : RealFourSpace) (ρ + R), ∀ p' ∈ closedBall (0 : RealFourSpace) (ρ + R),
      ‖A p - A' p'‖ ≤ K * (dd + ‖p - p'‖)) (hK0 : 0 ≤ K) :
    ‖segmentParallelTransport A (Y + R • θ) Y‖ ≤ 1 ∧
    ‖segmentParallelTransport A (Y + R • θ) Y - segmentParallelTransport A' (Y + R • θ') Y‖ ≤
      R * ‖θ - θ'‖ * M + R * (K * (dd + R * ‖θ - θ'‖)) := by
  rw [segmentParallelTransport_eq_parallelTransport, segmentParallelTransport_eq_parallelTransport]
  have hcont : ∀ (B : GaugePotential r s) (w : RealFourSpace), Continuous B → ContinuousOn
      (fun σ : ℝ => contract (Y - (Y + R • w)) (B (Y + R • w + σ • (Y - (Y + R • w))))) (Icc 0 1) :=
    fun B w hB => continuousOn_contract continuousOn_const (hB.comp_continuousOn (by fun_prop))
  refine ⟨norm_parallelTransport_le_one _ (hcont A θ hA), norm_parallelTransport_sub_le _ _ (hcont A θ hA) (hcont A' θ' hA') fun σ hσ => ?_⟩
  have ept : ∀ w : RealFourSpace, Y + R • w + σ • (Y - (Y + R • w)) = Y + (R * (1 - σ)) • w := fun w => by module
  have hs0 : 0 ≤ R * (1 - σ) := mul_nonneg hR (by linarith [hσ.2])
  have hs1 : R * (1 - σ) ≤ R := by nlinarith [hσ.1]
  have hin : ∀ w : RealFourSpace, ‖w‖ = 1 → Y + (R * (1 - σ)) • w ∈ closedBall (0 : RealFourSpace) (ρ + R) := fun w hw => by
    rw [mem_closedBall, dist_zero_right]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, hw]; linarith
  simp only [ept]
  have eu : Y - (Y + R • θ) - (Y - (Y + R • θ')) = R • (θ' - θ) := by module
  have eu' : Y - (Y + R • θ') = -(R • θ') := by abel
  refine (norm_contract_sub_contract_le _ _ _ _).trans (add_le_add ?_ ?_)
  · rw [eu, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (hM _ (hin θ hθ)) (by positivity)
  · rw [eu', norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, hθ', mul_one]
    refine mul_le_mul_of_nonneg_left ((hK _ (hin θ hθ) _ (hin θ' hθ')).trans ?_) hR
    gcongr
    have e2 : Y + (R * (1 - σ)) • θ - (Y + (R * (1 - σ)) • θ') = (R * (1 - σ)) • (θ - θ') := by module
    rw [e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    gcongr

end RayVelocityDifferenceBounds
end MonopoleEquations
