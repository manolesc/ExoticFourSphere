import MonopoleEquations.BubblingCompactness.ParallelTransportNormBounds
open scoped ContDiff Topology Quaternion
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace RayVelocityDifferenceBounds

theorem toQuaternion_add (x y : RealFourSpace) : toQuaternion (x + y) = toQuaternion x + toQuaternion y := by ext <;> simp [toQuaternion]
theorem toQuaternion_smul (c : ℝ) (x : RealFourSpace) : toQuaternion (c • x) = c • toQuaternion x := by ext <;> simp [toQuaternion]
theorem toQuaternion_sub (x y : RealFourSpace) : toQuaternion (x - y) = toQuaternion x - toQuaternion y := by ext <;> simp [toQuaternion]
def toQuaternionCLM : RealFourSpace →L[ℝ] ℍ := LinearMap.toContinuousLinearMap ⟨⟨toQuaternion, toQuaternion_add⟩, toQuaternion_smul⟩
@[simp] theorem toQuaternionCLM_apply (y : RealFourSpace) : toQuaternionCLM y = toQuaternion y := rfl
theorem ofQuaternion_add (p q : ℍ) : ofQuaternion (p + q) = ofQuaternion p + ofQuaternion q := by
  ext i; fin_cases i <;> simp [ofQuaternion, quaternionCoords]
theorem ofQuaternion_smul (c : ℝ) (p : ℍ) : ofQuaternion (c • p) = c • ofQuaternion p := by
  ext i; fin_cases i <;> simp [ofQuaternion, quaternionCoords]
theorem ofQuaternion_sub (p q : ℍ) : ofQuaternion (p - q) = ofQuaternion p - ofQuaternion q := by
  ext i; fin_cases i <;> simp [ofQuaternion, quaternionCoords]
def ofQuaternionCLM : ℍ →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap ⟨⟨ofQuaternion, ofQuaternion_add⟩, ofQuaternion_smul⟩
@[simp] theorem ofQuaternionCLM_apply (p : ℍ) : ofQuaternionCLM p = ofQuaternion p := rfl
@[simp] theorem toQuaternion_ofQuaternion (p : ℍ) : toQuaternion (ofQuaternion p) = p := by ext <;> simp [toQuaternion, ofQuaternion, quaternionCoords]
theorem norm_toQuaternion (y : RealFourSpace) : ‖toQuaternion y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self,
    EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Quaternion.normSq_def']
  simp [toQuaternion, Fin.sum_univ_four]
theorem norm_ofQuaternion (p : ℍ) : ‖ofQuaternion p‖ = ‖p‖ := by rw [← norm_toQuaternion, toQuaternion_ofQuaternion]

def rayQuaternion (Y θ : RealFourSpace) (R τ : ℝ) : ℍ := toQuaternion (τ • Y + R • θ)
def rayVelocity (Y θ : RealFourSpace) (R τ : ℝ) : RealFourSpace :=
  ofQuaternion (-(rayQuaternion Y θ R τ)⁻¹ + τ • ((rayQuaternion Y θ R τ)⁻¹ * toQuaternion Y * (rayQuaternion Y θ R τ)⁻¹))

theorem rayInChartAtInfinity_eq (Y θ : RealFourSpace) (R : ℝ) : rayInChartAtInfinity Y θ R = fun τ => ofQuaternionCLM (-(τ • (rayQuaternion Y θ R τ)⁻¹)) := by
  funext τ; rfl

theorem hasDerivAt_rayInChartAtInfinity {Y θ : RealFourSpace} {R τ : ℝ} (h : rayQuaternion Y θ R τ ≠ 0) :
    HasDerivAt (rayInChartAtInfinity Y θ R) (rayVelocity Y θ R τ) τ := by
  have h1 : HasDerivAt (fun t : ℝ => t • Y + R • θ) Y τ := by
    simpa using ((hasDerivAt_id τ).smul_const Y).add_const (R • θ)
  have hq : HasDerivAt (fun t => rayQuaternion Y θ R t) (toQuaternion Y) τ := by
    exact toQuaternionCLM.hasFDerivAt.comp_hasDerivAt τ h1
  have hi : HasDerivAt (fun t => (rayQuaternion Y θ R t)⁻¹) (-((rayQuaternion Y θ R τ)⁻¹ * toQuaternion Y * (rayQuaternion Y θ R τ)⁻¹)) τ := by
    have := (hasFDerivAt_inv' (𝕜 := ℝ) h).comp_hasDerivAt τ hq
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply] at this
    exact this
  have hs := ((hasDerivAt_id τ).smul hi).neg
  have hfin : HasDerivAt (fun t => ofQuaternionCLM (-(t • (rayQuaternion Y θ R t)⁻¹)))
      (ofQuaternionCLM (-(τ • -((rayQuaternion Y θ R τ)⁻¹ * toQuaternion Y * (rayQuaternion Y θ R τ)⁻¹) + (1 : ℝ) • (rayQuaternion Y θ R τ)⁻¹))) τ :=
    ofQuaternionCLM.hasFDerivAt.comp_hasDerivAt τ hs
  rw [rayInChartAtInfinity_eq]
  refine hfin.congr_deriv ?_
  rw [ofQuaternionCLM_apply, rayVelocity]
  congr 1
  simp only [one_smul, smul_neg]
  abel

theorem one_le_norm_rayQuaternion {Y θ : RealFourSpace} {ρ R τ : ℝ} (hY : ‖Y‖ ≤ ρ) (hθ : ‖θ‖ = 1) (hR : ρ + 1 ≤ R)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : 1 ≤ ‖rayQuaternion Y θ R τ‖ := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hY
  rw [rayQuaternion, norm_toQuaternion]
  have h := norm_sub_norm_le (R • θ) (-(τ • Y))
  have e : R • θ - -(τ • Y) = τ • Y + R • θ := by abel
  rw [e, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hτ.1,
    abs_of_nonneg (by linarith), hθ] at h
  nlinarith [hτ.2, norm_nonneg Y, hτ.1]

theorem norm_rayQuaternion_sub (Y θ θ' : RealFourSpace) (R τ : ℝ) : ‖rayQuaternion Y θ R τ - rayQuaternion Y θ' R τ‖ = |R| * ‖θ - θ'‖ := by
  rw [rayQuaternion, rayQuaternion, ← toQuaternion_sub, norm_toQuaternion]
  have e : τ • Y + R • θ - (τ • Y + R • θ') = R • (θ - θ') := by module
  rw [e, norm_smul, Real.norm_eq_abs]

section
variable {a b : ℍ}
theorem ne_zero_of_one_le_norm (ha : 1 ≤ ‖a‖) : a ≠ 0 := by
  intro h; rw [h, norm_zero] at ha; linarith
theorem norm_inv_le_one_of_one_le_norm (ha : 1 ≤ ‖a‖) : ‖a⁻¹‖ ≤ 1 := by
  rw [norm_inv]; exact inv_le_one_of_one_le₀ ha
theorem norm_inv_sub_inv_le_of_one_le_norm (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖) : ‖a⁻¹ - b⁻¹‖ ≤ ‖a - b‖ := by
  rw [inv_sub_inv' (ne_zero_of_one_le_norm ha) (ne_zero_of_one_le_norm hb), norm_mul, norm_mul, norm_sub_rev b a]
  calc ‖a⁻¹‖ * ‖a - b‖ * ‖b⁻¹‖ ≤ 1 * ‖a - b‖ * 1 := by gcongr <;> [exact norm_inv_le_one_of_one_le_norm ha; exact norm_inv_le_one_of_one_le_norm hb]
    _ = _ := by ring
theorem norm_neg_inv_add_smul_inv_mul_inv_le (y : ℍ) {τ : ℝ} (ha : 1 ≤ ‖a‖) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖-a⁻¹ + τ • (a⁻¹ * y * a⁻¹)‖ ≤ 1 + ‖y‖ := by
  have h1 := norm_inv_le_one_of_one_le_norm ha
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul, norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
  have h2 : τ * (‖a⁻¹‖ * ‖y‖ * ‖a⁻¹‖) ≤ 1 * (1 * ‖y‖ * 1) := by
    gcongr
    · exact hτ.2
  linarith
theorem norm_neg_inv_add_smul_inv_mul_inv_sub_le (y : ℍ) {τ : ℝ} (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖(-a⁻¹ + τ • (a⁻¹ * y * a⁻¹)) - (-b⁻¹ + τ • (b⁻¹ * y * b⁻¹))‖ ≤ (1 + 2 * ‖y‖) * ‖a - b‖ := by
  have hia := norm_inv_le_one_of_one_le_norm ha
  have hib := norm_inv_le_one_of_one_le_norm hb
  have hd := norm_inv_sub_inv_le_of_one_le_norm ha hb
  have h1 : a⁻¹ * y * a⁻¹ - b⁻¹ * y * b⁻¹ = (a⁻¹ - b⁻¹) * y * a⁻¹ + b⁻¹ * y * (a⁻¹ - b⁻¹) := by
    noncomm_ring
  have e : (-a⁻¹ + τ • (a⁻¹ * y * a⁻¹)) - (-b⁻¹ + τ • (b⁻¹ * y * b⁻¹)) =
      (b⁻¹ - a⁻¹) + τ • (a⁻¹ * y * a⁻¹ - b⁻¹ * y * b⁻¹) := by rw [smul_sub]; abel
  rw [e, h1]
  have t1 : ‖(a⁻¹ - b⁻¹) * y * a⁻¹‖ ≤ ‖a - b‖ * ‖y‖ := by
    rw [norm_mul, norm_mul]
    calc ‖a⁻¹ - b⁻¹‖ * ‖y‖ * ‖a⁻¹‖ ≤ ‖a - b‖ * ‖y‖ * 1 := by gcongr
      _ = _ := by ring
  have t2 : ‖b⁻¹ * y * (a⁻¹ - b⁻¹)‖ ≤ ‖a - b‖ * ‖y‖ := by
    rw [norm_mul, norm_mul]
    calc ‖b⁻¹‖ * ‖y‖ * ‖a⁻¹ - b⁻¹‖ ≤ 1 * ‖y‖ * ‖a - b‖ := by gcongr
      _ = _ := by ring
  have t3 : ‖τ • ((a⁻¹ - b⁻¹) * y * a⁻¹ + b⁻¹ * y * (a⁻¹ - b⁻¹))‖ ≤ 2 * ‖y‖ * ‖a - b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    have := norm_add_le ((a⁻¹ - b⁻¹) * y * a⁻¹) (b⁻¹ * y * (a⁻¹ - b⁻¹))
    have h0 : 0 ≤ ‖(a⁻¹ - b⁻¹) * y * a⁻¹ + b⁻¹ * y * (a⁻¹ - b⁻¹)‖ := norm_nonneg _
    nlinarith [hτ.2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_sub_rev] at hd
  nlinarith
end

end RayVelocityDifferenceBounds
end MonopoleEquations
