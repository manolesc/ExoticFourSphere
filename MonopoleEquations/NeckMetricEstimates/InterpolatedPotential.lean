import MonopoleEquations.NeckMetricEstimates.ProfileBoundedPartDerivBounds
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations.ProfileSecondDerivLowerBound
open BubbleGluing

def interpolatedProfile (K : BubblingData) (M a b : ℝ) : ℝ :=
  (1 - smoothStep (a / (K.kappa * K.gluing.depth) - 1)) * profileBoundedPart (K.fullWidth⁻¹ * a, K.fullWidth⁻¹ * (K.constants.lengthOffset + b), K.fullWidth⁻¹ * K.constants.lengthOffset) +
  smoothStep (a / (K.kappa * K.gluing.depth) - 1) * profileBoundedPart (M⁻¹ * a, M⁻¹ * (K.constants.lengthOffset + b), M⁻¹ * K.constants.lengthOffset)

theorem modelPotential_sub_eq (A M a b : ℝ) : modelPotential A M (a - A) b = -2 * Real.log (a / A) - 2 * Real.log ((A + b) / A) +
    profileBoundedPart (M⁻¹ * a, M⁻¹ * (A + b), M⁻¹ * A) := by
  have e1 : A + (a - A) = a := by ring
  have e2 : 1 - M⁻¹ * (A + (a - A + b)) = 1 - (M⁻¹ * a + M⁻¹ * (A + b) - M⁻¹ * A) := by ring
  simp only [modelPotential, selfInteractionTerm, farInteractionTerm, profileBoundedPart, e1, e2]
  ring

theorem interpolatedPotential_eq (K : BubblingData) (p a b : ℝ) : K.interpolatedPotential p a b = -2 * Real.log (a / K.constants.lengthOffset) -
    2 * Real.log ((K.constants.lengthOffset + b) / K.constants.lengthOffset) + interpolatedProfile K (K.widthOfDepth p b) a b := by
  simp only [BubblingData.interpolatedPotential, modelPotential_sub_eq, interpolatedProfile]; ring

theorem potentialPerturbation_eq (K : BubblingData) (p a b : ℝ) : K.potentialPerturbation p (a, b) = -2 * Real.log (a / K.constants.lengthOffset) + interpolatedProfile K (K.widthOfDepth p b) a b -
    regularizedLogSincProfile (K.fullWidth⁻¹ * (K.constants.lengthOffset + b)) + regularizedLogSincProfile (K.fullWidth⁻¹ * K.constants.lengthOffset) := by
  simp only [BubblingData.potentialPerturbation, interpolatedPotential_eq, selfInteractionTerm]; ring

theorem isSmoothNear_modelPotential_and_sq_div_le_fderiv_fderiv [hP : Fact ProfileFunctionProperties] {A M a b : ℝ} (hA : 0 < A) (hM : 0 < M) (ha : 0 < a) (hb : 0 ≤ b)
    (h1 : a + b < M) (h2 : A + b < M) :
    IsSmoothNear (fun q : ℝ × ℝ => modelPotential A M (q.1 - A) q.2) (a, b) ∧ ∀ s t : ℝ, s ^ 2 / a ^ 2 + t ^ 2 / (A + b) ^ 2 ≤
      fderiv ℝ (fderiv ℝ fun q : ℝ × ℝ => modelPotential A M (q.1 - A) q.2) (a, b) (s, t) (s, t) := by
  have P := hP.out
  have ht : 0 ≤ M⁻¹ := by positivity
  have key : ∀ x, x < M → M⁻¹ * x < 1 := fun x hx => by rwa [inv_mul_lt_iff₀ hM, mul_one]
  obtain ⟨g1, g1'⟩ := P.inv_sq_le_deriv_deriv_ownTerm A M⁻¹ (a - A) hA ht (by linarith) (key _ (by linarith))
  obtain ⟨g2, g2'⟩ := P.inv_sq_le_deriv_deriv_ownTerm A M⁻¹ b hA ht (by linarith) (key _ (by linarith))
  obtain ⟨g3, g3'⟩ := P.deriv_deriv_farTerm_nonneg A M⁻¹ (a - A + b) ht (by linarith) (key _ (by linarith))
  have s1 : IsSmoothNear (fun q : ℝ × ℝ => selfInteractionTerm A M⁻¹ (q.1 - A)) (a, b) :=
    isSmoothNear_comp (F := selfInteractionTerm A M⁻¹) g1 (isSmoothNear_of_contDiff (by fun_prop) _)
  have s2 : IsSmoothNear (fun q : ℝ × ℝ => selfInteractionTerm A M⁻¹ q.2) (a, b) := isSmoothNear_comp (F := selfInteractionTerm A M⁻¹) g2 (isSmoothNear_of_contDiff (by fun_prop) _)
  have s3 : IsSmoothNear (fun q : ℝ × ℝ => farInteractionTerm A M⁻¹ (q.1 - A + q.2)) (a, b) :=
    isSmoothNear_comp (F := farInteractionTerm A M⁻¹) g3 (isSmoothNear_of_contDiff (by fun_prop) _)
  refine ⟨isSmoothNear_add (isSmoothNear_add s1 s2) s3, fun s t => ?_⟩
  unfold modelPotential
  rw [second_fderiv_add_apply (isSmoothNear_add s1 s2) s3, second_fderiv_add_apply s1 s2,
    second_fderiv_comp_linear_apply (ψ := fun q : ℝ × ℝ => q.1 - A) (ContinuousLinearMap.fst ℝ ℝ ℝ) (fun y => hasFDerivAt_fst.sub_const A) g1,
    second_fderiv_comp_linear_apply (ψ := fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (fun y => hasFDerivAt_snd) g2,
    second_fderiv_comp_linear_apply (ψ := fun q : ℝ × ℝ => q.1 - A + q.2) (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fun y => (hasFDerivAt_fst.sub_const A).add hasFDerivAt_snd) g3]
  have e1 : A + (a - A) = a := by ring
  rw [e1] at g1'
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.add_apply]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left g1' (sq_nonneg s), mul_le_mul_of_nonneg_left g2' (sq_nonneg t),
    mul_nonneg g3' (sq_nonneg (s + t))]

theorem bounds_of_numericalHypotheses {K : BubblingData} (h : K.NumericalHypotheses) : 10 ^ 16 ≤ K.gluing.depth ∧ K.kappa * √K.gluing.depth ≤ K.kappa * K.gluing.depth / 10 ^ 8 ∧
    K.kappa * K.gluing.depth ≤ K.gluing.depth / 10 ^ 6 ∧ 2 ≤ Real.log K.gluing.depth := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h6 : 10 ^ 8 ≤ √K.gluing.depth := by nlinarith [Real.sqrt_nonneg K.gluing.depth]
  have h7 : 0 ≤ K.gluing.depth := by
    by_contra hh
    rw [Real.sqrt_eq_zero_of_nonpos (not_le.1 hh).le] at h6
    norm_num at h6
  have h8 := Real.mul_self_sqrt h7
  have h9 : 10 ^ 16 ≤ K.gluing.depth := by nlinarith
  refine ⟨h9, ?_, by nlinarith, ?_⟩
  · have : √K.gluing.depth ≤ K.gluing.depth / 10 ^ 8 := by nlinarith
    rw [mul_div_assoc]; gcongr
  · rw [Real.le_log_iff_exp_le (by linarith)]
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

theorem widthOfDepth_eq_fullWidth {K : BubblingData} (h : K.NumericalHypotheses) (p b : ℝ) (hb : p ≤ 0 ∨ K.kappa * K.gluing.depth ≤ K.constants.lengthOffset + b) : K.widthOfDepth p b = K.fullWidth := by
  obtain ⟨n1, n2, n3, n4⟩ := bounds_of_numericalHypotheses h
  have hk : 0 < K.kappa * K.gluing.depth := mul_pos h.2.1 (by linarith)
  rcases hb with hb | hb
  · simp [BubblingData.widthOfDepth, BubblingData.widthExponent, Real.smoothTransition.zero_of_nonpos hb]
  · have : Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (div_nonneg hk.le (by linarith))
        ((div_le_one (by linarith)).2 hb)) (by linarith)
    simp [BubblingData.widthOfDepth, Real.smoothTransition.zero_of_nonpos this]

theorem widthOfDepth_eq_fullWidth_mul_exp {K : BubblingData} (h : K.NumericalHypotheses) (p b : ℝ) (h0 : 0 < K.constants.lengthOffset + b) (hb : K.constants.lengthOffset + b ≤ K.kappa * √K.gluing.depth) :
    K.widthOfDepth p b = K.fullWidth * Real.exp (K.widthExponent p) := by
  obtain ⟨n1, n2, n3, n4⟩ := bounds_of_numericalHypotheses h
  have hL : 0 < K.gluing.depth := by linarith
  have h1 : √K.gluing.depth ≤ K.kappa * K.gluing.depth / (K.constants.lengthOffset + b) := by
    rw [le_div_iff₀ h0]
    calc _ ≤ √K.gluing.depth * (K.kappa * √K.gluing.depth) := by gcongr
      _ = K.kappa * (√K.gluing.depth * √K.gluing.depth) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hL.le]
  have : 1 ≤ Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2) := by
    rw [one_le_div (by linarith), ← Real.log_sqrt hL.le]
    exact Real.log_le_log (Real.sqrt_pos.2 hL) h1
  simp [BubblingData.widthOfDepth, Real.smoothTransition.one_of_one_le this]

theorem two_mul_depth_add_two_le_fullWidth_le_widthOfDepth {K : BubblingData} (h : K.NumericalHypotheses) (p b : ℝ) : 2 * K.gluing.depth + 2 ≤ K.fullWidth ∧ K.fullWidth ≤ K.widthOfDepth p b := by
  obtain ⟨n1, n2, n3, n4⟩ := bounds_of_numericalHypotheses h
  have h1 : 2 * K.gluing.depth + 2 ≤ K.fullWidth := by unfold BubblingData.fullWidth; linarith [h.1]
  refine ⟨h1, le_mul_of_one_le_right (by linarith) (Real.one_le_exp ?_)⟩
  exact mul_nonneg (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _)

theorem isSmoothNear_interpolatedPotential [hP : Fact ProfileFunctionProperties] [hB : Fact ProfileJetBounds] {K : BubblingData} (h : K.NumericalHypotheses) {p a b : ℝ} (hr : K.IsAdmissibleHeightDepth p a b) :
    IsSmoothNear (K.potentialPerturbation p) (a, b) ∧ IsSmoothNear (fun q : ℝ × ℝ => K.interpolatedPotential p q.1 q.2) (a, b) ∧ IsSmoothNear (selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹) b := by
  have h1 : IsSmoothNear (K.potentialPerturbation p) (a, b) := isSmoothNear_comp (F := fun z : ℝ × ℝ × ℝ => K.potentialPerturbation z.1 z.2)
    (h := fun q : ℝ × ℝ => (p, q)) (hB.out.1 K h p a b hr).1 (isSmoothNear_of_contDiff (by fun_prop) _)
  obtain ⟨n1, n2, n3, n4⟩ := bounds_of_numericalHypotheses h
  have hM := (two_mul_depth_add_two_le_fullWidth_le_widthOfDepth h p b).1
  have hA := h.1
  have h2 : IsSmoothNear (selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹) b := (hP.out.inv_sq_le_deriv_deriv_ownTerm _ _ _ (by linarith) (inv_nonneg.2 (by linarith))
    (by linarith [hr.2.1]) (by
      rw [inv_mul_lt_iff₀ (by linarith), mul_one]; unfold BubblingData.fullWidth; linarith [hr.2.2.1])).1
  refine ⟨h1, ?_, h2⟩
  have := isSmoothNear_add h1 (isSmoothNear_comp (F := selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹) (h := fun q : ℝ × ℝ => q.2) (x := (a, b)) h2
    (isSmoothNear_of_contDiff (by fun_prop) _))
  simpa [BubblingData.potentialPerturbation] using this

theorem eventually_smoothStep_div_eq_min_rescale {k a : ℝ} (hk : 0 < k) (ha : 0 < a) (b : ℝ) : ∀ᶠ q : ℝ × ℝ in 𝓝 (a, b),
    smoothStep (q.1 / k - 1) = smoothStep (min a (3 * k) / k * (q.1 / a) - 1) ∧
    (smoothStep (q.1 / k - 1) = 1 ∨ min a (3 * k) = a) := by
  rcases le_total a (3 * k) with h | h
  · rw [min_eq_left h]
    refine Eventually.of_forall fun q => ⟨?_, Or.inr rfl⟩
    congr 2; field_simp
  · rw [min_eq_right h]
    have : ∀ᶠ q : ℝ × ℝ in 𝓝 (a, b), 2 / 3 * a < q.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds (by simp; linarith))
    filter_upwards [this] with q hq
    have h1 : smoothStep (q.1 / k - 1) = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, le_div_iff₀ hk]; linarith)
    refine ⟨?_, Or.inl h1⟩
    rw [h1]
    refine (Real.smoothTransition.one_of_one_le ?_).symm
    have : 2 / 3 ≤ q.1 / a := by rw [le_div_iff₀ ha]; linarith
    rw [mul_div_assoc, div_self hk.ne']; linarith

def rescaledRemainder (K : BubblingData) (M a b β : ℝ) (e : ℝ × ℝ → ℝ) (t : ℝ × ℝ) : ℝ :=
  (1 - smoothStep (min a (3 * (K.kappa * K.gluing.depth)) / (K.kappa * K.gluing.depth) * t.1 - 1)) *
    profileBoundedPart (scaledProfileArgs (min a (3 * (K.kappa * K.gluing.depth)) / K.fullWidth) ((K.constants.lengthOffset + b) / K.fullWidth) (β / K.fullWidth) (K.constants.lengthOffset / K.fullWidth) 1 t) +
  smoothStep (min a (3 * (K.kappa * K.gluing.depth)) / (K.kappa * K.gluing.depth) * t.1 - 1) *
    profileBoundedPart (scaledProfileArgs (a / M) ((K.constants.lengthOffset + b) / M) (β / M) (K.constants.lengthOffset / M) (e t) t)

theorem eventually_interpolatedProfile_eq_rescaledRemainder {K : BubblingData} (h : K.NumericalHypotheses) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (M b : ℝ) (e : ℝ × ℝ → ℝ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (a, b), ∀ M', M'⁻¹ = M⁻¹ * e (affineRescale a b β q) →
      interpolatedProfile K M' q.1 q.2 = rescaledRemainder K M a b β e (affineRescale a b β q) := by
  obtain ⟨n1, n2, n3, n4⟩ := bounds_of_numericalHypotheses h
  filter_upwards [eventually_smoothStep_div_eq_min_rescale (mul_pos h.2.1 (by linarith : 0 < K.gluing.depth)) ha b] with q ⟨h1, h2⟩ M' hM
  have e1 : ∀ N x : ℝ, scaledProfileArgs (a / N) ((K.constants.lengthOffset + b) / N) (β / N) (K.constants.lengthOffset / N) x (affineRescale a b β q) =
      (N⁻¹ * x * q.1, N⁻¹ * x * (K.constants.lengthOffset + q.2), N⁻¹ * x * K.constants.lengthOffset) := fun N x => by
    simp only [scaledProfileArgs, affineRescale, div_eq_mul_inv _ N]
    generalize N⁻¹ = n
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp
    ring
  unfold interpolatedProfile rescaledRemainder
  rw [e1, ← hM, show (affineRescale a b β q).1 = q.1 / a from rfl, ← h1]
  rcases h2 with h2 | h2
  · simp [h2]
  · rw [h2, e1, mul_one]

end MonopoleEquations.ProfileSecondDerivLowerBound
