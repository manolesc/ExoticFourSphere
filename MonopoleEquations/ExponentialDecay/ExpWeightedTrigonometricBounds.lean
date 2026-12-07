import MonopoleEquations.ExponentialDecay.ExpLogIteratedDerivBounds
open scoped ContDiff Topology Nat Quaternion
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {S : Set ℂ}

lemma iteratedFDerivNorm_comp_clm_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ → X}
    (hT : ContDiff ℝ ∞ T) (L : ℂ →L[ℝ] ℝ) (j : ℕ) (w : ℂ) :
    iteratedFDerivNorm j (fun w => T (L w)) w ≤ ‖iteratedFDeriv ℝ j T (L w)‖ * ‖L‖ ^ j := by
  have hfun : (fun w => T (L w)) = T ∘ L := rfl
  simp only [iteratedFDerivNorm]
  rw [hfun, L.iteratedFDeriv_comp_right hT w (natCast_le_top j)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact le_rfl

lemma expWeightedDerivBounds_exp_mul_re (b B : ℝ) (hb : |b| ≤ B) : ExpWeightedDerivBounds S b (fun j => B ^ j) (fun w => Real.exp (b * w.re)) := by
  set L : ℂ →L[ℝ] ℝ := b • Complex.reCLM with hL
  have hLw : ∀ w : ℂ, L w = b * w.re := fun w => by simp [hL]
  have hLn : ‖L‖ ≤ B := by
    refine (norm_smul_le b Complex.reCLM).trans ?_
    rw [Complex.reCLM_norm, mul_one, Real.norm_eq_abs]; exact hb
  have hB0 : 0 ≤ B := (abs_nonneg b).trans hb
  have hfun : (fun w : ℂ => Real.exp (b * w.re)) = fun w => Real.exp (L w) := by funext w; rw [hLw]
  refine ⟨(Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)).contDiffOn,
    fun j => pow_nonneg hB0 j, fun j w _ => ?_⟩
  rw [hfun]
  refine (iteratedFDerivNorm_comp_clm_le Real.contDiff_exp L j w).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, hLw,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hLn j) (Real.exp_pos _).le

lemma norm_smul_imCLM_le (b B : ℝ) (hb : |b| ≤ B) : ‖b • Complex.imCLM‖ ≤ B := by
  refine (norm_smul_le b Complex.imCLM).trans ?_
  rw [Complex.imCLM_norm, mul_one, Real.norm_eq_abs]; exact hb

lemma expWeightedDerivBounds_cos_mul_im (b B : ℝ) (hb : |b| ≤ B) : ExpWeightedDerivBounds S 0 (fun j => B ^ j) (fun w => Real.cos (b * w.im)) := by
  set L : ℂ →L[ℝ] ℝ := b • Complex.imCLM with hL
  have hLw : ∀ w : ℂ, L w = b * w.im := fun w => by simp [hL]
  have hB0 : 0 ≤ B := (abs_nonneg b).trans hb
  have hfun : (fun w : ℂ => Real.cos (b * w.im)) = fun w => Real.cos (L w) := by funext w; rw [hLw]
  refine ⟨(Real.contDiff_cos.comp (contDiff_const.mul Complex.imCLM.contDiff)).contDiffOn,
    fun j => pow_nonneg hB0 j, fun j w _ => ?_⟩
  rw [hfun, zero_mul, Real.exp_zero, mul_one]
  refine (iteratedFDerivNorm_comp_clm_le Real.contDiff_cos L j w).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  calc |iteratedDeriv j Real.cos (L w)| * ‖L‖ ^ j ≤ 1 * B ^ j :=
        mul_le_mul (Real.abs_iteratedDeriv_cos_le_one j _) (pow_le_pow_left₀ (norm_nonneg _) (norm_smul_imCLM_le b B hb) j)
          (by positivity) zero_le_one
    _ = B ^ j := one_mul _

lemma expWeightedDerivBounds_sin_mul_im (b B : ℝ) (hb : |b| ≤ B) : ExpWeightedDerivBounds S 0 (fun j => B ^ j) (fun w => Real.sin (b * w.im)) := by
  set L : ℂ →L[ℝ] ℝ := b • Complex.imCLM with hL
  have hLw : ∀ w : ℂ, L w = b * w.im := fun w => by simp [hL]
  have hB0 : 0 ≤ B := (abs_nonneg b).trans hb
  have hfun : (fun w : ℂ => Real.sin (b * w.im)) = fun w => Real.sin (L w) := by funext w; rw [hLw]
  refine ⟨(Real.contDiff_sin.comp (contDiff_const.mul Complex.imCLM.contDiff)).contDiffOn,
    fun j => pow_nonneg hB0 j, fun j w _ => ?_⟩
  rw [hfun, zero_mul, Real.exp_zero, mul_one]
  refine (iteratedFDerivNorm_comp_clm_le Real.contDiff_sin L j w).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  calc |iteratedDeriv j Real.sin (L w)| * ‖L‖ ^ j ≤ 1 * B ^ j :=
        mul_le_mul (Real.abs_iteratedDeriv_sin_le_one j _) (pow_le_pow_left₀ (norm_nonneg _) (norm_smul_imCLM_le b B hb) j)
          (by positivity) zero_le_one
    _ = B ^ j := one_mul _

lemma ExpWeightedDerivBounds.smul_const {f : ℂ → ℝ} {a : ℝ} {C : ℕ → ℝ} (hS : IsOpen S) (h : ExpWeightedDerivBounds S a C f) (x : A) :
    ExpWeightedDerivBounds S a (fun j => ‖x‖ * C j) (fun w => f w • x) := by
  have := h.continuousLinearMap_comp hS ((ContinuousLinearMap.id ℝ ℝ).smulRight x)
  refine (this.of_eqOn hS (fun w _ => by simp)).mono_bound fun j => ?_
  refine mul_le_mul_of_nonneg_right ?_ (h.const_nonneg j)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun t => ?_
  simp [norm_smul, mul_comm]

lemma norm_quaternionExpJ (α : ℝ) : ‖quaternionExpJ α‖ = 1 := by
  have h : ‖quaternionExpJ α‖ * ‖quaternionExpJ α‖ = Real.cos α ^ 2 + Real.sin α ^ 2 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [quaternionExpJ, quaternionMk]
  rw [Real.cos_sq_add_sin_sq] at h
  nlinarith [norm_nonneg (quaternionExpJ α)]

lemma quaternionExpJ_eq (α : ℝ) : quaternionExpJ α = Real.cos α • (1 : ℍ) + Real.sin α • quaternionMk 0 0 1 0 := by
  ext <;> simp [quaternionExpJ]

lemma expWeightedDerivBounds_quaternionExpJ_mul_im (hS : IsOpen S) (b B : ℝ) (hb : |b| ≤ B) :
    ExpWeightedDerivBounds S 0 (fun j => 2 * B ^ j) (fun w => quaternionExpJ (b * w.im)) := by
  have h1 := (expWeightedDerivBounds_cos_mul_im (S := S) b B hb).smul_const hS (1 : ℍ)
  have h2 := (expWeightedDerivBounds_sin_mul_im (S := S) b B hb).smul_const hS (quaternionMk 0 0 1 0)
  have n1 : ‖(1 : ℍ)‖ = 1 := by simp
  have n2 : ‖quaternionMk 0 0 1 0‖ = 1 := by
    have := norm_quaternionExpJ (Real.pi / 2)
    rwa [show quaternionExpJ (Real.pi / 2) = quaternionMk 0 0 1 0 by ext <;> simp [quaternionExpJ]] at this
  refine ((h1.add hS h2).of_eqOn hS (fun w _ => (quaternionExpJ_eq _).symm)).mono_bound fun j => ?_
  rw [n1, n2]; linarith

lemma iteratedFDerivNorm_clm_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (L : ℂ →L[ℝ] X) (j : ℕ) (w : ℂ) :
    iteratedFDerivNorm j (fun w => L w) w ≤ max ‖L w‖ ‖L‖ := by
  rcases j with _ | j
  · simp [iteratedFDerivNorm]
  · simp only [iteratedFDerivNorm]
    rw [← norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ (fun w => L w) = fun _ => L := by funext x; exact L.fderiv
    rw [hf]
    rcases j with _ | j
    · simp
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]; simp

lemma expWeightedDerivBounds_re (H : ℝ) (hH : 1 ≤ H) (hS : ∀ w ∈ S, |w.re| ≤ H) : ExpWeightedDerivBounds S 0 (fun _ => H) (fun w => w.re) := by
  refine ⟨Complex.reCLM.contDiff.contDiffOn, fun _ => by linarith, fun j w hw => ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  have := iteratedFDerivNorm_clm_le Complex.reCLM j w
  simp only [Complex.reCLM_apply, Complex.reCLM_norm] at this
  refine this.trans (max_le ?_ hH)
  rw [Real.norm_eq_abs]; exact hS w hw

end LogStripDerivativeBounds
end MonopoleEquations
