import MonopoleEquations.ExponentialDecay.NearOriginComponentBounds
open scoped ContDiff Topology Nat Quaternion
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def expPullbackConstant (s₁ : ℝ) (M : ℕ → ℝ) : ℕ → ℝ :=
  fun j => j ! * (∑ i ∈ Finset.range (j + 1), Real.exp (s₁ * i) * |M i|) * expIteratedFDerivBound j ^ j

lemma norm_exp_pow_le {R s₁ : ℝ} (hR : 0 < R) (hRs : R ≤ Real.exp s₁) {w : ℂ} (hw : w ∈ leftHalfPlane (Real.log R)) (i : ℕ) :
    ‖Complex.exp w‖ ^ i ≤ Real.exp (s₁ * i) := by
  have h1 : ‖Complex.exp w‖ ≤ Real.exp s₁ := by
    have := exp_mem_puncturedPlane_inter_ball hR hw
    exact (le_of_lt (mem_ball_zero_iff.1 this.2)).trans hRs
  calc ‖Complex.exp w‖ ^ i ≤ Real.exp s₁ ^ i := pow_le_pow_left₀ (norm_nonneg _) h1 i
    _ = Real.exp (s₁ * i) := by rw [← Real.exp_nat_mul]; ring_nf

lemma comp_exp_of_iteratedFDerivNorm_le (f : ℂ → A) (U : Set ℂ) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (s₁ R : ℝ) (hR : 0 < R)
    (hRs : R ≤ Real.exp s₁) (hUR : puncturedPlane ∩ ball 0 R ⊆ U) (M : ℕ → ℝ)
    (hM : ∀ j, ∀ z ∈ puncturedPlane ∩ ball (0 : ℂ) R, iteratedFDerivNorm j f z ≤ M j) :
    ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) 0 (expPullbackConstant s₁ M) (fun w => f (Complex.exp w)) := by
  have := expWeightedDerivBounds_comp_exp f U hU hf (leftHalfPlane (Real.log R)) (fun w hw => hUR (exp_mem_puncturedPlane_inter_ball hR hw))
    (fun j => Real.exp (s₁ * j) * |M j|) (fun j => by positivity) (fun j w hw => ?_)
  · exact this
  · refine mul_le_mul (norm_exp_pow_le hR hRs hw j) ((hM j _ (exp_mem_puncturedPlane_inter_ball hR hw)).trans (le_abs_self _))
      (norm_nonneg _) (Real.exp_pos _).le

lemma contDiffOn_derivAlong_iteratedFDerivNorm_le (k : ℂ → A) (U : Set ℂ) (hU : IsOpen U) (hk : ContDiffOn ℝ ∞ k U) :
    ContDiffOn ℝ ∞ (derivAlongReal k) U ∧ ContDiffOn ℝ ∞ (derivAlongImag k) U ∧
    ∀ z ∈ U, ∀ j, iteratedFDerivNorm j (derivAlongReal k) z ≤ iteratedFDerivNorm (j + 1) k z ∧ iteratedFDerivNorm j (derivAlongImag k) z ≤ iteratedFDerivNorm (j + 1) k z := by
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ k) U := hk.fderiv_of_isOpen hU (by simp)
  have e1 : derivAlongReal k = fun z => (ContinuousLinearMap.apply ℝ A (1 : ℂ)) (fderiv ℝ k z) := rfl
  have e2 : derivAlongImag k = fun z => (ContinuousLinearMap.apply ℝ A Complex.I) (fderiv ℝ k z) := rfl
  refine ⟨e1 ▸ (ContinuousLinearMap.apply ℝ A (1 : ℂ)).contDiff.comp_contDiffOn hf,
    e2 ▸ (ContinuousLinearMap.apply ℝ A Complex.I).contDiff.comp_contDiffOn hf, fun z hz j => ?_⟩
  have hfa : ContDiffAt ℝ ∞ (fderiv ℝ k) z := hf.contDiffAt (hU.mem_nhds hz)
  have n1 : ‖ContinuousLinearMap.apply ℝ A (1 : ℂ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    simpa using T.le_opNorm 1
  have n2 : ‖ContinuousLinearMap.apply ℝ A Complex.I‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    simpa using T.le_opNorm Complex.I
  have k1 := (ContinuousLinearMap.apply ℝ A (1 : ℂ)).norm_iteratedFDeriv_comp_left hfa (n := j) (natCast_le_top j)
  have k2 := (ContinuousLinearMap.apply ℝ A Complex.I).norm_iteratedFDeriv_comp_left hfa (n := j) (natCast_le_top j)
  have hn := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := k) (n := j) (x := z)
  simp only [iteratedFDerivNorm]
  rw [e1, e2]
  constructor
  · refine k1.trans ?_
    rw [hn]
    exact (mul_le_of_le_one_left (norm_nonneg _) n1)
  · refine k2.trans ?_
    rw [hn]
    exact (mul_le_of_le_one_left (norm_nonneg _) n2)

lemma expWeightedDerivBounds_gauge_comp_exp (s₁ : ℝ) (C' : ℕ → ℝ) (k : ℂ → GaugeAmbientAlgebra 2 2) (R : ℝ) (hR : 0 < R) (hRs : R ≤ Real.exp s₁)
    (hk : IsSmoothUnitaryGauge (ball 0 R) k) (hkC : ∀ j, IteratedFDerivBoundedOn j (C' j) k (ball 0 R)) :
    ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) 0 (expPullbackConstant s₁ C') (fun w => k (Complex.exp w)) ∧
    ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) 0 (expPullbackConstant s₁ fun j => C' (j + 1)) (fun w => derivAlongReal k (Complex.exp w)) ∧
    ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) 0 (expPullbackConstant s₁ fun j => C' (j + 1)) (fun w => derivAlongImag k (Complex.exp w)) := by
  obtain ⟨s1, s2, hd⟩ := contDiffOn_derivAlong_iteratedFDerivNorm_le k (ball 0 R) isOpen_ball hk.contDiffOn
  refine ⟨comp_exp_of_iteratedFDerivNorm_le k _ isOpen_ball hk.contDiffOn s₁ R hR hRs inter_subset_right C' fun j z hz => hkC j j le_rfl z hz.2,
    comp_exp_of_iteratedFDerivNorm_le _ _ isOpen_ball s1 s₁ R hR hRs inter_subset_right _ fun j z hz => ?_,
    comp_exp_of_iteratedFDerivNorm_le _ _ isOpen_ball s2 s₁ R hR hRs inter_subset_right _ fun j z hz => ?_⟩
  · exact ((hd z hz.2 j).1).trans (hkC (j + 1) (j + 1) le_rfl z hz.2)
  · exact ((hd z hz.2 j).2).trans (hkC (j + 1) (j + 1) le_rfl z hz.2)

end LogStripDerivativeBounds
end MonopoleEquations
