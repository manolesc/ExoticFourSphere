import MonopoleEquations.NeckMetricEstimates.UniformDerivBoundsComplexExp
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace UniformDerivBoundsCalculus

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_one_add_pow_mul_exp_le (n : ℕ) (c : ℝ) (hc : 0 < c) : ∃ C, 0 ≤ C ∧ ∀ a : ℝ, 0 ≤ a →
    (1 + a) ^ n * Real.exp (-(c * a)) ≤ C * Real.exp (-(c * a / 2)) := by
  set t : ℝ := c / (2 * (n + 1)) with ht
  have tpos : 0 < t := by positivity
  set M : ℝ := max 1 (1 / t)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMt : 1 ≤ M * t := by
    have : 1 / t ≤ M := le_max_right _ _
    rw [div_le_iff₀ tpos] at this; linarith
  refine ⟨M ^ n, by positivity, fun a ha => ?_⟩
  have h1 : 1 + a ≤ M * Real.exp (t * a) := by
    have := Real.add_one_le_exp (t * a)
    have hta : 0 ≤ t * a := by positivity
    calc 1 + a ≤ M * (1 + t * a) := by nlinarith
      _ ≤ M * Real.exp (t * a) := by gcongr; linarith
  have h2 : (1 + a) ^ n ≤ M ^ n * Real.exp (n * (t * a)) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) h1 n
  have h3 : (n : ℝ) * (t * a) ≤ c * a / 2 := by
    have : (n : ℝ) * t ≤ c / 2 := by
      rw [ht, mul_div_assoc']
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith
  calc (1 + a) ^ n * Real.exp (-(c * a)) ≤ M ^ n * Real.exp (n * (t * a)) * Real.exp (-(c * a)) := by
        gcongr
    _ = M ^ n * Real.exp (n * (t * a) + -(c * a)) := by rw [Real.exp_add]; ring
    _ ≤ M ^ n * Real.exp (-(c * a / 2)) := by gcongr; linarith

theorem hasUniformDerivBounds_cexp_mul [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (c : ℝ) (hc : 0 < c) (a : ι → ℝ) (h : ι → E → ℂ)
    (ha0 : ∀ i, 0 ≤ a i) (hh : HasUniformDerivBounds k S 1 h) (hre : ∀ i, ∀ x ∈ S i, (h i x).re ≤ -c) :
    HasUniformDerivBounds k S (fun i => Real.exp (-(c * a i / 2))) fun i x => Complex.exp (a i * h i x) := by
  set h' : ι → E → ℂ := fun i x => (a i : ℂ) * h i x with hh'
  have hsm : ∀ i, ∀ x ∈ S i, IsSmoothNear (h' i) x := fun i x hx =>
    (hh.1 i x hx).mono fun y hy => contDiffAt_const.mul hy
  have hre' : ∀ i, ∀ x ∈ S i, (h' i x).re ≤ -(c * a i) := by
    intro i x hx
    simp only [hh', Complex.re_ofReal_mul]
    nlinarith [ha0 i, hre i x hx]
  cases k with
  | zero =>
    refine hasUniformDerivBounds_mono_weight (hasUniformDerivBounds_zero_cexp (fun i => -(c * a i)) h' hsm hre') 1 zero_le_one fun i => ?_
    rw [one_mul]; apply Real.exp_le_exp.mpr; nlinarith [ha0 i]
  | succ m =>
    have hd : HasUniformDerivBounds m S 1 fun i => fderiv ℝ (h i) := (hasUniformDerivBounds_succ_iff.1 hh).2
    have hd' : HasUniformDerivBounds m S (fun i => 1 + a i) fun i => fderiv ℝ (h' i) := by
      refine hasUniformDerivBounds_mono_weight (hasUniformDerivBounds_congr_eventuallyEq (hasUniformDerivBounds_smul a hd) fun i x hx => ?_) 1 zero_le_one fun i => ?_
      · refine (hh.1 i x hx).mono fun y hy => ?_
        have hdf : DifferentiableAt ℝ (h i) y := hy.differentiableAt (by simp)
        show fderiv ℝ (fun x => (a i : ℂ) * h i x) y = _
        rw [(hdf.hasFDerivAt.const_mul (a i : ℂ)).fderiv]
        ext v
        simp
      · simp [abs_of_nonneg (ha0 i)]
    have hQ := hasUniformDerivBounds_succ_cexp a (fun i => -(c * a i)) ha0 h' hsm hre' m hd'
    obtain ⟨C, hC, hb⟩ := exists_one_add_pow_mul_exp_le (m + 1) c hc
    exact hasUniformDerivBounds_mono_weight hQ C hC fun i => hb (a i) (ha0 i)

end UniformDerivBoundsCalculus
end MonopoleEquations
