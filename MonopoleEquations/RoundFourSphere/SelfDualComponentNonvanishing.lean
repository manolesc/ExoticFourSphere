import MonopoleEquations.RoundFourSphere.QuaternionPolarRotation
open scoped ContDiff Topology Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.QuaternionPolarRotation
open MonopoleEquations

theorem exists_rat_value_deriv_ne_zero (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (h0 : deriv φ 0 ≠ 0) :
    ∃ (σ₀ : ℝ) (q : ℚ), φ σ₀ = q ∧ deriv φ σ₀ ≠ 0 := by
  have hc : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hU : IsOpen {σ | deriv φ σ ≠ 0} := isOpen_ne_fun hc continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  have ht : (0 : ℝ) < ε / 2 := by linarith
  have hdiff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  obtain ⟨c, hc1, hc2⟩ := exists_deriv_eq_slope φ ht hdiff.continuous.continuousOn
    (hdiff.differentiableOn)
  have hcb : c ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hc1.1, hc1.2]
  have hne : φ (ε / 2) ≠ φ 0 := by
    intro he
    have := hball hcb
    simp only [mem_ofPred_eq] at this
    rw [hc2, he, sub_self, zero_div] at this
    exact this rfl
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (min_lt_max.2 hne.symm)
  have hq : (q : ℝ) ∈ uIcc (φ 0) (φ (ε / 2)) := ⟨hq1.le, hq2.le⟩
  obtain ⟨σ₀, hσ₀, hφσ⟩ := intermediate_value_uIcc hdiff.continuous.continuousOn hq
  refine ⟨σ₀, q, hφσ, hball ?_⟩
  rw [uIcc_of_le ht.le] at hσ₀
  rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hσ₀.1, hσ₀.2]

theorem exists_rat_radius_apply_ne_zero {W : Type} [NormedAddCommGroup W] (P : RealFourSpace → W) (y : RealFourSpace) (hy : y ≠ 0)
    (hP : ContinuousAt P y) (hPy : P y ≠ 0) :
    ∃ (h : ℍ) (ρ : ℚ), ‖h‖ = 1 ∧ 0 < ρ ∧ P (leftRightMulCLM h 1 (EuclideanSpace.single 0 (ρ : ℝ))) ≠ 0 := by
  obtain ⟨hh, hy'⟩ := norm_normalize_eq_one_and_leftRightMulCLM_single_norm hy
  set h := ‖y‖⁻¹ • toQuaternion y
  set c : ℝ → RealFourSpace := fun t => leftRightMulCLM h 1 (EuclideanSpace.single 0 t)
  have hcc : Continuous c := by
    have : c = fun t => t • leftRightMulCLM h 1 (EuclideanSpace.single 0 1) := funext (leftRightMulCLM_single_zero_eq_smul h)
    rw [this]; fun_prop
  have hcy : c ‖y‖ = y := hy'
  have hcont : ContinuousAt (P ∘ c) ‖y‖ := by
    apply ContinuousAt.comp (by rw [hcy]; exact hP) hcc.continuousAt
  have hU : {t | P (c t) ≠ 0} ∈ 𝓝 ‖y‖ :=
    hcont.preimage_mem_nhds (isOpen_ne.mem_nhds (by simpa [hcy] using hPy))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show ‖y‖ < ‖y‖ + ε by linarith)
  refine ⟨h, ρ, hh, ?_, hball ?_⟩
  · exact_mod_cast (norm_pos_iff.2 hy).trans hρ1
  · rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

theorem exists_imaginaryUnits_apply_ne_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (h : ℍ) (hh : ‖h‖ = 1)
    (L : RealFourSpace →L[ℝ] W) (z : RealFourSpace) (hL : L (leftRightMulCLM (imaginaryUnits 0) 1 (leftRightMulCLM h 1 z)) ≠ 0) :
    ∃ b : Fin 3, L (leftRightMulCLM (h * imaginaryUnits b) 1 z) ≠ 0 := by
  set c := star h * imaginaryUnits 0 * h with hcdef
  have hre : c.re = 0 := by
    simp [hcdef, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    ring
  have hc : c = c.imI • imaginaryUnits 0 + c.imJ • imaginaryUnits 1 + c.imK • imaginaryUnits 2 := by
    ext <;> simp [imaginaryUnits, hre]
  have hq : imaginaryUnits 0 * h = h * c := by
    rw [hcdef, ← mul_assoc, ← mul_assoc, mul_star_eq_one_of_norm_eq_one hh, one_mul]
  have heq : leftRightMulCLM (imaginaryUnits 0) 1 (leftRightMulCLM h 1 z) = c.imI • leftRightMulCLM (h * imaginaryUnits 0) 1 z + c.imJ • leftRightMulCLM (h * imaginaryUnits 1) 1 z +
      c.imK • leftRightMulCLM (h * imaginaryUnits 2) 1 z := by
    apply eq_of_toQuaternion_eq
    rw [toQuaternion_add, toQuaternion_add, toQuaternion_smul, toQuaternion_smul, toQuaternion_smul, toQuaternion_leftRightMulCLM_one_eq_mul, toQuaternion_leftRightMulCLM_one_eq_mul, toQuaternion_leftRightMulCLM_one_eq_mul, toQuaternion_leftRightMulCLM_one_eq_mul,
      toQuaternion_leftRightMulCLM_one_eq_mul, ← mul_assoc, hq]
    conv_lhs => rw [hc]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [heq] at hL
  simp only [map_add, map_smul] at hL
  by_contra H
  push Not at H
  simp [H] at hL

theorem exists_component_ne_zero {r s : ℕ} {x : SelfDualTensor (InfinitesimalGaugeAlgebra r s)} (hx : x ≠ 0) : ∃ (a : Fin 3) (α : GaugeAlgebraBasisIndex r s), x a α ≠ 0 := by
  by_contra H
  push Not at H
  exact hx (by ext a α; simp [H])

def selfDualComponent {r s : ℕ} (a : Fin 3) (α : GaugeAlgebraBasisIndex r s) : SelfDualTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] ℝ :=
  (EuclideanSpace.proj α).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => InfinitesimalGaugeAlgebra r s) a)

theorem selfDualComponent_apply {r s : ℕ} (a : Fin 3) (α : GaugeAlgebraBasisIndex r s) (x : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : selfDualComponent a α x = x a α := rfl

end MonopoleEquations.QuaternionPolarRotation
