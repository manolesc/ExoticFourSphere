import MonopoleEquations.CuspNeckDensities.ThickRegionLogRatioChart
import MonopoleEquations.CuspNeckDensities.ExpDecayReciprocal
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ThickCothRegionCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

theorem hasFDerivAt_add_ofReal_mul (x₀ : ℂ) (r : ℝ) (y : ℂ) :
    HasFDerivAt (fun y : ℂ => x₀ + r * y) (r • ContinuousLinearMap.id ℝ ℂ) y := by
  have h : HasFDerivAt (fun y : ℂ => x₀ + r • y) (r • ContinuousLinearMap.id ℝ ℂ) y :=
    ((hasFDerivAt_id y).const_smul r).const_add x₀
  simpa [Complex.real_smul] using h

theorem fderiv_log_ratio_eq_logDerivative_comp {Ef : ℂ → ℂ} {x₀ : ℂ} {r : ℝ} {y : ℂ} (hsm : IsSmoothNear Ef (x₀ + r * y)) (h0 : Ef x₀ ≠ 0)
    (hy : Ef (x₀ + r * y) ≠ 0) (hs : Ef (x₀ + r * y) / Ef x₀ ∈ slitPlane) :
    fderiv ℝ (fun y : ℂ => Complex.log (Ef (x₀ + r * y) / Ef x₀)) y =
      (LengthIndependentData.logDerivative Ef (x₀ + r * y)).comp (fderiv ℝ (fun y : ℂ => x₀ + r * y) y) := by
  have h1 : HasFDerivAt Ef (fderiv ℝ Ef (x₀ + r * y)) (x₀ + r * y) :=
    ((contDiffAt_of_isSmoothNear hsm).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.comp y (hasFDerivAt_add_ofReal_mul x₀ r y)
  have h3 : HasFDerivAt (fun y : ℂ => Ef (x₀ + r * y) / Ef x₀)
      ((Ef x₀)⁻¹ • (fderiv ℝ Ef (x₀ + r * y)).comp (r • ContinuousLinearMap.id ℝ ℂ)) y := by
    have := h2.const_smul (Ef x₀)⁻¹
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [div_eq_inv_mul]
  have h4 := (Complex.hasStrictDerivAt_log hs).hasDerivAt.comp_hasFDerivAt y h3
  rw [show (fun y : ℂ => Complex.log (Ef (x₀ + r * y) / Ef x₀)) =
    Complex.log ∘ fun y : ℂ => Ef (x₀ + r * y) / Ef x₀ from rfl, h4.fderiv, (hasFDerivAt_add_ofReal_mul x₀ r y).fderiv]
  ext v
  simp [LengthIndependentData.logDerivative]
  field_simp

theorem eq_zero_of_norm_lattice_lt_two {l : ℝ} (hl : 2 ≤ l) {j k : ℤ} (h : ‖((j : ℂ) * l + k * (2 * π * I))‖ < 2) : j = 0 ∧ k = 0 := by
  have h1 := Complex.abs_re_le_norm ((j : ℂ) * l + k * (2 * π * I))
  have h2 := Complex.abs_im_le_norm ((j : ℂ) * l + k * (2 * π * I))
  have e1 : ((j : ℂ) * l + k * (2 * π * I)).re = j * l := by simp
  have e2 : ((j : ℂ) * l + k * (2 * π * I)).im = k * (2 * π) := by simp
  rw [e1, abs_mul, abs_of_pos (by linarith : 0 < l)] at h1
  rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h2
  constructor
  · by_contra hj
    have : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    nlinarith
  · by_contra hk
    have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    nlinarith [Real.pi_gt_three]

theorem exists_finset_card_le_one_latticeTranslate {l r : ℝ} (hl : 2 ≤ l) (r0 : 0 < r) (r1 : r ≤ 1) (x₀ ξ : ℂ) : ∃ T : Finset ℂ, (T.card : ℝ) ≤ 1 ∧
    ∀ ξ' ∈ ball (0 : ℂ) 1, (∃ j k, x₀ + r * ξ' = ξ + rectangularLatticePoint l j k) → ξ' ∈ T := by
  by_cases h : ∃ ξ' ∈ ball (0 : ℂ) 1, ∃ j k, x₀ + r * ξ' = ξ + rectangularLatticePoint l j k
  · obtain ⟨ξ1, h1, j1, k1, e1⟩ := h
    refine ⟨{ξ1}, by simp, fun ξ2 h2 ⟨j2, k2, e2⟩ => ?_⟩
    rw [Finset.mem_singleton]
    have e : (r : ℂ) * (ξ2 - ξ1) = ((j2 - j1 : ℤ) : ℂ) * l + ((k2 - k1 : ℤ) : ℂ) * (2 * π * I) := by
      have : (r : ℂ) * (ξ2 - ξ1) = rectangularLatticePoint l j2 k2 - rectangularLatticePoint l j1 k1 := by linear_combination e2 - e1
      rw [this]; unfold rectangularLatticePoint; push_cast; ring
    have hn : ‖(r : ℂ) * (ξ2 - ξ1)‖ < 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le]
      have a1 := mem_ball_zero_iff.1 h1
      have a2 := mem_ball_zero_iff.1 h2
      have a3 := norm_sub_le ξ2 ξ1
      have a4 := norm_nonneg (ξ2 - ξ1)
      nlinarith
    rw [e] at hn
    obtain ⟨z1, z2⟩ := eq_zero_of_norm_lattice_lt_two hl hn
    rw [z1, z2] at e
    simp only [Int.cast_zero, zero_mul, add_zero, mul_eq_zero, Complex.ofReal_eq_zero] at e
    rcases e with e | e
    · exact absurd e r0.ne'
    · exact sub_eq_zero.1 e
  · exact ⟨∅, by simp, fun ξ' h1 h2 => absurd ⟨ξ', h1, h2⟩ h⟩

theorem expDecayReciprocal_eq_scaleOfModulus_rampedModulus (hS : P.StandardHypotheses) {τ : ℝ} (hτ : τ ≤ -2) : expDecayReciprocal P.baseModulus P.constants.lengthOffset τ = scaleOfModulus P.constants (P.rampedModulus τ) := by
  rw [(hS.coordinateFamilySpec.contDiff_rampedModulus.2 τ).2.2.1 hτ]
  unfold expDecayReciprocal scaleOfModulus
  rw [mul_assoc]

theorem expDecayReciprocal_mem_Icc (hS : P.StandardHypotheses) {τ : ℝ} (hτ : τ ≤ -2) : expDecayReciprocal P.baseModulus P.constants.lengthOffset τ ∈ Icc 0 (scaleOfModulus P.constants P.baseModulus) := by
  obtain ⟨-, n2, -, -, -, n6, n7, n8⟩ := constants_bounds_of_standardHypotheses hS
  have ha : 0 < P.baseModulus := by linarith
  have hA : 0 < P.constants.lengthOffset := by linarith
  refine ⟨(expDecayReciprocal_pos ha hA τ).le, ?_⟩
  have h := expDecayReciprocal_le_of_le ha hA (show τ ≤ -1 by linarith)
  have e : expDecayReciprocal P.baseModulus P.constants.lengthOffset (-1) = scaleOfModulus P.constants P.baseModulus := by
    unfold expDecayReciprocal scaleOfModulus; norm_num
  rwa [e] at h

end MonopoleEquations.ThickCothRegionCharts
