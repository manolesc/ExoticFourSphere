import MonopoleEquations.WeightedAnalysis.GaugeGroupFunctionNormBounds
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations.GaugeGroupL2Bounds
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem coshWeight_le_cosh_mul_cosh_of_norm_le (z : ℂ) (R : ℝ) (hz : ‖z‖ ≤ R) : coshWeight z ≤ Real.cosh R * Real.cosh R := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have h1 : Real.cosh z.re ≤ Real.cosh R :=
    Real.cosh_le_cosh.2 (by rw [abs_of_nonneg hR]; exact (Complex.abs_re_le_norm z).trans hz)
  have h2 : Real.cosh z.im ≤ Real.cosh R :=
    Real.cosh_le_cosh.2 (by rw [abs_of_nonneg hR]; exact (Complex.abs_im_le_norm z).trans hz)
  exact mul_le_mul h1 h2 (Real.cosh_pos _).le (Real.cosh_pos _).le

theorem exists_norm_le_connectionWeight_smul_on_annulus [Fact ScaleFunctionsProperties] [Fact WeightProperties] : ∃ K, 0 ≤ K ∧ ∀ z : ℂ, 1 / 8 ≤ ‖z‖ → ‖z‖ ≤ 2 → ∀ v : ModelFibreAlgebra,
    ‖v‖ ≤ K * ‖connectionWeight z • v‖ := by
  set c : ℝ := (1 / 4 : ℝ) ^ (1 / 10 : ℝ) / Real.cosh 2
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.cosh_pos _)
  refine ⟨c⁻¹, (inv_pos.2 hc).le, fun z h1 h2 v => ?_⟩
  have hz2 : (2 : ℂ) * z ∈ originComplement := by
    show (2 : ℂ) * z ≠ 0
    refine mul_ne_zero two_ne_zero ?_
    intro h; rw [h, norm_zero] at h1; linarith
  have hl : 1 / 4 ≤ doubledLengthScale z := by
    have := ((Fact.out : ScaleFunctionsProperties).2.2.2.1 _ hz2).2.1
    simp only [doubledLengthScale]
    refine le_trans ?_ this
    rw [norm_mul, Complex.norm_two]
    exact le_min (by linarith) (by norm_num)
  have hA : (1 / 4 : ℝ) ^ (1 / 10 : ℝ) ≤ doubledLengthScale z ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by norm_num) hl (by norm_num)
  have hW : √(coshWeight z) ≤ Real.cosh 2 := by
    rw [Real.sqrt_le_left (Real.cosh_pos _).le]
    have := coshWeight_le_cosh_mul_cosh_of_norm_le z 2 h2; nlinarith
  have hWp : 0 < √(coshWeight z) := Real.sqrt_pos.2 (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
  have hω : c ≤ connectionWeight z := by
    simp only [connectionWeight, c]
    rw [div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hWp hW) hA (Real.rpow_pos_of_pos (by norm_num) _).le (inv_pos.2 hWp).le
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc.trans_le hω), ← mul_assoc]
  have : 1 ≤ c⁻¹ * connectionWeight z := by rw [← div_eq_inv_mul, le_div_iff₀ hc]; linarith
  nlinarith [norm_nonneg v]

theorem exists_sq_norm_le_connectionWeight_smul_on_innerDisk [Fact ScaleFunctionsProperties] [Fact WeightProperties] : ∃ Cw, 0 ≤ Cw ∧ ∀ z ∈ originComplement, z ∈ innerDisk → ∀ v : ModelFibreAlgebra,
    ‖v‖ ^ 2 ≤ Cw * ‖connectionWeight z • v‖ ^ 2 * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) := by
  obtain ⟨C, hC⟩ := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.2.2.2.1 (9 / 10) (by norm_num) (-2)
  set M : ℝ := Real.cosh 1 * Real.cosh 1
  have hM : 0 < M := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  refine ⟨C ^ 2 * M, by positivity, fun z hz hT v => ?_⟩
  have hT' : ‖z‖ < 1 / 4 := hT
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hell : lengthScale z = ‖z‖ := (((Fact.out : ScaleFunctionsProperties).2.2.2.1 z hz).2.2 (by linarith)).1
  have hρ : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
  have hρp : 0 < slowWeight z := by linarith
  have hb := hC z hz (by linarith)
  have hM1 := (Fact.out : WeightProperties).2.2.2.2.2.1 z
  have hl : doubledLengthScale z = 2 * ‖z‖ := hM1.2.2.2.2.2.2.1 hz hT'.le
  set a := ‖z‖ ^ (1 / 10 : ℝ)
  set b := ‖z‖ ^ (9 / 10 : ℝ)
  set q := slowWeight z ^ (-2 : ℝ)
  have hab : a * b = ‖z‖ := by
    simp only [a, b]; rw [← Real.rpow_add hr]; norm_num
  have hq : q * q = slowWeight z ^ (-4 : ℝ) := by
    simp only [q]; rw [← Real.rpow_add hρp]; norm_num
  have ha0 : 0 ≤ a := Real.rpow_nonneg hr.le _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hr.le _
  set A := doubledLengthScale z ^ (1 / 10 : ℝ)
  have hA : a ≤ A := by
    simp only [a, A, hl]; exact Real.rpow_le_rpow hr.le (by linarith) (by norm_num)
  have hW : coshWeight z ≤ M := coshWeight_le_cosh_mul_cosh_of_norm_le z 1 (by linarith)
  have hWp : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hs2 : √(coshWeight z) ^ 2 = coshWeight z := Real.sq_sqrt hWp.le
  have hsp : 0 < √(coshWeight z) := Real.sqrt_pos.2 hWp
  have hωA : connectionWeight z = (√(coshWeight z))⁻¹ * A := rfl
  have hA2 : A ^ 2 = connectionWeight z ^ 2 * coshWeight z := by
    rw [hωA, mul_pow, inv_pow, hs2]; field_simp
  have hωp : 0 ≤ connectionWeight z := by rw [hωA]; exact mul_nonneg (inv_pos.2 hsp).le (Real.rpow_nonneg (by linarith [hM1.2.2.2.1]) _)
  have key : ‖z‖ ^ 2 ≤ C ^ 2 * M * connectionWeight z ^ 2 * slowWeight z ^ (-4 : ℝ) := by
    have e1 : ‖z‖ ^ 2 = a ^ 2 * b ^ 2 := by rw [← hab]; ring
    have e2 : b ^ 2 ≤ C ^ 2 * slowWeight z ^ (-4 : ℝ) := by
      rw [← hq]; have := pow_le_pow_left₀ hb0 hb 2; nlinarith
    have e3 : a ^ 2 ≤ connectionWeight z ^ 2 * M := by
      have := pow_le_pow_left₀ ha0 hA 2
      rw [hA2] at this
      exact this.trans (mul_le_mul_of_nonneg_left hW (sq_nonneg _))
    rw [e1]
    have h4 : 0 ≤ slowWeight z ^ (-4 : ℝ) := Real.rpow_nonneg hρp.le _
    calc a ^ 2 * b ^ 2 ≤ (connectionWeight z ^ 2 * M) * (C ^ 2 * slowWeight z ^ (-4 : ℝ)) :=
          mul_le_mul e3 e2 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hωp, hell]
  have h5 : 1 ≤ C ^ 2 * M * connectionWeight z ^ 2 * slowWeight z ^ (-4 : ℝ) / ‖z‖ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  calc ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 * (C ^ 2 * M * connectionWeight z ^ 2 * slowWeight z ^ (-4 : ℝ) / ‖z‖ ^ 2) :=
        le_mul_of_one_le_right (sq_nonneg _) h5
    _ = _ := by ring

end MonopoleEquations.GaugeGroupL2Bounds
