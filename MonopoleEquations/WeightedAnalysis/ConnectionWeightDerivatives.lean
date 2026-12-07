import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations.GaugeGroupL2Bounds
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem hasDerivAt_inv_sqrt_cosh_mul_cosh (x y a b : ℝ) : HasDerivAt (fun t : ℝ => (√(Real.cosh (x + t * a) * Real.cosh (y + t * b)))⁻¹)
    (-(1 / 2) * (a * Real.tanh x + b * Real.tanh y) * (√(Real.cosh x * Real.cosh y))⁻¹) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add x
  have h2 : HasDerivAt (fun t : ℝ => y + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add y
  have hF := h1.cosh.mul h2.cosh
  have hpos : 0 < Real.cosh (x + 0 * a) * Real.cosh (y + 0 * b) := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hS := hF.sqrt hpos.ne'
  have hS0 : √(Real.cosh (x + 0 * a) * Real.cosh (y + 0 * b)) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hI := hS.inv hS0
  refine HasDerivAt.congr_deriv hI ?_
  simp only [Pi.mul_apply]
  try simp only [zero_mul, add_zero]
  have cx := Real.cosh_pos x
  have cy := Real.cosh_pos y
  have hp : 0 < Real.cosh x * Real.cosh y := mul_pos cx cy
  have hs := Real.sqrt_pos.2 hp
  have hsq := Real.sq_sqrt hp.le
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp
  rw [mul_comm (Real.cosh y) (Real.cosh x), hsq]
  ring

theorem hasDerivAt_comp_add_smul {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 := by
  have h : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h (by simp)
  exact this

theorem differentiableAt_connectionWeight [Fact WeightProperties] {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ connectionWeight z :=
  (((Fact.out : WeightProperties).2.2.1.contDiffOn).contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)

theorem coshWeight_add_smul (z v : ℂ) (t : ℝ) : coshWeight (z + t • v) = Real.cosh (z.re + t * v.re) * Real.cosh (z.im + t * v.im) := by
  simp [coshWeight]

theorem partialLogDeriv_connectionWeight_of_mem_outsideUnitDisk [Fact WeightProperties] : ∀ z ∈ outsideUnitDisk, partialLogDeriv connectionWeight z 0 = -(Real.tanh z.re / 2) ∧ partialLogDeriv connectionWeight z 1 = -(Real.tanh z.im / 2) := by
  intro z hz
  have hz' : 1 < ‖z‖ := hz
  have hOm : z ∈ originComplement := by
    show z ≠ 0; intro h; rw [h, norm_zero] at hz'; linarith
  have hM := (Fact.out : WeightProperties).2.2.2.2.2.1
  have hω : ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → connectionWeight w = (√(coshWeight w))⁻¹ := by
    intro w hw
    simp only [connectionWeight, (hM w).2.2.2.2.2.1 hw, Real.one_rpow, mul_one]
  have key : ∀ v : ℂ, ‖v‖ = 1 → fderiv ℝ connectionWeight z v =
      -(1 / 2) * (v.re * Real.tanh z.re + v.im * Real.tanh z.im) * (√(Real.cosh z.re * Real.cosh z.im))⁻¹ := by
    intro v hv
    have h1 := hasDerivAt_comp_add_smul (differentiableAt_connectionWeight hOm) v
    have h2 := hasDerivAt_inv_sqrt_cosh_mul_cosh z.re z.im v.re v.im
    have hev : (fun t : ℝ => connectionWeight (z + t • v)) =ᶠ[𝓝 0]
        (fun t : ℝ => (√(Real.cosh (z.re + t * v.re) * Real.cosh (z.im + t * v.im)))⁻¹) := by
      have : Set.Ioo (-(1 / 2) : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [this] with t ht
      rw [hω, coshWeight_add_smul]
      have e1 : ‖t • v‖ ≤ 1 / 2 := by
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
      have e2 := norm_sub_norm_le z (-(t • v))
      rw [sub_neg_eq_add, norm_neg] at e2
      linarith
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  have hW : connectionWeight z = (√(Real.cosh z.re * Real.cosh z.im))⁻¹ := by rw [hω z (by linarith)]; simp [coshWeight]
  have hs : 0 < √(Real.cosh z.re * Real.cosh z.im) := Real.sqrt_pos.2 (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
  constructor
  · simp only [partialLogDeriv, coordDirection, Matrix.cons_val_zero]
    rw [key 1 (by simp), hW]
    field_simp
    simp
  · simp only [partialLogDeriv, coordDirection, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [key Complex.I (by simp), hW]
    field_simp
    simp

theorem fderiv_apply_self_eq_re_mul_add_im_mul {f : ℂ → ℝ} (z : ℂ) : fderiv ℝ f z z = z.re * fderiv ℝ f z 1 + z.im * fderiv ℝ f z Complex.I := by
  have : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  have h := (fderiv ℝ f z).map_add (z.re • (1 : ℂ)) (z.im • Complex.I)
  rw [← this] at h
  rw [h, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem connectionWeight_eq_of_mem_innerDisk [Fact WeightProperties] [Fact ScaleFunctionsProperties] : ∀ z ∈ originComplement, z ∈ innerDisk →
    |lengthScale z * (z.re / ‖z‖ * partialLogDeriv connectionWeight z 0 + z.im / ‖z‖ * partialLogDeriv connectionWeight z 1) - 1 / 10| ≤ ‖z‖ := by
  intro z hz hT
  have hT' : ‖z‖ < 1 / 4 := hT
  have hz0 : z ≠ 0 := hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set r := ‖z‖ with hrdef
  have hell : lengthScale z = r := (((Fact.out : ScaleFunctionsProperties).2.2.2.1 z hz).2.2 (by linarith)).1
  have hM := (Fact.out : WeightProperties).2.2.2.2.2.1
  have hl1 : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 / 4 → connectionWeight w = (√(coshWeight w))⁻¹ * (2 * ‖w‖) ^ (1 / 10 : ℝ) := by
    intro w hw hw'
    simp only [connectionWeight, (hM w).2.2.2.2.2.2.1 hw hw']
  set x := z.re
  set y := z.im
  have hB : HasDerivAt (fun t : ℝ => (2 * r + t * (2 * r)) ^ (1 / 10 : ℝ))
      (2 * r * (1 / 10) * (2 * r + 0 * (2 * r)) ^ (1 / 10 - 1 : ℝ)) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => 2 * r + t * (2 * r)) (2 * r) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * r)).const_add (2 * r)
    exact h0.rpow_const (Or.inl (by simp; positivity))
  have hG := (hasDerivAt_inv_sqrt_cosh_mul_cosh x y x y).mul hB
  have hev : (fun t : ℝ => connectionWeight (z + t • z)) =ᶠ[𝓝 0]
      (fun t : ℝ => (√(Real.cosh (x + t * x) * Real.cosh (y + t * y)))⁻¹ * (2 * r + t * (2 * r)) ^ (1 / 10 : ℝ)) := by
    have hε : (0 : ℝ) < 1 / (4 * r) - 1 := by
      rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
    have : Set.Ioo (-(1 / 2) : ℝ) (1 / (4 * r) - 1) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) hε
    filter_upwards [this] with t ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hn : ‖z + t • z‖ = (1 + t) * r := by
      have : z + t • z = (1 + t) • z := by rw [add_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos h1t]
    have hle : (1 + t) * r ≤ 1 / 4 := by
      have := ht.2
      have h4 : (1 + t) * (4 * r) ≤ 1 := by
        have : 1 + t < 1 / (4 * r) := by linarith
        rw [lt_div_iff₀ (by positivity)] at this; linarith
      linarith
    have hne : z + t • z ≠ 0 := by
      intro h; rw [h, norm_zero] at hn; nlinarith
    rw [hl1 _ hne (by rw [hn]; exact hle), coshWeight_add_smul, hn]
    congr 2
    ring
  have hfd : fderiv ℝ connectionWeight z z = -(1 / 2) * (x * Real.tanh x + y * Real.tanh y) * (√(Real.cosh x * Real.cosh y))⁻¹ *
      (2 * r + 0 * (2 * r)) ^ (1 / 10 : ℝ) +
      (√(Real.cosh (x + 0 * x) * Real.cosh (y + 0 * y)))⁻¹ * (2 * r * (1 / 10) * (2 * r + 0 * (2 * r)) ^ (1 / 10 - 1 : ℝ)) :=
    (hasDerivAt_comp_add_smul (differentiableAt_connectionWeight hz) z).unique (hG.congr_of_eventuallyEq hev)
  simp only [zero_mul, add_zero] at hfd
  have hω : connectionWeight z = (√(Real.cosh x * Real.cosh y))⁻¹ * (2 * r) ^ (1 / 10 : ℝ) := by
    rw [hl1 z hz0 hT'.le]; simp [coshWeight, x, y, r]
  have hP : (2 * r) ^ (1 / 10 : ℝ) = (2 * r) ^ (1 / 10 - 1 : ℝ) * (2 * r) := by
    rw [← Real.rpow_add_one (by positivity)]; norm_num
  have hPpos : 0 < (2 * r) ^ (1 / 10 - 1 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hA : 0 < √(Real.cosh x * Real.cosh y) := Real.sqrt_pos.2 (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
  have he : lengthScale z * (x / r * partialLogDeriv connectionWeight z 0 + y / r * partialLogDeriv connectionWeight z 1) - 1 / 10 =
      -(1 / 2) * (x * Real.tanh x + y * Real.tanh y) := by
    have hfd2 := fderiv_apply_self_eq_re_mul_add_im_mul (f := connectionWeight) z
    simp only [partialLogDeriv, coordDirection, Matrix.cons_val_zero, Matrix.cons_val_one, hell]
    have e1 : r * (x / r * (fderiv ℝ connectionWeight z 1 / connectionWeight z) + y / r * (fderiv ℝ connectionWeight z Complex.I / connectionWeight z)) =
        fderiv ℝ connectionWeight z z / connectionWeight z := by
      rw [hfd2]; field_simp; ring
    rw [e1, hfd, hω, hP]
    field_simp
    ring
  rw [he, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have t1 : |x * Real.tanh x| ≤ |x| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one x).le
  have t2 : |y * Real.tanh y| ≤ |y| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one y).le
  have t3 := abs_add_le (x * Real.tanh x) (y * Real.tanh y)
  have hre_le : |x| ≤ r := Complex.abs_re_le_norm z
  have t5 : |y| ≤ r := Complex.abs_im_le_norm z
  linarith

end MonopoleEquations.GaugeGroupL2Bounds
