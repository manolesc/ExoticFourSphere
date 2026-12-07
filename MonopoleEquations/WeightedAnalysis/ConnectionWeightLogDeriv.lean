import MonopoleEquations.WeightedAnalysis.CovariantDerivWeight
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations.CovariantDerivCoefficient
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

def logConnectionWeight (x : ℂ) : ℝ := -(1 / 2) * Real.log (coshWeight x) + (1 / 10) * Real.log (doubledLengthScale x)

theorem connectionWeight_eq_exp_logConnectionWeight [Fact WeightProperties] : connectionWeight = fun x => Real.exp (logConnectionWeight x) := by
  funext x
  have hl := (doubledLengthScale_spec x).2.2.2.1
  have hW := coshWeight_pos x
  simp only [connectionWeight, logConnectionWeight, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hW, Real.rpow_def_of_pos hl, Real.exp_add,
    ← Real.exp_neg]
  ring_nf

def coshWeightDeriv (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (Real.sinh z.re * Real.cosh z.im) • Complex.reCLM + (Real.cosh z.re * Real.sinh z.im) • Complex.imCLM

theorem hasFDerivAt_coshWeight (z : ℂ) : HasFDerivAt coshWeight (coshWeightDeriv z) z := by
  have h1 : HasFDerivAt (fun x : ℂ => Real.cosh x.re) (Real.sinh z.re • Complex.reCLM) z :=
    (Real.hasDerivAt_cosh z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℂ => Real.cosh x.im) (Real.sinh z.im • Complex.imCLM) z :=
    (Real.hasDerivAt_cosh z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  have := h1.mul h2
  have e : coshWeightDeriv z = Real.cosh z.re • Real.sinh z.im • Complex.imCLM + Real.cosh z.im • Real.sinh z.re • Complex.reCLM := by
    ext1 v; simp [coshWeightDeriv]; ring
  rw [e]; exact this

theorem differentiableAt_doubledLengthScale [Fact WeightProperties] {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ doubledLengthScale z :=
  ((isWeight_doubledLengthScale.contDiffOn.differentiableOn (by simp)) z hz).differentiableAt (isOpen_puncturedPlane.mem_nhds hz)

theorem differentiableAt_connectionWeight [Fact WeightProperties] {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ connectionWeight z :=
  ((isWeight_connectionWeight.contDiffOn.differentiableOn (by simp)) z hz).differentiableAt (isOpen_puncturedPlane.mem_nhds hz)

theorem fderiv_connectionWeight_div_connectionWeight [Fact WeightProperties] {z : ℂ} (hz : z ∈ originComplement) (v : ℂ) : fderiv ℝ connectionWeight z v / connectionWeight z =
    -(1 / 2) * (coshWeightDeriv z v / coshWeight z) + (1 / 10) * (fderiv ℝ doubledLengthScale z v / doubledLengthScale z) := by
  have hl := (doubledLengthScale_spec z).2.2.2.1
  have hW := coshWeight_pos z
  have hE : HasFDerivAt logConnectionWeight (-(1 / 2 : ℝ) • ((coshWeight z)⁻¹ • coshWeightDeriv z) + (1 / 10 : ℝ) • ((doubledLengthScale z)⁻¹ • fderiv ℝ doubledLengthScale z)) z :=
    (((hasFDerivAt_coshWeight z).log hW.ne').const_mul _).add (((differentiableAt_doubledLengthScale hz).hasFDerivAt.log hl.ne').const_mul _)
  have hA := hE.exp
  rw [← connectionWeight_eq_exp_logConnectionWeight] at hA
  rw [hA.fderiv]
  have hp := connectionWeight_pos z
  have : Real.exp (logConnectionWeight z) = connectionWeight z := by rw [connectionWeight_eq_exp_logConnectionWeight]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, this]
  field_simp

theorem partialLogDeriv_connectionWeight_of_half_lt_norm [Fact WeightProperties] {z : ℂ} (hz : 1 / 2 < ‖z‖) :
    partialLogDeriv connectionWeight z 0 = -(Real.tanh z.re / 2) ∧ partialLogDeriv connectionWeight z 1 = -(Real.tanh z.im / 2) := by
  have hz0 : z ∈ originComplement := by
    intro h; simp only [Set.mem_singleton_iff] at h; subst h; norm_num at hz
  have hd : fderiv ℝ doubledLengthScale z = 0 := by
    have : doubledLengthScale =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with x hx
      exact (doubledLengthScale_spec x).2.2.2.2.2.1 (le_of_lt hx)
    rw [this.fderiv_eq]; simp
  have hch := Real.cosh_pos z.re
  have hch' := Real.cosh_pos z.im
  refine ⟨?_, ?_⟩
  · simp only [partialLogDeriv, coordDirection, Matrix.cons_val_zero]
    rw [fderiv_connectionWeight_div_connectionWeight hz0, hd]
    simp [coshWeightDeriv, coshWeight, Real.tanh_eq_sinh_div_cosh]
    field_simp
  · simp only [partialLogDeriv, coordDirection, Matrix.cons_val_one]
    rw [fderiv_connectionWeight_div_connectionWeight hz0, hd]
    simp [coshWeightDeriv, coshWeight, Real.tanh_eq_sinh_div_cosh]
    field_simp

theorem radial_partialLogDeriv_connectionWeight_of_norm_lt [Fact ScaleFunctionsProperties] [Fact WeightProperties] {z : ℂ} (hz : z ∈ originComplement) (h4 : ‖z‖ < 1 / 4) :
    lengthScale z * (z.re / ‖z‖ * partialLogDeriv connectionWeight z 0 + z.im / ‖z‖ * partialLogDeriv connectionWeight z 1) =
      1 / 10 - (z.re * Real.tanh z.re + z.im * Real.tanh z.im) / 2 := by
  have hz' : z ≠ 0 := hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz'
  have hell : lengthScale z = ‖z‖ := ((lengthScale_slowWeight_bounds_of_mem_puncturedPlane z hz).2.2 (by linarith)).1
  have hl2 : doubledLengthScale z = 2 * ‖z‖ := (doubledLengthScale_spec z).2.2.2.2.2.2 hz' h4.le
  have hd : fderiv ℝ doubledLengthScale z z = 2 * ‖z‖ := by
    have : doubledLengthScale =ᶠ[𝓝 z] fun x => 2 * ‖x‖ := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h4,
        isOpen_puncturedPlane.mem_nhds hz] with x hx hx'
      exact (doubledLengthScale_spec x).2.2.2.2.2.2 hx' hx.le
    have hn : DifferentiableAt ℝ (fun x : ℂ => ‖x‖) z := DifferentiableAt.norm ℝ differentiableAt_id hz'
    rw [this.fderiv_eq, fderiv_const_mul hn, ContinuousLinearMap.smul_apply, hn.fderiv_norm_self, smul_eq_mul]
  have hsum : z.re * fderiv ℝ doubledLengthScale z 1 + z.im * fderiv ℝ doubledLengthScale z Complex.I = fderiv ℝ doubledLengthScale z z := by
    have e : (fderiv ℝ doubledLengthScale z) z = (fderiv ℝ doubledLengthScale z) (z.re • (1 : ℂ) + z.im • Complex.I) := by
      congr 1; apply Complex.ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hch := Real.cosh_pos z.re
  have hch' := Real.cosh_pos z.im
  simp only [partialLogDeriv, coordDirection, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fderiv_connectionWeight_div_connectionWeight hz, fderiv_connectionWeight_div_connectionWeight hz, hell]
  have key : ‖z‖ * (z.re / ‖z‖ * (-(1 / 2) * (coshWeightDeriv z 1 / coshWeight z) + 1 / 10 * (fderiv ℝ doubledLengthScale z 1 / doubledLengthScale z)) +
      z.im / ‖z‖ * (-(1 / 2) * (coshWeightDeriv z Complex.I / coshWeight z) + 1 / 10 * (fderiv ℝ doubledLengthScale z Complex.I / doubledLengthScale z))) =
      -(1 / 2) * ((z.re * coshWeightDeriv z 1 + z.im * coshWeightDeriv z Complex.I) / coshWeight z) +
        1 / 10 * ((z.re * fderiv ℝ doubledLengthScale z 1 + z.im * fderiv ℝ doubledLengthScale z Complex.I) / doubledLengthScale z) := by
    field_simp
    ring
  rw [key, hsum, hd, hl2]
  simp only [coshWeightDeriv, coshWeight, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul,
    Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

end MonopoleEquations.CovariantDerivCoefficient
