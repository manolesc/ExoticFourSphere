import MonopoleEquations.RadialAndCylinderGauges.WarpedConnectionCoefficients
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace WarpedScalarCurvature
open PlanarFieldEquations

theorem coe_top_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  exact_mod_cast le_of_eq (top_add (1 : ℕ∞))

theorem contDiffAt_fderiv_apply {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) z :=
  (hf.fderiv_right (m := ∞) coe_top_add_one_le).clm_apply contDiffAt_const

theorem coe_top_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

section
variable {m : WarpedMetric} {U : Set ℂ} {z : ℂ}

theorem contDiffAt_logConformalFactor (hm : m.IsSmoothPositiveOn U) (hz : z ∈ U) : ContDiffAt ℝ ∞ m.logConformalFactor z :=
  hm.contDiffOn_logConformalFactor.contDiffAt (hm.isOpen.mem_nhds hz)
theorem contDiffAt_firstFiberWarp (hm : m.IsSmoothPositiveOn U) (hz : z ∈ U) : ContDiffAt ℝ ∞ m.firstFiberWarp z :=
  hm.contDiffOn_firstFiberWarp.contDiffAt (hm.isOpen.mem_nhds hz)
theorem contDiffAt_secondFiberWarp (hm : m.IsSmoothPositiveOn U) (hz : z ∈ U) : ContDiffAt ℝ ∞ m.secondFiberWarp z :=
  hm.contDiffOn_secondFiberWarp.contDiffAt (hm.isOpen.mem_nhds hz)

theorem contDiffAt_metricFirstDerivs (hm : m.IsSmoothPositiveOn U) (hz : z ∈ U) (r : Fin 6) : ContDiffAt ℝ ∞ (metricFirstDerivs m r) z := by
  have hlP : ContDiffAt ℝ ∞ (logFirstFiberWarp m) z := (contDiffAt_firstFiberWarp hm hz).log (hm.fiberWarps_pos z hz).1.ne'
  have hlQ : ContDiffAt ℝ ∞ (logSecondFiberWarp m) z := (contDiffAt_secondFiberWarp hm hz).log (hm.fiberWarps_pos z hz).2.ne'
  fin_cases r
  · exact contDiffAt_fderiv_apply (contDiffAt_logConformalFactor hm hz) 1
  · exact contDiffAt_fderiv_apply (contDiffAt_logConformalFactor hm hz) Complex.I
  · exact contDiffAt_fderiv_apply hlP 1
  · exact contDiffAt_fderiv_apply hlP Complex.I
  · exact contDiffAt_fderiv_apply hlQ 1
  · exact contDiffAt_fderiv_apply hlQ Complex.I

def metricConnectionCoeff (m : WarpedMetric) (i j k : Fin 4) (z : ℂ) : ℝ := Real.exp (-m.logConformalFactor z) * connectionCoeffs (fun r => metricFirstDerivs m r z) i j k

theorem metricConnectionCoeff_eq_exp_mul_sum (m : WarpedMetric) (i j k : Fin 4) : metricConnectionCoeff m i j k =
    fun y => Real.exp (-m.logConformalFactor y) * ∑ r, metricFirstDerivs m r y * connectionCoeffs (Pi.single r 1) i j k := by
  funext y; simp only [metricConnectionCoeff]; rw [connectionCoeffs_eq_sum_single]

theorem fderiv_metricConnectionCoeff_apply (hm : m.IsSmoothPositiveOn U) (hz : z ∈ U) (i j k : Fin 4) (v : ℂ) :
    fderiv ℝ (metricConnectionCoeff m i j k) z v = -(fderiv ℝ m.logConformalFactor z v) * metricConnectionCoeff m i j k z +
      Real.exp (-m.logConformalFactor z) * connectionCoeffs (fun r => fderiv ℝ (metricFirstDerivs m r) z v) i j k := by
  have h1 : HasFDerivAt (fun y => Real.exp (-m.logConformalFactor y)) (Real.exp (-m.logConformalFactor z) • (-fderiv ℝ m.logConformalFactor z)) z :=
    ((contDiffAt_logConformalFactor hm hz).differentiableAt coe_top_ne_zero).hasFDerivAt.neg.exp
  have h2 : HasFDerivAt (fun y => ∑ r, metricFirstDerivs m r y * connectionCoeffs (Pi.single r 1) i j k)
      (∑ r, connectionCoeffs (Pi.single r 1) i j k • fderiv ℝ (metricFirstDerivs m r) z) z :=
    HasFDerivAt.fun_sum fun r _ =>
      ((contDiffAt_metricFirstDerivs hm hz r).differentiableAt coe_top_ne_zero).hasFDerivAt.mul_const _
  have h : HasFDerivAt (fun y => Real.exp (-m.logConformalFactor y) * ∑ r, metricFirstDerivs m r y * connectionCoeffs (Pi.single r 1) i j k) _ z :=
    h1.mul h2
  conv_lhs => rw [metricConnectionCoeff_eq_exp_mul_sum]
  rw [h.fderiv, metricConnectionCoeff, connectionCoeffs_eq_sum_single (fun r => metricFirstDerivs m r z), connectionCoeffs_eq_sum_single (fun r => fderiv ℝ (metricFirstDerivs m r) z v)]
  simp [Finset.mul_sum, Finset.sum_mul]
  simp only [Fin.sum_univ_six]
  ring

theorem differentiableAt_metricConnectionCoeff (hm : m.IsSmoothPositiveOn U) (hz : z ∈ U) (i j k : Fin 4) : DifferentiableAt ℝ (metricConnectionCoeff m i j k) z := by
  rw [metricConnectionCoeff_eq_exp_mul_sum]
  exact (((contDiffAt_logConformalFactor hm hz).differentiableAt coe_top_ne_zero).neg.exp).mul
    (DifferentiableAt.fun_sum fun r _ => ((contDiffAt_metricFirstDerivs hm hz r).differentiableAt coe_top_ne_zero).mul_const _)

theorem fderiv_log_apply_mul_eq {f : ℂ → ℝ} {y : ℂ} (hf : DifferentiableAt ℝ f y) (hp : f y ≠ 0) (v : ℂ) :
    fderiv ℝ (fun y => Real.log (f y)) y v * f y = fderiv ℝ f y v := by
  rw [(hf.hasFDerivAt.log hp).fderiv]
  simp
  field_simp

theorem fderiv_fderiv_log_apply_mul_add_eq {f : ℂ → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hpos : ∀ y ∈ U, 0 < f y)
    (hz : z ∈ U) (v : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ (fun y => Real.log (f y)) y v) z v * f z +
      fderiv ℝ (fun y => Real.log (f y)) z v * fderiv ℝ f z v =
      fderiv ℝ (fun y => fderiv ℝ f y v) z v := by
  have hev : (fun y => fderiv ℝ (fun y => Real.log (f y)) y v * f y) =ᶠ[𝓝 z]
      fun y => fderiv ℝ f y v :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy =>
      fderiv_log_apply_mul_eq ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt coe_top_ne_zero) (hpos y hy).ne' v
  have hL : ContDiffAt ℝ ∞ (fun y => Real.log (f y)) z :=
    (hf.contDiffAt (hU.mem_nhds hz)).log (hpos z hz).ne'
  have hd1 := (contDiffAt_fderiv_apply hL v).differentiableAt coe_top_ne_zero
  have hd2 := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt coe_top_ne_zero
  rw [← hev.fderiv_eq, fderiv_fun_mul hd1 hd2]
  simp
  ring

end
end WarpedScalarCurvature
end MonopoleEquations
