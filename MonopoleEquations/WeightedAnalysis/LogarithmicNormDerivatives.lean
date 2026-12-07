import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace WarpedMetricAsymptotics
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem partialLogDeriv_eq_sum_of_log_eq {f : ℂ → ℝ} {z : ℂ} (F : Fin 4 → ℂ → ℝ) (L : Fin 4 → ℂ →L[ℝ] ℝ)
    (hF : ∀ i, HasFDerivAt (F i) (L i) z) (c0 : ℝ) (a : Fin 4 → ℝ)
    (hf : ∀ᶠ w in 𝓝 z, 0 < f w ∧ Real.log (f w) = c0 + ∑ i, a i * F i w) (j : Fin 2) :
    partialLogDeriv f z j = ∑ i, a i * L i (coordDirection j) := by
  have hG : HasFDerivAt (fun w => c0 + ∑ i, a i * F i w) (∑ i, a i • L i) z :=
    (HasFDerivAt.sum (u := Finset.univ) fun i _ => (hF i).const_mul (a i)).const_add c0
  have he : f =ᶠ[𝓝 z] fun w => Real.exp (c0 + ∑ i, a i * F i w) := hf.mono fun w hw => by
    show f w = Real.exp _
    rw [← hw.2, Real.exp_log hw.1]
  have hz : f z = Real.exp (c0 + ∑ i, a i * F i z) := he.eq_of_nhds
  have hd := hG.exp.congr_of_eventuallyEq he
  unfold partialLogDeriv
  rw [hd.fderiv, hz]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    smul_eq_mul]
  field_simp

theorem log_sqrt_div_mul_rpow {x y l a : ℝ} (hx : 0 < x) (hy : 0 < y) (hl : 0 < l) :
    Real.log (√(x / y) * l ^ a) = 1 / 2 * Real.log x - 1 / 2 * Real.log y + a * Real.log l := by
  rw [Real.log_mul (Real.sqrt_pos.2 (div_pos hx hy)).ne' (Real.rpow_pos_of_pos hl a).ne',
    Real.log_sqrt (div_pos hx hy).le, Real.log_div hx.ne' hy.ne', Real.log_rpow hl]
  ring

theorem log_inv_sq_mul_div {x W V : ℝ} (hx : 0 < x) (hW : 0 < W) (hV : 0 < V) :
    Real.log ((x ^ 2)⁻¹ * W / V) = -2 * Real.log x + Real.log W - Real.log V := by
  rw [Real.log_div (by positivity) hV.ne', Real.log_mul (by positivity) hW.ne', Real.log_inv,
    Real.log_pow]
  push_cast; ring

theorem log_inv_sq_mul_div_mul_rpow {x W V l b : ℝ} (hx : 0 < x) (hW : 0 < W) (hV : 0 < V) (hl : 0 < l) :
    Real.log ((x ^ 2)⁻¹ * W / V * l ^ b) =
      -2 * Real.log x + Real.log W - Real.log V + b * Real.log l := by
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hl b).ne', log_inv_sq_mul_div hx hW hV,
    Real.log_rpow hl]

def logWeights (τ : ℝ) : Fin 4 → ℂ → ℝ :=
  ![fun w => Real.log (slowWeight w), fun w => Real.log ((warpedMetric τ).fiberWarpProduct w), fun w => Real.log (coshWeight w),
    fun w => Real.log ‖w‖]
def logWeightDeriv (τ : ℝ) (z : ℂ) (i : Fin 4) : ℂ →L[ℝ] ℝ := fderiv ℝ (logWeights τ i) z
def directionCosines (z : ℂ) : Fin 2 → ℝ := ![z.re / ‖z‖, z.im / ‖z‖]

def fderivLogNorm (z : ℂ) : ℂ →L[ℝ] ℝ := (‖z‖ ^ 2)⁻¹ • innerSL ℝ z
theorem hasFDerivAt_log_norm {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => Real.log ‖w‖) (fderivLogNorm z) z := by
  have h1 := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.log
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))).const_mul (1 / 2 : ℝ)
  have e : (fun w : ℂ => Real.log ‖w‖) = fun w => 1 / 2 * Real.log (‖w‖ ^ 2) := by
    ext w; rw [Real.log_pow]; push_cast; ring
  rw [e]; refine h1.congr_fderiv ?_; ext v; simp [fderivLogNorm]; ring

theorem norm_mul_fderivLogNorm_coordDirection {z : ℂ} (hz : z ≠ 0) (j : Fin 2) : ‖z‖ * fderivLogNorm z (coordDirection j) = directionCosines z j := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  fin_cases j <;> simp [fderivLogNorm, coordDirection, directionCosines, Complex.inner] <;> field_simp

theorem norm_coordDirection (j : Fin 2) : ‖coordDirection j‖ = 1 := by
  fin_cases j <;> simp [coordDirection]

end WarpedMetricAsymptotics
end MonopoleEquations
