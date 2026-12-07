import MonopoleEquations.AreaEstimates.GluingHypotheses
import MonopoleEquations.NeckMetricEstimates.OrientationReversingLoop
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Calculus.FDeriv.Measurable
open scoped Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.NeckAreaBound
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem exp_selfInteractionTerm_add_farInteractionTerm_le (hP : ProfileFunctionProperties) {A l x : ℝ} (hA : 0 < A) (hx : 0 < x) (hxl : x < 2 * l) :
    Real.exp (selfInteractionTerm A (2 * l + 2 * A)⁻¹ x + farInteractionTerm A (2 * l + 2 * A)⁻¹ x) ≤
      π ^ 2 * A ^ 2 / 4 * (1 / x ^ 2 + 1 / (2 * l - x) ^ 2) := by
  have hM : 0 < 2 * l + 2 * A := by linarith
  set t := (2 * l + 2 * A)⁻¹ with ht_def
  have ht : 0 < t := inv_pos.2 hM
  have htM : t * (2 * l + 2 * A) = 1 := inv_mul_cancel₀ hM.ne'
  have htA : 0 < t * A := mul_pos ht hA
  have hyA := mul_add t A x
  have htx : 0 < t * x := mul_pos ht hx
  have htA1 : t * A < 1 := by nlinarith
  have hy0 : 0 < t * (A + x) := by linarith
  have hy1 : t * (A + x) < 1 := by nlinarith
  have hG := hP.ownTerm_eq_sub_profile A t x hA ht htA1 (by linarith) hy1
  have hF : farInteractionTerm A t x = logSincProfile (1 - t * (A + x)) - logSincProfile (1 - t * A) := rfl
  have hs1 := hP.profile_add_profile_one_sub (t * (A + x)) ⟨hy0, hy1⟩
  have hs2 := hP.profile_add_profile_one_sub (t * A) ⟨htA, htA1⟩
  have hpi := Real.pi_pos
  have hsy : 0 < Real.sin (π * (t * (A + x))) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hsA : 0 < Real.sin (π * (t * A)) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have heq : selfInteractionTerm A t x + farInteractionTerm A t x = 2 * Real.log (Real.sin (π * (t * A)) / π) -
      2 * Real.log (Real.sin (π * (t * (A + x))) / π) := by
    rw [hG, hF]; linarith
  have e2 : ∀ a : ℝ, 0 < a → Real.exp (2 * Real.log a) = a ^ 2 := fun a ha => by
    rw [two_mul, Real.exp_add, Real.exp_log ha, sq]
  have hexp : Real.exp (selfInteractionTerm A t x + farInteractionTerm A t x) =
      Real.sin (π * (t * A)) ^ 2 / Real.sin (π * (t * (A + x))) ^ 2 := by
    rw [heq, Real.exp_sub, e2 _ (by positivity), e2 _ (by positivity), div_pow, div_pow]
    field_simp
  have hx2 : 0 < 2 * l - x := by linarith
  have hmain : ∀ m : ℝ, 0 < m → m ≤ Real.sin (π * (t * (A + x))) → (m = 2 * t * x ∨ m = 2 * t * (2 * l - x)) →
      1 / Real.sin (π * (t * (A + x))) ^ 2 ≤ 1 / (4 * t ^ 2) * (1 / x ^ 2 + 1 / (2 * l - x) ^ 2) := by
    intro m hm hms hm'
    have h1 : 1 / Real.sin (π * (t * (A + x))) ^ 2 ≤ 1 / m ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hm.le hms 2)
    rcases hm' with rfl | rfl
    · calc _ ≤ 1 / (2 * t * x) ^ 2 := h1
        _ = 1 / (4 * t ^ 2) * (1 / x ^ 2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · calc _ ≤ 1 / (2 * t * (2 * l - x)) ^ 2 := h1
        _ = 1 / (4 * t ^ 2) * (1 / (2 * l - x) ^ 2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hkey : 1 / Real.sin (π * (t * (A + x))) ^ 2 ≤ 1 / (4 * t ^ 2) * (1 / x ^ 2 + 1 / (2 * l - x) ^ 2) := by
    rcases le_or_gt (t * (A + x)) (1 / 2) with hy | hy
    · have h := Real.mul_le_sin (x := π * (t * (A + x))) (by positivity) (by nlinarith)
      have h' : 2 / π * (π * (t * (A + x))) = 2 * (t * (A + x)) := by field_simp
      exact hmain (2 * t * x) (by positivity) (by nlinarith) (Or.inl rfl)
    · have hpy : Real.sin (π * (t * (A + x))) = Real.sin (π * (1 - t * (A + x))) := by
        rw [← Real.sin_pi_sub]; ring_nf
      have h := Real.mul_le_sin (x := π * (1 - t * (A + x))) (by nlinarith) (by nlinarith)
      have h' : 2 / π * (π * (1 - t * (A + x))) = 2 * (1 - t * (A + x)) := by field_simp
      have h1y : 1 - t * (A + x) = t * A + t * (2 * l - x) := by linear_combination -htM
      have h2 : 0 < t * (2 * l - x) := mul_pos ht hx2
      exact hmain (2 * t * (2 * l - x)) (by positivity) (by rw [hpy]; nlinarith) (Or.inr rfl)
  rw [hexp]
  have hsA2 : Real.sin (π * (t * A)) ^ 2 ≤ (π * (t * A)) ^ 2 :=
    pow_le_pow_left₀ hsA.le (Real.sin_le (by positivity)) 2
  calc Real.sin (π * (t * A)) ^ 2 / Real.sin (π * (t * (A + x))) ^ 2 =
        Real.sin (π * (t * A)) ^ 2 * (1 / Real.sin (π * (t * (A + x))) ^ 2) := by ring
    _ ≤ (π * (t * A)) ^ 2 * (1 / (4 * t ^ 2) * (1 / x ^ 2 + 1 / (2 * l - x) ^ 2)) :=
        mul_le_mul hsA2 hkey (by positivity) (by positivity)
    _ = _ := by field_simp

theorem det_restrictScalars_smulRight_eq_normSq (d : ℂ) :
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ).det = Complex.normSq d := by
  show LinearMap.det (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ :
    ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = _
  have h : (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ d := by
    refine LinearMap.ext fun z => ?_
    simp [mul_comm]
  rw [h, ← Algebra.norm_apply, Algebra.norm_complex_apply]

def cuspDensity (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (1 / (‖z‖ ^ 2 * Real.log ‖z‖ ^ 2))

theorem lintegral_normSq_deriv_mul_cuspDensity_le (hPI : LIntegralProductFormulas) {S : Set ℂ} (hS : MeasurableSet S) {f : ℂ → ℂ}
    (hf : ∀ W ∈ S, HasDerivAt f (deriv f W) W) (hinj : InjOn f S) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hmap : ∀ W ∈ S, ‖f W‖ < r) :
    ∫⁻ W in S, ENNReal.ofReal (Complex.normSq (deriv f W)) * cuspDensity (f W) ≤
      ENNReal.ofReal (2 * π / -Real.log r) := by
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure ℂ) hS
    (f' := fun W => (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f W)).restrictScalars ℝ)
    (fun W hW => ((hf W hW).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hinj cuspDensity
  simp only [det_restrictScalars_smulRight_eq_normSq, abs_of_nonneg (Complex.normSq_nonneg _)] at hcv
  rw [← hcv]
  calc ∫⁻ z in f '' S, cuspDensity z ≤ ∫⁻ z in ball (0 : ℂ) r, cuspDensity z :=
        lintegral_mono_set (by rintro _ ⟨W, hW, rfl⟩; simpa using hmap W hW)
    _ = _ := hPI.lintegral_ball_cusp_density r hr0 hr1

end MonopoleEquations.NeckAreaBound
