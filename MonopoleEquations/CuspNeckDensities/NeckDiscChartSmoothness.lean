import MonopoleEquations.CuspNeckDensities.LongNeckDiscChart
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing


variable {P : LengthIndependentData} [Fact NeckRescalingFamilyProperties] [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact SmoothDiffeoFamilyClosure] {l l' X ε : ℝ} {ζ : ℂ}

theorem isOpen_largeModulusPairs : IsOpen largeModulusPairs :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

theorem contDiff_modulusChange (hS : P.StandardHypotheses) (h : 10 < l) (h' : 10 < l') : ContDiff ℝ ∞ (P.modulusChange l l') := by
  have H : SmoothDiffeoFamilyClosure := @Fact.out SmoothDiffeoFamilyClosure _
  unfold SmoothDiffeoFamilyClosure at H
  exact ((H (E := ℝ × ℝ) (E' := ℝ) (A := ℂ) largeModulusPairs (fun p => P.modulusChange p.1 p.2) (fun p => P.modulusChange p.2 p.1)
    (fun p => P.modulusChange p.1 p.2) (fun p => P.modulusChange p.2 p.1)).2.2.2 isOpen_largeModulusPairs hS.modulusChangeSpec.isSmoothDiffeomorphFamily (l, l') ⟨h, h'⟩).1

theorem analyticAt_twoArtanhHalf {z : ℂ} (hz : ‖z‖ < 2) : AnalyticAt ℂ twoArtanhHalf z := ((Fact.out : TwoArtanhHalfProperties).localCoord_exp_twoArtanhHalf z hz).2.1
theorem contDiffAt_twoArtanhHalf {z : ℂ} (hz : ‖z‖ < 2) : ContDiffAt ℝ ∞ twoArtanhHalf z :=
  ((analyticAt_twoArtanhHalf hz).contDiffAt (n := ∞)).restrict_scalars ℝ

theorem contDiffAt_neckDiscChart (hS : P.StandardHypotheses) (c : IsNeckCentre P l ζ X ε) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) :
    ContDiffAt ℝ ∞ (neckDiscChart P l ε ζ) y := by
  have k := constant_bounds hS
  have s := (c.isNeckPoint_mul_exp_of_mem_ball hS hy).norm_le hS
  have i : ContDiffAt ℝ ∞ (fun ξ : ℂ => ζ * exp (ε * ξ)) y :=
    (contDiff_const.mul (contDiff_const.mul contDiff_id).cexp).contDiffAt
  exact (contDiff_modulusChange hS (by linarith [c.three_mul_baseModulus_le]) (by linarith)).contDiffAt.comp y
    ((contDiffAt_twoArtanhHalf (by linarith)).comp y i)

theorem isSmoothNear_neckDiscChart (hS : P.StandardHypotheses) (c : IsNeckCentre P l ζ X ε) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : IsSmoothNear (neckDiscChart P l ε ζ) ξ := by
  filter_upwards [isOpen_ball.mem_nhds hξ] with y hy using contDiffAt_neckDiscChart hS c hy

theorem analyticAt_twoArtanhHalfChart {ζ' w : ℂ} (hz : ‖ζ' * exp (ε * w)‖ < 2) : AnalyticAt ℂ (twoArtanhHalfChart ζ' ε) w :=
  AnalyticAt.comp (f := fun w : ℂ => ζ' * exp (ε * w)) (analyticAt_twoArtanhHalf hz)
    (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp)

theorem deriv_twoArtanhHalfChart {ζ' w : ℂ} (hz : ‖ζ' * exp (ε * w)‖ < 2) :
    deriv (twoArtanhHalfChart ζ' ε) w = deriv twoArtanhHalf (ζ' * exp (ε * w)) * (ζ' * exp (ε * w) * ε) := by
  have i : HasDerivAt (fun w : ℂ => ζ' * exp (ε * w)) (ζ' * (exp (ε * w) * ((ε : ℂ) * 1))) w :=
    ((hasDerivAt_id w).const_mul (ε : ℂ)).cexp.const_mul ζ'
  have := ((analyticAt_twoArtanhHalf hz).differentiableAt.hasDerivAt.comp w i).deriv
  rw [show twoArtanhHalfChart ζ' ε = twoArtanhHalf ∘ fun w : ℂ => ζ' * exp (ε * w) from rfl, this]; ring

theorem deriv_localCoordAtOne_exp_mul_deriv_twoArtanhHalf {z : ℂ} (hz : ‖z‖ ≤ 1) : deriv (fun y => localCoordAtOne (exp y)) (twoArtanhHalf z) * deriv twoArtanhHalf z = 1 := by
  have a := ((Fact.out : TwoArtanhHalfProperties).norm_twoArtanhHalf_bounds z hz).2
  have h1 := (((Fact.out : TwoArtanhHalfProperties).twoArtanhHalf_localCoord_exp (twoArtanhHalf z) (by linarith)).2.1).differentiableAt.hasDerivAt
  have h2 := (analyticAt_twoArtanhHalf (z := z) (by linarith)).differentiableAt.hasDerivAt
  have h3 := h1.comp z h2
  have e : ((fun y => localCoordAtOne (exp y)) ∘ twoArtanhHalf) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : ℂ) 2 by rw [mem_ball_zero_iff]; linarith)] with y hy
    exact ((Fact.out : TwoArtanhHalfProperties).localCoord_exp_twoArtanhHalf y (by rwa [mem_ball_zero_iff] at hy)).1
  exact (h3.congr_of_eventuallyEq e.symm).unique (hasDerivAt_id z)

theorem logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  simp only [logNorm, norm_mul]; exact Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)

theorem initialDensity_twoArtanhHalf_of_isNeckPoint (hS : P.StandardHypotheses) (hl' : P.baseModulus ≤ l') {z : ℂ} (h : IsNeckPoint P l' z) (he : 0 < ε) (t : ℝ) :
    initialDensity P.constants l' t (twoArtanhHalf z) + 2 * logNorm (deriv twoArtanhHalf z * (z * ε)) =
      selfInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l') (-logNorm z) + farInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l') (-logNorm z) + 2 * Real.log ε := by
  have k := constant_bounds hS
  obtain ⟨a1, a2, a3⟩ := h.norm_twoArtanhHalf_lt hS
  have s := h.norm_le hS
  have d := deriv_localCoordAtOne_exp_mul_deriv_twoArtanhHalf (z := z) (by linarith)
  have d1 : deriv (fun y => localCoordAtOne (exp y)) (twoArtanhHalf z) ≠ 0 := left_ne_zero_of_mul_eq_one d
  have d2 : deriv twoArtanhHalf z ≠ 0 := right_ne_zero_of_mul_eq_one d
  have he' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  have n := hS.initialDensityProperties.initialDensity_eq_neckProfile_of_near_zero l' t (by linarith) (twoArtanhHalf z) (by linarith) a3 (by rw [a2]; linarith [h.2.1])
    (by rw [a2]; linarith [h.2.2])
  rw [a2] at n
  rw [n]
  have e : logNorm (deriv (fun y => localCoordAtOne (exp y)) (twoArtanhHalf z) / z) + logNorm (deriv twoArtanhHalf z * (z * ε)) = Real.log ε := by
    rw [← logNorm_mul (div_ne_zero d1 h.1) (mul_ne_zero d2 (mul_ne_zero h.1 he'))]
    have : deriv (fun y => localCoordAtOne (exp y)) (twoArtanhHalf z) / z * (deriv twoArtanhHalf z * (z * ε)) = ε := by
      have hz := h.1
      field_simp
      linear_combination d
    rw [this, logNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he]
  linarith

theorem logDerivative_comp_fderiv_of_eq_mul_exp {E ψ φ : ℂ → ℂ} {c y : ℂ} (hc : c ≠ 0) (hE : DifferentiableAt ℝ E (ψ y))
    (hψ : DifferentiableAt ℝ ψ y) (hφ : DifferentiableAt ℝ φ y)
    (e : (E ∘ ψ) =ᶠ[𝓝 y] fun y => c * exp (φ y)) :
    (LengthIndependentData.logDerivative E (ψ y)).comp (fderiv ℝ ψ y) = fderiv ℝ φ y := by
  have h1 : fderiv ℝ (E ∘ ψ) y = (fderiv ℝ E (ψ y)).comp (fderiv ℝ ψ y) := fderiv_comp y hE hψ
  have h2 : HasFDerivAt (fun y => c * exp (φ y)) (c • (exp (φ y) • fderiv ℝ φ y)) y :=
    hφ.hasFDerivAt.cexp.const_mul c
  have h3 : fderiv ℝ (E ∘ ψ) y = c • (exp (φ y) • fderiv ℝ φ y) := by
    rw [e.fderiv_eq]; exact h2.fderiv
  have h4 : E (ψ y) = c * exp (φ y) := e.self_of_nhds
  rw [LengthIndependentData.logDerivative, ContinuousLinearMap.smul_comp, ← h1, h3, h4, smul_smul, smul_smul]
  have : (c * exp (φ y))⁻¹ * c * exp (φ y) = 1 := by
    have := Complex.exp_ne_zero (φ y); field_simp
  rw [this, one_smul]

end MonopoleEquations.LongNeckCharts
