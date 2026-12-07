import MonopoleEquations.CuspNeckDensities.ThickRescaledChartJetBounds
import MonopoleEquations.AreaEstimates.TwistCoordInverse
import MonopoleEquations.CuspNeckDensities.ThickFibreFactorNearCentre
import MonopoleEquations.CuspNeckDensities.ThickBasePotentialSubharmonic
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.ThickPuncturedDiscCharts

theorem jetBoundedOn_congr {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {k : ℕ} {C : ℝ} {S : Set E} {f g : E → A} (hS : IsOpen S) (e : EqOn f g S)
    (h : JetBoundedOn k C S f) : JetBoundedOn k C S g := by
  intro x hx
  have he : f =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hS.mem_nhds hx) e
  refine ⟨?_, fun j hj => ?_⟩
  · have := (h x hx).1
    filter_upwards [this, he.eventually_nhds] with y hy hy'
    exact hy.congr_of_eventuallyEq (show f =ᶠ[𝓝 y] g from hy').symm
  · rw [← (he.iteratedFDeriv ℝ j).eq_of_nhds]
    exact (h x hx).2 j hj

theorem eq_zero_of_norm_latticePoint_lt_two (l : ℝ) (hl : 4 < l) (j k : ℤ) (h : ‖rectangularLatticePoint l j k‖ < 2) : j = 0 ∧ k = 0 := by
  have hre : |(rectangularLatticePoint l j k).re| < 2 := lt_of_le_of_lt (Complex.abs_re_le_norm _) h
  have him : |(rectangularLatticePoint l j k).im| < 2 := lt_of_le_of_lt (Complex.abs_im_le_norm _) h
  simp only [rectangularLatticePoint, add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, ofReal_re, ofReal_im,
    mul_zero, sub_zero, zero_mul, re_ofNat, im_ofNat, I_re, I_im, mul_one, zero_add, add_zero] at hre him
  constructor
  · by_contra hj
    have : (1 : ℝ) ≤ |(j : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
    have : |(j : ℝ) * l| = |(j : ℝ)| * l := by rw [abs_mul, abs_of_pos (show (0:ℝ) < l by linarith)]
    nlinarith [abs_nonneg (j : ℝ)]
  · by_contra hk
    have : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    have : |(k : ℝ) * (2 * π)| = |(k : ℝ)| * (2 * π) := by
      rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 * π by positivity)]
    nlinarith [abs_nonneg (k : ℝ), Real.pi_gt_three]

theorem scaleOfModulus_modulusOfScale (c : ConstantChoice) (s : ℝ) (hs : 0 < s) : scaleOfModulus c (modulusOfScale c s) = s := by
  unfold scaleOfModulus modulusOfScale
  have : 2 * (1 / (2 * s) - c.lengthOffset) + 2 * c.lengthOffset = 1 / s := by field_simp; ring
  rw [this]; simp

theorem baseModulus_le_modulusOfScale (P : LengthIndependentData) (hok : P.IsAdmissible) (s : ℝ) (hs : 0 < s) (hsl : s ≤ scaleOfModulus P.constants P.baseModulus) : P.baseModulus ≤ modulusOfScale P.constants s := by
  have hA := hok.one_le_lengthOffset
  have hl0 : 0 < P.baseModulus := by have := hok.hundred_mul_terminalDepth_add_lengthOffset_le; have := hok.initialDepth_add_two_le_terminalDepth; have := hok.twenty_le_initialDepth; nlinarith
  unfold modulusOfScale
  unfold scaleOfModulus at hsl
  have hp : 0 < 2 * P.baseModulus + 2 * P.constants.lengthOffset := by linarith
  have : s * (2 * P.baseModulus + 2 * P.constants.lengthOffset) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hsl hp.le
    rwa [inv_mul_cancel₀ hp.ne'] at this
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  nlinarith

theorem carriesHolomorphicallyAt_untwistedLogCoord_rescaled (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) (t s r : ℝ) (y₀ : ℂ)
    (hr : 0 < r) (hs0 : 0 < s) (hsl : s ≤ scaleOfModulus P.constants P.baseModulus)
    (hyK : ∀ ξ ∈ ball (0 : ℂ) 1, y₀ + r * ξ ∈ openCentreNhd P b)
    (hsl2 : ∀ ξ ∈ ball (0 : ℂ) 1, (fibreFactorOfCentre P y₀)⁻¹ * fibreFactorOfCentre P (y₀ + r * ξ) ∈ slitPlane) (hee0 : fibreFactorOfCentre P y₀ ≠ 0)
    (ξ : ℂ) (hξ : ξ ∈ ball (0 : ℂ) 1) :
    CarriesHolomorphicallyAt ⟨fun y => y, fun y => basePotentialConj P.constants ((t, s), y₀ + r * y) + 2 * Real.log r,
      fderiv ℝ fun y => ((Real.log ‖fibreFactorOfCentre P (y₀ + r * y)‖ - Real.log ‖fibreFactorOfCentre P y₀‖ : ℝ) : ℂ) +
        (Complex.log (fibreFactorOfCentre P (y₀ + r * y) / fibreFactorOfCentre P y₀)).im * I⟩ (fibreDataOfScale P t s) (fun ξ => untwistedLogCoord P (y₀ + r * ξ)) ξ := by
  set l := modulusOfScale P.constants s with hldef
  have hl : P.baseModulus ≤ l := baseModulus_le_modulusOfScale P hs.isAdmissible s hs0 hsl
  have htl : scaleOfModulus P.constants l = s := scaleOfModulus_modulusOfScale P.constants s hs0
  have hV := MonopoleEquations.ConjugateBasePotentialPositivity.twistCoordInv_analyticAt_and_initialDensity_eq P b hs hpun hath l hl
  have hPs := untwistedLogCoord_spec P b hs hpun hath
  have hAl := MonopoleEquations.ConjugateBasePotentialPositivity.latticePhaseForm_eq_logDerivative P b hs hpun hath l hl
  set G : ℂ → ℂ := fun w => twistCoordInv l (y₀ + r * w) with hGd
  have hGd' : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt G (deriv (twistCoordInv l) (y₀ + r * w) * r) w := by
    intro w hw
    have h1 := (hV _ (hyK w hw)).2.1.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => y₀ + r * w) r w := by
      simpa using ((hasDerivAt_id w).const_mul (r : ℂ)).const_add y₀
    exact h1.comp w h2
  have hsm : ∀ w ∈ ball (0 : ℂ) 1, ContDiffAt ℝ ∞ (fun ξ => untwistedLogCoord P (y₀ + r * ξ)) w := by
    intro w hw
    have h1 := (hPs _ (hyK w hw)).2.2.2.1.self_of_nhds
    have h2 : ContDiffAt ℝ ∞ (fun ξ : ℂ => y₀ + r * ξ) w := by fun_prop
    exact (ContDiffAt.comp (g := untwistedLogCoord P) w h1 h2 : ContDiffAt ℝ ∞ (untwistedLogCoord P ∘ fun ξ => y₀ + r * ξ) w)
  refine ⟨G, fun _ => 0, ?_, ?_, analyticAt_const, ?_, ?_⟩
  · have h2 : AnalyticAt ℂ (fun ξ : ℂ => y₀ + r * ξ) ξ := by fun_prop
    exact (AnalyticAt.comp (g := twistCoordInv l) (hV _ (hyK ξ hξ)).2.1 h2 : AnalyticAt ℂ (twistCoordInv l ∘ fun ξ => y₀ + r * ξ) ξ)
  · show deriv G ξ ≠ 0
    rw [(hGd' ξ hξ).deriv, (hV _ (hyK ξ hξ)).2.2.1]
    exact mul_ne_zero (inv_ne_zero (hV _ (hyK ξ hξ)).2.2.2.1) (by exact_mod_cast hr.ne')
  · filter_upwards [isOpen_ball.mem_nhds hξ] with w hw
    exact hsm w hw
  · filter_upwards [isOpen_ball.mem_nhds hξ] with w hw
    have hy := hyK w hw
    obtain ⟨hW0, hA', hdV, hdn, hUA⟩ := hV _ hy
    refine ⟨?_, ?_, ?_⟩
    · show P.twistedCoordinate l 1 (untwistedLogCoord P (y₀ + r * w)) = twistCoordInv l (y₀ + r * w); exact hW0
    · show initialDensity P.constants l t (P.twistedCoordinate l 1 (untwistedLogCoord P (y₀ + r * w))) + 2 * logNorm (deriv G w) =
        basePotentialConj P.constants ((t, s), y₀ + r * w) + 2 * Real.log r
      rw [hW0, hUA t, (hGd' w hw).deriv, hdV, htl]
      unfold logNorm basePotentialConj
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
        Real.log_mul (inv_ne_zero (norm_ne_zero_iff.2 hdn)) hr.ne', Real.log_inv]
      ring
    · obtain ⟨hEs, hE0, hαA⟩ := hAl _ hy
      set E := P.fibreFactorHorizontalNeg 0 0 with hEd
      set ψ' : ℂ → ℂ := fun ξ => untwistedLogCoord P (y₀ + r * ξ) with hψ'
      have hEd' : DifferentiableAt ℝ E (ψ' w) := hEs.self_of_nhds.differentiableAt (by simp)
      have hψd : DifferentiableAt ℝ ψ' w := (hsm w hw).differentiableAt (by simp)
      have hF : HasFDerivAt (E ∘ ψ') (fderiv ℝ (E ∘ ψ') w) w := (hEd'.comp w hψd).hasFDerivAt
      set Fq : ℂ → ℂ := (fibreFactorOfCentre P y₀)⁻¹ • (E ∘ ψ') with hFq
      have hFqd : HasFDerivAt Fq ((fibreFactorOfCentre P y₀)⁻¹ • fderiv ℝ (E ∘ ψ') w) w := hF.const_smul _
      have hsl' : Fq w ∈ slitPlane := by simpa [hFq, fibreFactorOfCentre, hψ'] using hsl2 w hw
      have hlog := HasDerivAt.comp_hasFDerivAt w (Complex.hasStrictDerivAt_log hsl').hasDerivAt hFqd
      have heq : (fun y => ((Real.log ‖fibreFactorOfCentre P (y₀ + r * y)‖ - Real.log ‖fibreFactorOfCentre P y₀‖ : ℝ) : ℂ) +
          (Complex.log (fibreFactorOfCentre P (y₀ + r * y) / fibreFactorOfCentre P y₀)).im * I) =ᶠ[𝓝 w] Complex.log ∘ Fq := by
        filter_upwards [isOpen_ball.mem_nhds hw] with y hy'
        have hne : fibreFactorOfCentre P (y₀ + r * y) ≠ 0 := (hAl _ (hyK y hy')).2.1
        have e1 : Fq y = fibreFactorOfCentre P (y₀ + r * y) / fibreFactorOfCentre P y₀ := by
          simp only [hFq, Pi.smul_apply, smul_eq_mul, Function.comp_apply, hψ', fibreFactorOfCentre, hEd]; rw [div_eq_inv_mul]
        apply Complex.ext
        · simp only [Function.comp_apply, e1, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
            zero_mul, sub_zero, add_zero, Complex.log_re, norm_div]
          rw [Real.log_div (norm_ne_zero_iff.2 hne) (norm_ne_zero_iff.2 hee0)]
        · simp [Function.comp_apply, e1]
      show (P.latticePhaseForm l (ψ' w)).comp (fderiv ℝ ψ' w) = _ + fderiv ℝ ((fun _ => (0 : ℂ)) ∘ fun y => y) w
      have h0 : fderiv ℝ ((fun _ => (0 : ℂ)) ∘ fun y : ℂ => y) w = 0 := by
        rw [show ((fun _ => (0 : ℂ)) ∘ fun y : ℂ => y) = fun _ => (0 : ℂ) from rfl]; simp
      rw [heq.fderiv_eq, hlog.fderiv, h0, add_zero, hαA, LengthIndependentData.logDerivative, ContinuousLinearMap.smul_comp,
        ← fderiv_comp w hEd' hψd, smul_smul]
      congr 1
      simp only [hFq, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      have : E (ψ' w) ≠ 0 := hE0
      field_simp
      all_goals rfl

end MonopoleEquations.ThickPuncturedDiscCharts
