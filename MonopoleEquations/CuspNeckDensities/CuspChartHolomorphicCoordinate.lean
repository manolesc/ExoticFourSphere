import MonopoleEquations.CuspNeckDensities.CuspChartCentre
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

section
variable (P : LengthIndependentData)
def twistAngle (x₀ : ℂ) (τ : ℝ) : ℝ := (1 - smoothStep (τ - 2)) * (logNormSign P x₀ * (π / 2))
def rotatedCuspCoord (x₀ : ℂ) (τ : ℝ) (y : ℂ) : ℂ := expScaledCuspCoord P x₀ y * exp (((twistAngle P x₀ τ : ℝ) : ℂ) * I)
def coordinateOffset (x₀ : ℂ) (τ B : ℝ) : ℂ := if logNormSign P x₀ = 1 then ((smoothStep (τ - 4) * B / 2 : ℝ) : ℂ) else
  -((smoothStep (τ - 4) * B / 2 : ℝ) : ℂ) + (LengthIndependentData.rotationAngle τ : ℂ) * I
def cuspComplexCoordinate (x₀ : ℂ) (τ B : ℝ) (y : ℂ) : ℂ := cuspMapInverse (P.rampedModulus τ) (rotatedCuspCoord P x₀ τ y) + coordinateOffset P x₀ τ B

variable {P} {K : ℝ} {x₀ : ℂ} [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold]

lemma CentreHypotheses.baseModulus_le_rampedModulus (h : CentreHypotheses P K x₀) (τ : ℝ) : P.baseModulus ≤ P.rampedModulus τ ∧ 10 < P.rampedModulus τ := by
  have h1 := (h.standardHypotheses.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1; have := h.ten_lt_baseModulus; exact ⟨h1, by linarith⟩

lemma CentreHypotheses.radialTwist_logNorm_expScaledCuspCoord (h : CentreHypotheses P K x₀) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) :
    P.twists.radialTwist (logNorm (expScaledCuspCoord P x₀ y)) = logNormSign P x₀ * (π / 2) := by
  have k := h.le_neg_logNormSign_mul_logNorm hy; have := h.thirty_le
  rcases h.logNormSign_eq_one_or_neg_one with he | he <;> rw [he] at k ⊢
  · rw [radialTwist_of_le_neg_two P.twists (by linarith)]; ring
  · rw [P.twists.radialTwist_eq_neg_pi_div_two _ (by linarith)]; ring

lemma CentreHypotheses.isFarFromUnitCircle_rotatedCuspCoord (h : CentreHypotheses P K x₀) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) (τ : ℝ) :
    CuspCharts.IsFarFromUnitCircle (rotatedCuspCoord P x₀ τ y) := h.isFarFromUnitCircle_mul_exp hy _

lemma CentreHypotheses.norm_localCoordAtOne_exp_cuspChart_le (h : CentreHypotheses P K x₀) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) (l : ℝ) (hl : P.baseModulus ≤ l) :
    ‖localCoordAtOne (exp (cuspChart P x₀ y))‖ ≤ Real.exp (-(2 * P.baseModulus) + min P.baseModulus l / 2) := by
  unfold cuspChart; rw [localCoordAtOne_exp_cuspMapInverse h.ten_lt_baseModulus (h.isFarFromUnitCircle_expScaledCuspCoord hy), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, min_eq_left hl, Real.exp_add]
  have h1 := norm_invLinearFractional_le (h.isFarFromUnitCircle_expScaledCuspCoord hy)
  have h2 : (3 : ℝ) / 2 ≤ Real.exp (P.baseModulus / 2) := by
    have := Real.add_one_le_exp (P.baseModulus / 2); have := h.ten_lt_baseModulus; linarith
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le

lemma CentreHypotheses.twistedCoordinate_cuspChart (h : CentreHypotheses P K x₀) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) (τ : ℝ) :
    P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) (cuspChart P x₀ y) = cuspMapInverse (P.rampedModulus τ) (rotatedCuspCoord P x₀ τ y) := by
  obtain ⟨hl0, hl⟩ := h.baseModulus_le_rampedModulus τ
  have hp := h.norm_cuspChart_lt hy
  have hp1 : ‖cuspChart P x₀ y‖ < 1 := by linarith
  have Pu := (Fact.out : PunctureEstimatesHold) _ hl
  have tw := (h.standardHypotheses.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate _ (1 - smoothStep (τ - 2)) hl (cuspChart P x₀ y)).1 hp1
  rw [(h.standardHypotheses.modulusChangeSpec.twistCoordOfLog_map_of_deep _ _ h.ten_lt_baseModulus hl _ hp1 (h.norm_localCoordAtOne_exp_cuspChart_le hy _ hl0)), h.twistCoordOfLog_cuspChart hy] at tw
  have dk := h.standardHypotheses.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint _ (1 - smoothStep (τ - 2)) hl (cuspChart P x₀ y) 0 0
  rw [latticePoint_zero_zero, latticePoint_zero_zero, sub_zero, sub_zero] at dk
  have hn : ‖P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) (cuspChart P x₀ y)‖ < 1 := dk.2.2.2.2.2.2.mp hp1
  have hS : P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) (cuspChart P x₀ y) ∈ offPunctures (P.rampedModulus τ) :=
    dk.2.2.2.2.2.1.mpr (h.cuspChart_mem_offPunctures hy)
  have hr : latticeReduce (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) (cuspChart P x₀ y)) =
      P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) (cuspChart P x₀ y) := latticeReduce_of_norm_lt_two (by linarith) (by linarith)
  have hg := h.isFarFromUnitCircle_rotatedCuspCoord hy τ
  apply Pu.twistCoordOfLog_injOn ⟨by linarith, by have := hS.2; rwa [hr] at this⟩
    ⟨by linarith [norm_cuspMapInverse_lt hl hg], (cuspMapInverse_ne_puncturePos hl hg).2⟩
  rw [tw, twistCoordOfLog_cuspMapInverse hl hg, LengthIndependentData.radialTwistMap, h.radialTwist_logNorm_expScaledCuspCoord hy, rotatedCuspCoord, twistAngle]

lemma CentreHypotheses.complexCoordinate_cuspChart (h : CentreHypotheses P K x₀) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) {τ B : ℝ} (hD : P.IsOccurringParam τ B) :
    P.complexCoordinate τ B (cuspChart P x₀ y) = cuspComplexCoordinate P x₀ τ B y := by
  have hB : P.baseBound - 1 < B := by linarith [hD.1]
  have hc := h.standardHypotheses.coordinateFamilySpec.eq_translate_near_punctures τ B hB (cuspChart P x₀ y) (by linarith [h.norm_cuspChart_lt hy]) (Or.inl (by
    rw [h.twistCoordOfLog_cuspChart hy]; have k := h.le_neg_logNormSign_mul_logNorm hy; have := h.thirty_le
    rcases h.logNormSign_eq_one_or_neg_one with he | he <;> rw [he] at k
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith))
  have hre := h.re_cuspChart_pos_or_nonpos hy
  unfold cuspComplexCoordinate coordinateOffset
  rcases h.logNormSign_eq_one_or_neg_one with he | he
  · rw [(hc.1 (hre.1 he)).2, h.twistedCoordinate_cuspChart hy, if_pos he]
  · rw [(hc.2 (hre.2 he)).2, h.twistedCoordinate_cuspChart hy, if_neg (by rw [he]; norm_num)]; ring

end

lemma two_mul_logNorm_div_add_eq_log {d g w : ℂ} {r : ℝ} (hr : 0 < r) (hw : w ≠ 0) (e : d * g = r * w) :
    2 * logNorm (d / w) + 2 * logNorm g = 2 * Real.log r := by
  have hrw : (r : ℂ) * w ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') hw
  have hd : d ≠ 0 := by rintro rfl; rw [zero_mul] at e; exact hrw e.symm
  have hg : g ≠ 0 := by rintro rfl; rw [mul_zero] at e; exact hrw e.symm
  unfold logNorm
  rw [← mul_add, ← Real.log_mul (norm_ne_zero_iff.mpr (div_ne_zero hd hw)) (norm_ne_zero_iff.mpr hg),
    ← norm_mul, div_mul_eq_mul_div, e, mul_div_assoc, div_self hw, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.le]

lemma hasDerivAt_rotatedCuspCoord (P : LengthIndependentData) (x₀ : ℂ) (τ : ℝ) (y : ℂ) :
    HasDerivAt (rotatedCuspCoord P x₀ τ) ((cuspScale P x₀ : ℂ) * rotatedCuspCoord P x₀ τ y) y := by
  have := ((((hasDerivAt_id y).const_mul (cuspScale P x₀ : ℂ)).cexp).const_mul (cuspMapCentre P x₀)).mul_const
    (exp (((twistAngle P x₀ τ : ℝ) : ℂ) * I))
  rw [show rotatedCuspCoord P x₀ τ = fun y => cuspMapCentre P x₀ * cexp (↑(cuspScale P x₀) * id y) * cexp (↑(twistAngle P x₀ τ) * I)
    from rfl]
  refine this.congr_deriv ?_
  simp only [id_eq, mul_one]; ring

section
variable {P : LengthIndependentData} {K : ℝ} {x₀ : ℂ} [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold]

lemma analyticAt_rotatedCuspCoord (P : LengthIndependentData) (x₀ : ℂ) (τ : ℝ) (y : ℂ) : AnalyticAt ℂ (rotatedCuspCoord P x₀ τ) y := by
  unfold rotatedCuspCoord; exact (analyticAt_expScaledCuspCoord P x₀ y).mul analyticAt_const

lemma CentreHypotheses.analyticAt_cuspMapInverse_rotatedCuspCoord (h : CentreHypotheses P K x₀) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) (τ : ℝ) :
    AnalyticAt ℂ (fun y => cuspMapInverse (P.rampedModulus τ) (rotatedCuspCoord P x₀ τ y)) y :=
  AnalyticAt.comp (g := cuspMapInverse (P.rampedModulus τ)) (f := rotatedCuspCoord P x₀ τ) (analyticAt_cuspMapInverse (h.baseModulus_le_rampedModulus τ).2 (h.isFarFromUnitCircle_rotatedCuspCoord hy τ))
    (analyticAt_rotatedCuspCoord P x₀ τ y)

lemma CentreHypotheses.analyticAt_cuspComplexCoordinate (h : CentreHypotheses P K x₀) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) (τ B : ℝ) :
    AnalyticAt ℂ (cuspComplexCoordinate P x₀ τ B) y := (h.analyticAt_cuspMapInverse_rotatedCuspCoord hy τ).add analyticAt_const

lemma CentreHypotheses.deriv_twistCoordOfLog_mul_deriv_cuspComplexCoordinate (h : CentreHypotheses P K x₀) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) (τ B : ℝ) :
    deriv (twistCoordOfLog (P.rampedModulus τ)) (cuspMapInverse (P.rampedModulus τ) (rotatedCuspCoord P x₀ τ y)) * deriv (cuspComplexCoordinate P x₀ τ B) y =
      (cuspScale P x₀ : ℂ) * rotatedCuspCoord P x₀ τ y := by
  have hl := (h.baseModulus_le_rampedModulus τ).2
  have e1 : deriv (cuspComplexCoordinate P x₀ τ B) y = deriv (fun y => cuspMapInverse (P.rampedModulus τ) (rotatedCuspCoord P x₀ τ y)) y := by
    unfold cuspComplexCoordinate; exact deriv_add_const _
  have e2 : (fun y => twistCoordOfLog (P.rampedModulus τ) (cuspMapInverse (P.rampedModulus τ) (rotatedCuspCoord P x₀ τ y))) =ᶠ[𝓝 y] rotatedCuspCoord P x₀ τ := by
    filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
    exact twistCoordOfLog_cuspMapInverse hl (h.isFarFromUnitCircle_rotatedCuspCoord hy' τ)
  have hg := h.isFarFromUnitCircle_rotatedCuspCoord hy τ
  have hv : DifferentiableAt ℂ (twistCoordOfLog (P.rampedModulus τ)) (cuspMapInverse (P.rampedModulus τ) (rotatedCuspCoord P x₀ τ y)) :=
    (((Fact.out : PunctureEstimatesHold) _ hl).analyticAt_twistCoordOfLog _ (by linarith [norm_cuspMapInverse_lt hl hg])
      (cuspMapInverse_ne_puncturePos hl hg).2).1.differentiableAt
  have hc := deriv_comp (h₂ := twistCoordOfLog (P.rampedModulus τ)) (h := fun y => cuspMapInverse (P.rampedModulus τ) (rotatedCuspCoord P x₀ τ y)) y hv
    (h.analyticAt_cuspMapInverse_rotatedCuspCoord hy τ).differentiableAt
  rw [e1, ← hc]
  change deriv (fun y => twistCoordOfLog (P.rampedModulus τ) (cuspMapInverse (P.rampedModulus τ) (rotatedCuspCoord P x₀ τ y))) y = _
  rw [e2.deriv_eq, (hasDerivAt_rotatedCuspCoord P x₀ τ y).deriv]

lemma CentreHypotheses.deriv_cuspComplexCoordinate_ne_zero (h : CentreHypotheses P K x₀) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) (τ B : ℝ) :
    deriv (cuspComplexCoordinate P x₀ τ B) y ≠ 0 := by
  intro e; have := h.deriv_twistCoordOfLog_mul_deriv_cuspComplexCoordinate hy τ B; rw [e, mul_zero] at this
  exact mul_ne_zero (by exact_mod_cast h.cuspScale_pos.ne') (h.isFarFromUnitCircle_rotatedCuspCoord hy τ).1 this.symm

lemma CentreHypotheses.cuspScale_bound (h : CentreHypotheses P K x₀) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) :
    |2 * logNormSign P x₀ * cuspScale P x₀ * y.re| ≤ (P.constants.lengthOffset + P.cuspDepthOfData x₀) / 200 := by
  have hn : |y.re| ≤ 1 := ((abs_re_le_norm y).trans (mem_ball_zero_iff.mp hy).le)
  have hr := h.cuspScale_pos
  have he : |logNormSign P x₀| = 1 := by rcases h.logNormSign_eq_one_or_neg_one with e | e <;> rw [e] <;> simp
  rw [abs_mul, abs_mul, abs_mul, he, abs_of_pos hr, cuspScale, neckRadiusFactor]
  have := h.standardHypotheses.cuspDepthProperties.cuspDepth_nonneg x₀; have := h.one_le_lengthOffset
  rw [abs_two]; nlinarith [abs_nonneg y.re]

lemma CentreHypotheses.two_mul_le_cuspDepth_cuspChart (h : CentreHypotheses P K x₀) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) :
    2 * K ≤ P.cuspDepthOfData (cuspChart P x₀ y) := by
  rw [h.cuspDepth_cuspChart hy, ← h.two_mul_abs_logNorm_expScaledCuspCoord hy]
  have k := h.le_neg_logNormSign_mul_logNorm hy
  have : -(logNormSign P x₀ * logNorm (expScaledCuspCoord P x₀ y)) ≤ |logNorm (expScaledCuspCoord P x₀ y)| := by
    rcases h.logNormSign_eq_one_or_neg_one with he | he <;> rw [he] <;> simp [le_abs_self, neg_le_abs]
  linarith

lemma CentreHypotheses.density_cuspChart_add_logNorm_deriv_eq (h : CentreHypotheses P K x₀) {b2 : ℝ} (hU : ∀ t τ B, P.InScaleRange t → P.IsOccurringParam τ B → ∀ x ∈ P.densityDomain t, b2 ≤ P.cuspDepthOfData x →
      P.density t τ B x = cuspDensity P.constants (P.rampedModulus τ) t (latticeReduce (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x)))
    (hbK : b2 ≤ 2 * K) {t : ℝ} (ht : P.InScaleRange t) (hts : t * (P.constants.lengthOffset + P.cuspDepthOfData x₀) ≤ 1 / 2)
    {τ B : ℝ} (hD : P.IsOccurringParam τ B) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) :
    P.density t τ B (cuspChart P x₀ y) + 2 * logNorm (deriv (cuspComplexCoordinate P x₀ τ B) y) =
      selfInteractionTerm P.constants.lengthOffset t (P.cuspDepthOfData x₀ - 2 * logNormSign P x₀ * cuspScale P x₀ * y.re) + 2 * Real.log (cuspScale P x₀) := by
  have hl := (h.baseModulus_le_rampedModulus τ).2
  have hg := h.isFarFromUnitCircle_rotatedCuspCoord hy τ
  have hgood : cuspChart P x₀ y ∈ P.densityDomain t := by
    refine ⟨h.cuspChart_mem_offPunctures hy, ?_⟩
    rw [abs_of_nonneg ht.1, h.cuspDepth_cuspChart hy]
    have := h.cuspScale_bound hy; have := abs_le.mp this; have := h.standardHypotheses.cuspDepthProperties.cuspDepth_nonneg x₀; have := h.one_le_lengthOffset
    have : P.constants.lengthOffset + (P.cuspDepthOfData x₀ - 2 * logNormSign P x₀ * cuspScale P x₀ * y.re) ≤ (P.constants.lengthOffset + P.cuspDepthOfData x₀) * (201 / 200) := by
      linarith
    nlinarith [ht.1]
  rw [hU t τ B ht hD _ hgood (hbK.trans (h.two_mul_le_cuspDepth_cuspChart hy)), h.twistedCoordinate_cuspChart hy,
    latticeReduce_of_norm_lt_two (by linarith) (by linarith [norm_cuspMapInverse_lt hl hg]), cuspDensity, twistCoordOfLog_cuspMapInverse hl hg]
  have hlt : P.constants.triangularEndDepthSum .horizontalNeg (conj (rotatedCuspCoord P x₀ τ y)) = P.cuspDepthOfData (cuspChart P x₀ y) := by
    have hn := h.standardHypotheses.cuspDepthProperties.cuspDepth_eq_triangularEndDepthSum_of_near (cuspChart P x₀ y) 0 0
      (by rw [latticePoint_zero_zero, sub_zero]; linarith [h.norm_cuspChart_lt hy])
    rw [latticePoint_zero_zero, sub_zero, h.twistCoordOfLog_cuspChart hy] at hn
    rw [hn, triangularEndDepthSum_horizontalNeg, triangularEndDepthSum_horizontalNeg, logNorm_conj, logNorm_conj]
    have : logNorm (rotatedCuspCoord P x₀ τ y) = logNorm (expScaledCuspCoord P x₀ y) := by
      unfold rotatedCuspCoord logNorm; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [this]
  rw [hlt, h.cuspDepth_cuspChart hy, add_assoc, two_mul_logNorm_div_add_eq_log h.cuspScale_pos hg.1 (h.deriv_twistCoordOfLog_mul_deriv_cuspComplexCoordinate hy τ B)]

end
end MonopoleEquations.CuspCharts
