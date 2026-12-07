import MonopoleEquations.CuspNeckDensities.CuspMapInverse
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma invLinearFractional_twistCoordinate {η : ℂ} (h : 2 * η + 1 ≠ 0) : invLinearFractional (twistCoordinate η) = η := by
  unfold invLinearFractional twistCoordinate
  have h1 : (1 : ℂ) - (2 * η - 1) / (2 * η + 1) = 2 / (2 * η + 1) := by field_simp; ring
  have h2 : (1 : ℂ) + (2 * η - 1) / (2 * η + 1) = 4 * η / (2 * η + 1) := by field_simp; ring
  rw [h1, h2, show (2:ℂ) * (2 / (2 * η + 1)) = 4 / (2 * η + 1) by ring, div_div_div_cancel_right₀ h]
  ring

lemma two_hundred_le_exp_thirty : 200 ≤ Real.exp 30 := by
  have := Real.quadratic_le_exp_of_nonneg (x := 30) (by norm_num); linarith

lemma norm_le_of_logNorm_le {z : ℂ} (hz : z ≠ 0) (h : logNorm z ≤ -30) : ‖z‖ ≤ 1 / 200 := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have : ‖z‖ = Real.exp (logNorm z) := (Real.exp_log hp).symm
  rw [this]
  calc Real.exp (logNorm z) ≤ Real.exp (-30) := Real.exp_le_exp.mpr h
    _ = (Real.exp 30)⁻¹ := Real.exp_neg 30
    _ ≤ 1 / 200 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) two_hundred_le_exp_thirty

lemma le_norm_of_le_logNorm {z : ℂ} (hz : z ≠ 0) (h : 30 ≤ logNorm z) : 200 ≤ ‖z‖ := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have : ‖z‖ = Real.exp (logNorm z) := (Real.exp_log hp).symm
  rw [this]; exact two_hundred_le_exp_thirty.trans (Real.exp_le_exp.mpr h)

lemma logNorm_mul_exp {v : ℂ} (hv : v ≠ 0) (r : ℝ) (ξ : ℂ) : logNorm (v * exp ((r : ℂ) * ξ)) = logNorm v + r * ξ.re := by
  unfold logNorm
  rw [norm_mul, Complex.norm_exp, Real.log_mul (norm_ne_zero_iff.mpr hv) (Real.exp_pos _).ne', Real.log_exp]
  simp

def neckRadiusFactor : ℝ := 1 / 400

section
variable (P : LengthIndependentData)
def cuspMapCentre (x₀ : ℂ) : ℂ := twistCoordOfLog P.baseModulus x₀
def cuspScale (x₀ : ℂ) : ℝ := neckRadiusFactor * (P.constants.lengthOffset + P.cuspDepthOfData x₀)
def logNormSign (x₀ : ℂ) : ℝ := if logNorm (cuspMapCentre P x₀) < 0 then 1 else -1
def expScaledCuspCoord (x₀ ξ : ℂ) : ℂ := cuspMapCentre P x₀ * exp ((cuspScale P x₀ : ℂ) * ξ)
def cuspChart (x₀ ξ : ℂ) : ℂ := cuspMapInverse P.baseModulus (expScaledCuspCoord P x₀ ξ)

structure CentreHypotheses (K : ℝ) (x₀ : ℂ) : Prop where
  standardHypotheses : P.StandardHypotheses
  mem_offPunctures : x₀ ∈ offPunctures P.baseModulus
  norm_lt_one : ‖x₀‖ < 1
  four_mul_add_le_cuspDepth : 4 * (K + P.constants.lengthOffset) + 4 ≤ P.cuspDepthOfData x₀
  initialDepth_add_ten_le : P.constants.initialDepth + 10 ≤ K

variable {P} {K : ℝ} {x₀ : ℂ}

lemma le_baseModulus_of_isAdmissible (h : P.IsAdmissible) : 2300 ≤ P.baseModulus := by
  have := h.twenty_le_initialDepth; have := h.one_le_lengthOffset; have := h.initialDepth_add_two_le_terminalDepth; have := h.hundred_mul_terminalDepth_add_lengthOffset_le; linarith

lemma CentreHypotheses.ten_lt_baseModulus (h : CentreHypotheses P K x₀) : 10 < P.baseModulus := by have := le_baseModulus_of_isAdmissible h.standardHypotheses.isAdmissible; linarith
lemma CentreHypotheses.one_le_lengthOffset (h : CentreHypotheses P K x₀) : 1 ≤ P.constants.lengthOffset := h.standardHypotheses.isAdmissible.one_le_lengthOffset
lemma CentreHypotheses.twenty_le_initialDepth (h : CentreHypotheses P K x₀) : 20 ≤ P.constants.initialDepth := h.standardHypotheses.isAdmissible.twenty_le_initialDepth
lemma CentreHypotheses.thirty_le (h : CentreHypotheses P K x₀) : 30 ≤ K := by have := h.twenty_le_initialDepth; have := h.initialDepth_add_ten_le; linarith

variable [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold]

lemma CentreHypotheses.latticeReduce_eq (h : CentreHypotheses P K x₀) : latticeReduce P.baseModulus x₀ = x₀ := latticeReduce_of_norm_lt_two (by linarith [h.ten_lt_baseModulus]) (by linarith [h.norm_lt_one])

lemma CentreHypotheses.cuspDepth_eq_two_mul_abs_logNorm (h : CentreHypotheses P K x₀) : P.cuspDepthOfData x₀ = 2 * |logNorm (cuspMapCentre P x₀)| := by
  have hd := h.standardHypotheses.cuspDepthProperties.cuspDepth_le_two_mul_abs_logNorm x₀ (by rw [h.latticeReduce_eq]; exact h.norm_lt_one)
  rw [h.latticeReduce_eq] at hd
  exact hd.2 (Or.inr (by have := h.four_mul_add_le_cuspDepth; have := h.one_le_lengthOffset; have := h.initialDepth_add_ten_le; have := h.twenty_le_initialDepth; linarith))

lemma CentreHypotheses.le_abs_logNorm_cuspMapCentre (h : CentreHypotheses P K x₀) : 2 * (K + P.constants.lengthOffset) + 2 ≤ |logNorm (cuspMapCentre P x₀)| := by
  have := h.cuspDepth_eq_two_mul_abs_logNorm; have := h.four_mul_add_le_cuspDepth; linarith

lemma CentreHypotheses.cuspMapCentre_ne_zero (h : CentreHypotheses P K x₀) : cuspMapCentre P x₀ ≠ 0 := by
  intro e; have := h.le_abs_logNorm_cuspMapCentre; rw [e] at this; simp [logNorm] at this
  have := h.thirty_le; have := h.one_le_lengthOffset; linarith

lemma CentreHypotheses.cuspScale_eq (h : CentreHypotheses P K x₀) : cuspScale P x₀ = (P.constants.lengthOffset + 2 * |logNorm (cuspMapCentre P x₀)|) / 400 := by
  rw [cuspScale, h.cuspDepth_eq_two_mul_abs_logNorm, neckRadiusFactor]; ring

lemma CentreHypotheses.cuspScale_pos (h : CentreHypotheses P K x₀) : 0 < cuspScale P x₀ := by
  rw [h.cuspScale_eq]; have := h.one_le_lengthOffset; positivity

lemma CentreHypotheses.logNorm_expScaledCuspCoord (h : CentreHypotheses P K x₀) (ξ : ℂ) : logNorm (expScaledCuspCoord P x₀ ξ) = logNorm (cuspMapCentre P x₀) + cuspScale P x₀ * ξ.re :=
  logNorm_mul_exp h.cuspMapCentre_ne_zero _ ξ

lemma CentreHypotheses.abs_logNorm_cuspMapCentre_eq (h : CentreHypotheses P K x₀) : |logNorm (cuspMapCentre P x₀)| = -(logNormSign P x₀ * logNorm (cuspMapCentre P x₀)) := by
  unfold logNormSign; split_ifs with hl
  · rw [abs_of_neg hl]; ring
  · rw [abs_of_nonneg (not_lt.mp hl)]; ring

lemma CentreHypotheses.logNormSign_eq_one_or_neg_one (h : CentreHypotheses P K x₀) : logNormSign P x₀ = 1 ∨ logNormSign P x₀ = -1 := by
  unfold logNormSign; split_ifs <;> simp

lemma CentreHypotheses.le_neg_logNormSign_mul_logNorm (h : CentreHypotheses P K x₀) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : K ≤ -(logNormSign P x₀ * logNorm (expScaledCuspCoord P x₀ ξ)) := by
  have hn : ‖ξ‖ < 1 := by simpa using hξ
  have hre : |ξ.re| < 1 := (abs_re_le_norm ξ).trans_lt hn
  have hr := h.cuspScale_pos
  have hb : |cuspScale P x₀ * ξ.re| ≤ cuspScale P x₀ := by
    rw [abs_mul, abs_of_pos hr]; nlinarith [abs_nonneg ξ.re]
  rw [h.logNorm_expScaledCuspCoord]
  have e := h.abs_logNorm_cuspMapCentre_eq
  have hA := h.le_abs_logNorm_cuspMapCentre; have := h.cuspScale_eq; have := h.one_le_lengthOffset; have := h.thirty_le
  rcases h.logNormSign_eq_one_or_neg_one with he | he <;> rw [he] at e ⊢ <;>
    · have := abs_le.mp hb; nlinarith

lemma CentreHypotheses.two_mul_abs_logNorm_expScaledCuspCoord (h : CentreHypotheses P K x₀) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    2 * |logNorm (expScaledCuspCoord P x₀ ξ)| = P.cuspDepthOfData x₀ - 2 * logNormSign P x₀ * cuspScale P x₀ * ξ.re := by
  have k := h.le_neg_logNormSign_mul_logNorm hξ; have := h.thirty_le
  have e : |logNorm (expScaledCuspCoord P x₀ ξ)| = -(logNormSign P x₀ * logNorm (expScaledCuspCoord P x₀ ξ)) := by
    rcases h.logNormSign_eq_one_or_neg_one with he | he <;> rw [he] at k ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  rw [e, h.logNorm_expScaledCuspCoord, h.cuspDepth_eq_two_mul_abs_logNorm, h.abs_logNorm_cuspMapCentre_eq]; ring

lemma CentreHypotheses.expScaledCuspCoord_ne_zero (h : CentreHypotheses P K x₀) (ξ : ℂ) : expScaledCuspCoord P x₀ ξ ≠ 0 := mul_ne_zero h.cuspMapCentre_ne_zero (Complex.exp_ne_zero _)

lemma CentreHypotheses.norm_expScaledCuspCoord_le_of_sign_eq_one (h : CentreHypotheses P K x₀) (he : logNormSign P x₀ = 1) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    ‖expScaledCuspCoord P x₀ ξ‖ ≤ 1 / 200 := by
  have k := h.le_neg_logNormSign_mul_logNorm hξ; rw [he] at k; exact norm_le_of_logNorm_le (h.expScaledCuspCoord_ne_zero ξ) (by have := h.thirty_le; linarith)

lemma CentreHypotheses.le_norm_expScaledCuspCoord_of_sign_eq_neg_one (h : CentreHypotheses P K x₀) (he : logNormSign P x₀ = -1) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    200 ≤ ‖expScaledCuspCoord P x₀ ξ‖ := by
  have k := h.le_neg_logNormSign_mul_logNorm hξ; rw [he] at k; exact le_norm_of_le_logNorm (h.expScaledCuspCoord_ne_zero ξ) (by have := h.thirty_le; linarith)

lemma CentreHypotheses.isFarFromUnitCircle_mul_exp (h : CentreHypotheses P K x₀) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) (c : ℝ) :
    CuspCharts.IsFarFromUnitCircle (expScaledCuspCoord P x₀ ξ * exp ((c : ℂ) * I)) := by
  have hn : ‖exp ((c : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I c
  refine ⟨mul_ne_zero (h.expScaledCuspCoord_ne_zero ξ) (Complex.exp_ne_zero _), ?_⟩
  rw [norm_mul, hn, mul_one]
  rcases h.logNormSign_eq_one_or_neg_one with he | he
  · left; have := h.norm_expScaledCuspCoord_le_of_sign_eq_one he hξ; linarith
  · right; have := h.le_norm_expScaledCuspCoord_of_sign_eq_neg_one he hξ; linarith

lemma CentreHypotheses.isFarFromUnitCircle_expScaledCuspCoord (h : CentreHypotheses P K x₀) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : CuspCharts.IsFarFromUnitCircle (expScaledCuspCoord P x₀ ξ) := by
  simpa using h.isFarFromUnitCircle_mul_exp hξ 0

end

section
variable {P : LengthIndependentData} {K : ℝ} {x₀ : ℂ} [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold]

lemma CentreHypotheses.twistCoordOfLog_cuspChart (h : CentreHypotheses P K x₀) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : twistCoordOfLog P.baseModulus (cuspChart P x₀ ξ) = expScaledCuspCoord P x₀ ξ :=
  twistCoordOfLog_cuspMapInverse h.ten_lt_baseModulus (h.isFarFromUnitCircle_expScaledCuspCoord hξ)
lemma CentreHypotheses.norm_cuspChart_lt (h : CentreHypotheses P K x₀) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : ‖cuspChart P x₀ ξ‖ < 1 / 400 :=
  norm_cuspMapInverse_lt h.ten_lt_baseModulus (h.isFarFromUnitCircle_expScaledCuspCoord hξ)
lemma CentreHypotheses.cuspChart_mem_offPunctures (h : CentreHypotheses P K x₀) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : cuspChart P x₀ ξ ∈ offPunctures P.baseModulus :=
  cuspMapInverse_mem_offPunctures h.ten_lt_baseModulus (h.isFarFromUnitCircle_expScaledCuspCoord hξ)
lemma CentreHypotheses.latticeReduce_cuspChart (h : CentreHypotheses P K x₀) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : latticeReduce P.baseModulus (cuspChart P x₀ ξ) = cuspChart P x₀ ξ :=
  latticeReduce_of_norm_lt_two (by linarith [h.ten_lt_baseModulus]) (by linarith [h.norm_cuspChart_lt hξ])

lemma CentreHypotheses.cuspDepth_cuspChart (h : CentreHypotheses P K x₀) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    P.cuspDepthOfData (cuspChart P x₀ ξ) = P.cuspDepthOfData x₀ - 2 * logNormSign P x₀ * cuspScale P x₀ * ξ.re := by
  have hd := h.standardHypotheses.cuspDepthProperties.cuspDepth_le_two_mul_abs_logNorm (cuspChart P x₀ ξ) (by rw [h.latticeReduce_cuspChart hξ]; linarith [h.norm_cuspChart_lt hξ])
  rw [h.latticeReduce_cuspChart hξ, h.twistCoordOfLog_cuspChart hξ] at hd
  rw [hd.2 (Or.inl (by
    have k := h.le_neg_logNormSign_mul_logNorm hξ; have := h.initialDepth_add_ten_le; have := h.twenty_le_initialDepth
    have : -(logNormSign P x₀ * logNorm (expScaledCuspCoord P x₀ ξ)) ≤ |logNorm (expScaledCuspCoord P x₀ ξ)| := by
      rcases h.logNormSign_eq_one_or_neg_one with he | he <;> rw [he] <;> simp [le_abs_self, neg_le_abs]
    linarith)), h.two_mul_abs_logNorm_expScaledCuspCoord hξ]

lemma CentreHypotheses.cuspChart_zero (h : CentreHypotheses P K x₀) : cuspChart P x₀ 0 = x₀ := by
  have h2 : 2 * (((Real.exp (2 * P.baseModulus) : ℝ) : ℂ) * localCoordAtOne (exp x₀)) + 1 ≠ 0 := by
    intro e; apply h.cuspMapCentre_ne_zero; unfold cuspMapCentre twistCoordOfLog twistCoordinate; rw [e, div_zero]
  have hv : expScaledCuspCoord P x₀ 0 = cuspMapCentre P x₀ := by simp [expScaledCuspCoord]
  unfold cuspChart cuspMapInverse; rw [hv, cuspMapCentre, twistCoordOfLog, invLinearFractional_twistCoordinate h2, ← mul_assoc, ← ofReal_mul, ← Real.exp_add,
    show -(2 * P.baseModulus) + 2 * P.baseModulus = 0 by ring, Real.exp_zero, ofReal_one, one_mul]
  exact ((Fact.out : TwoArtanhHalfProperties).twoArtanhHalf_localCoord_exp x₀ (by linarith [h.norm_lt_one])).1

lemma analyticAt_expScaledCuspCoord (P : LengthIndependentData) (x₀ ξ : ℂ) : AnalyticAt ℂ (expScaledCuspCoord P x₀) ξ := by
  unfold expScaledCuspCoord; fun_prop

lemma CentreHypotheses.analyticAt_cuspChart (h : CentreHypotheses P K x₀) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : AnalyticAt ℂ (cuspChart P x₀) ξ :=
  AnalyticAt.comp (g := cuspMapInverse P.baseModulus) (f := expScaledCuspCoord P x₀) (analyticAt_cuspMapInverse h.ten_lt_baseModulus (h.isFarFromUnitCircle_expScaledCuspCoord hξ)) (analyticAt_expScaledCuspCoord P x₀ ξ)

lemma CentreHypotheses.isSmoothNear_cuspChart (h : CentreHypotheses P K x₀) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : IsSmoothNear (cuspChart P x₀) ξ := by
  filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
  exact (h.analyticAt_cuspChart hy).contDiffAt.restrict_scalars ℝ

lemma CentreHypotheses.re_cuspChart_pos_or_nonpos (h : CentreHypotheses P K x₀) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    (logNormSign P x₀ = 1 → 0 < (cuspChart P x₀ ξ).re) ∧ (logNormSign P x₀ = -1 → (cuspChart P x₀ ξ).re ≤ 0) := by
  have e := re_cuspMapInverse_pos_iff h.ten_lt_baseModulus (h.isFarFromUnitCircle_expScaledCuspCoord hξ)
  constructor
  · intro he; exact e.mpr (by have := h.norm_expScaledCuspCoord_le_of_sign_eq_one he hξ; linarith)
  · intro he; by_contra hc; replace hc := not_le.mp hc
    have := e.mp hc; have := h.le_norm_expScaledCuspCoord_of_sign_eq_neg_one he hξ; linarith

lemma latticePoint_sub (l : ℝ) (j k j' k' : ℤ) : rectangularLatticePoint l j k - rectangularLatticePoint l j' k' = rectangularLatticePoint l (j - j') (k - k') := by
  simp only [rectangularLatticePoint]; push_cast; ring

lemma CentreHypotheses.exists_finset_card_le_of_cuspChart_eq_add (h : CentreHypotheses P K x₀) (ξ : ℂ) : ∃ T : Finset ℂ, (T.card : ℝ) ≤ 4 * (P.constants.lengthOffset + P.cuspDepthOfData x₀) ∧
    ∀ ξ' ∈ ball (0 : ℂ) 1, (∃ j k, cuspChart P x₀ ξ' = ξ + rectangularLatticePoint P.baseModulus j k) → ξ' ∈ T := by
  have hA := h.one_le_lengthOffset; have hbe : 0 ≤ P.cuspDepthOfData x₀ := h.standardHypotheses.cuspDepthProperties.cuspDepth_nonneg x₀
  by_cases hex : ∃ ξ'' ∈ ball (0 : ℂ) 1, ∃ j k, cuspChart P x₀ ξ'' = ξ + rectangularLatticePoint P.baseModulus j k
  swap
  · refine ⟨∅, by simp; positivity, fun ξ' hξ' hj => (hex ⟨ξ', hξ', hj⟩).elim⟩
  obtain ⟨ξ'', h'', j0, k0, e0⟩ := hex
  have hr := h.cuspScale_pos
  set N : ℤ := ⌈cuspScale P x₀ / π⌉
  refine ⟨(Finset.Icc (-N) N).image (fun n : ℤ => ξ'' + ((2 * π * n / cuspScale P x₀ : ℝ) : ℂ) * I), ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Int.card_Icc]
    have hN : (N : ℝ) ≤ cuspScale P x₀ / π + 1 := (Int.ceil_lt_add_one _).le
    have hN0 : 0 ≤ N := Int.ceil_nonneg (by positivity)
    have e : ((N + 1 - -N).toNat : ℝ) = 2 * N + 1 := by
      rw [show N + 1 - -N = 2 * N + 1 by ring]
      have : (0 : ℤ) ≤ 2 * N + 1 := by omega
      exact_mod_cast Int.toNat_of_nonneg this
    rw [e]
    have hpi : cuspScale P x₀ / π ≤ cuspScale P x₀ := div_le_self hr.le (by linarith [Real.pi_gt_three])
    have := h.cuspScale_eq
    have hrs : cuspScale P x₀ = (P.constants.lengthOffset + P.cuspDepthOfData x₀) / 400 := by rw [cuspScale, neckRadiusFactor]; ring
    nlinarith
  · rintro ξ' hξ' ⟨j, k, e⟩
    have hd : cuspChart P x₀ ξ' - cuspChart P x₀ ξ'' = rectangularLatticePoint P.baseModulus (j - j0) (k - k0) := by
      rw [e, e0, ← latticePoint_sub]; ring
    have hs := eq_zero_of_norm_latticePoint_lt_two (l := P.baseModulus) (j := j - j0) (k := k - k0) (by linarith [h.ten_lt_baseModulus]) (by
      rw [← hd]; have := h.norm_cuspChart_lt hξ'; have := h.norm_cuspChart_lt h''
      calc ‖cuspChart P x₀ ξ' - cuspChart P x₀ ξ''‖ ≤ ‖cuspChart P x₀ ξ'‖ + ‖cuspChart P x₀ ξ''‖ := norm_sub_le _ _
        _ < 2 := by linarith)
    have hpsi : cuspChart P x₀ ξ' = cuspChart P x₀ ξ'' := by
      rw [← sub_eq_zero, hd, hs.1, hs.2, latticePoint_zero_zero]
    have hV : expScaledCuspCoord P x₀ ξ' = expScaledCuspCoord P x₀ ξ'' := by rw [← h.twistCoordOfLog_cuspChart hξ', ← h.twistCoordOfLog_cuspChart h'', hpsi]
    unfold expScaledCuspCoord at hV
    have hE := mul_left_cancel₀ h.cuspMapCentre_ne_zero hV
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE
    have hrc : (cuspScale P x₀ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hξe : ξ' = ξ'' + ((2 * π * n / cuspScale P x₀ : ℝ) : ℂ) * I := by
      apply mul_left_cancel₀ hrc
      rw [hn]; push_cast; field_simp
    rw [Finset.mem_image]
    refine ⟨n, ?_, hξe.symm⟩
    have hdist : ‖ξ' - ξ''‖ < 2 := by
      have := mem_ball_zero_iff.mp hξ'; have := mem_ball_zero_iff.mp h''
      calc ‖ξ' - ξ''‖ ≤ ‖ξ'‖ + ‖ξ''‖ := norm_sub_le _ _
        _ < 2 := by linarith
    rw [hξe, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos hr, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π),
      div_lt_iff₀ hr] at hdist
    have hn' : |(n : ℝ)| < cuspScale P x₀ / π := by
      rw [lt_div_iff₀ Real.pi_pos]; nlinarith [Real.pi_pos]
    have hc : cuspScale P x₀ / π ≤ (N : ℝ) := Int.le_ceil _
    rw [Finset.mem_Icc]
    constructor
    · have : (-(N : ℝ)) < n := by have := neg_abs_le (n : ℝ); linarith
      exact_mod_cast this.le
    · have : (n : ℝ) < N := by have := le_abs_self (n : ℝ); linarith
      exact_mod_cast this.le

end
end MonopoleEquations.CuspCharts
