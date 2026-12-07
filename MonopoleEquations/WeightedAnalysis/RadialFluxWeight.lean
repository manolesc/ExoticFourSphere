import MonopoleEquations.WeightedAnalysis.CircleFluxEstimates
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.RadialFluxWeightLeftCutoff
open scoped Topology RealInnerProductSpace ContDiff
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex
namespace RadialFluxWeight

def radialFluxWeight (z : ℂ) : ℝ := Real.exp (integralLeftCutoff (Real.log (‖z‖ ^ 2) / 2) / 5)

theorem log_norm_sq_div_two (z : ℂ) : Real.log (‖z‖ ^ 2) / 2 = Real.log ‖z‖ := by
  rw [Real.log_pow]; push_cast; ring

theorem radialFluxWeight_eq_exp (z : ℂ) : radialFluxWeight z = Real.exp (integralLeftCutoff (Real.log ‖z‖) / 5) := by rw [radialFluxWeight, log_norm_sq_div_two]

theorem radialFluxWeight_pos (z : ℂ) : 0 < radialFluxWeight z := Real.exp_pos _

theorem radialFluxWeight_coe_norm (z : ℂ) : radialFluxWeight z = radialFluxWeight (‖z‖ : ℂ) := by simp [radialFluxWeight]

theorem hasFDerivAt_radialFluxWeight {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt radialFluxWeight ((radialFluxWeight z * leftCutoff (Real.log ‖z‖) / 5 / ‖z‖ ^ 2) • innerSL ℝ z) z := by
  have hn : ‖z‖ ^ 2 ≠ 0 := by positivity
  have h1 := ((Real.hasDerivAt_log hn).div_const 2)
  have h2 := (hasDerivAt_integralLeftCutoff (Real.log (‖z‖ ^ 2) / 2)).comp (‖z‖ ^ 2) h1
  have h3 := (h2.div_const 5).exp
  have h4 := h3.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h5 : HasFDerivAt radialFluxWeight _ z := h4
  refine h5.congr_fderiv ?_
  ext v
  simp only [Function.comp, log_norm_sq_div_two, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
    nsmul_eq_mul]
  rw [← radialFluxWeight_eq_exp]
  field_simp
  simp only [Pi.mul_apply, innerSL_apply_apply, Pi.natCast_apply]
  push_cast
  ring

theorem fderiv_radialFluxWeight_apply {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ radialFluxWeight z v = radialFluxWeight z * leftCutoff (Real.log ‖z‖) / 5 / ‖z‖ ^ 2 * ⟪z, v⟫ := by
  rw [(hasFDerivAt_radialFluxWeight hz).fderiv]; simp

theorem fderiv_radialFluxWeight_self {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ radialFluxWeight z z = radialFluxWeight z * leftCutoff (Real.log ‖z‖) / 5 := by
  rw [fderiv_radialFluxWeight_apply hz, real_inner_self_eq_norm_sq]
  have : ‖z‖ ^ 2 ≠ 0 := by positivity
  field_simp

theorem fderiv_radialFluxWeight_I_mul_self {z : ℂ} (hz : z ≠ 0) : fderiv ℝ radialFluxWeight z (Complex.I * z) = 0 := by
  rw [fderiv_radialFluxWeight_apply hz, Complex.inner, mul_assoc, Complex.mul_conj]; simp

theorem contDiffOn_radialFluxWeight : ContDiffOn ℝ ∞ radialFluxWeight originComplement := by
  intro z hz
  have hz' : z ≠ 0 := hz
  apply ContDiffAt.contDiffWithinAt
  unfold radialFluxWeight
  apply ContDiffAt.exp
  apply ContDiffAt.div_const
  apply contDiff_integralLeftCutoff.contDiffAt.comp
  apply ContDiffAt.div_const
  exact ContDiffAt.log (contDiff_norm_sq ℝ).contDiffAt (by positivity)

theorem neg_one_le_log_of_half_le {r : ℝ} (h : 1 / 2 ≤ r) : -1 ≤ Real.log r := by
  have h1 : Real.log (1 / 2) ≤ Real.log r := Real.log_le_log (by norm_num) h
  have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  linarith [Real.log_two_lt_d9]

theorem radialFluxWeight_eq_one_of_half_le {z : ℂ} (h : 1 / 2 ≤ ‖z‖) : radialFluxWeight z = 1 := by
  rw [radialFluxWeight_eq_exp, integralLeftCutoff_eq_zero_of_neg_one_le (neg_one_le_log_of_half_le h)]; simp

theorem fderiv_radialFluxWeight_eq_zero_of_half_le {z : ℂ} (h : 1 / 2 ≤ ‖z‖) : fderiv ℝ radialFluxWeight z = 0 := by
  have hz : z ≠ 0 := by rintro rfl; norm_num at h
  rw [(hasFDerivAt_radialFluxWeight hz).fderiv, leftCutoff_eq_zero_of_neg_one_le (neg_one_le_log_of_half_le h)]; simp

end RadialFluxWeight

namespace RadialFluxWeight

theorem log_one_eighth_lt_neg_two : Real.log (1 / 8 : ℝ) < -2 := by
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [one_div, Real.log_inv, h8]
  linarith [Real.log_two_gt_d9]

theorem neg_three_lt_log_one_eighth : -3 < Real.log (1 / 8 : ℝ) := by
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [one_div, Real.log_inv, h8]
  linarith [Real.log_two_lt_d9]

def fluxWeightDivLengthScale (z : ℂ) : ℝ := radialFluxWeight z * lengthScale z ^ (-(1 / 5) : ℝ)

variable (hG : ScaleFunctionsProperties)
include hG

theorem lengthScale_eq_norm_of_le_half {z : ℂ} (hz : z ∈ originComplement) (h : ‖z‖ ≤ 1 / 2) : lengthScale z = ‖z‖ :=
  ((hG.2.2.2.1 z hz).2.2 h).1

theorem lengthScale_eq_one_of_one_le {z : ℂ} (h : 1 ≤ ‖z‖) : lengthScale z = 1 := ((hG.2.2.1 z).2.2.2.2.2.2 h).1

theorem one_le_fluxWeightDivLengthScale {z : ℂ} (hz : z ∈ originComplement) : 1 ≤ fluxWeightDivLengthScale z := by
  have hz' : z ≠ 0 := hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz'
  rcases le_total ‖z‖ (1 / 2) with h | h
  · rw [fluxWeightDivLengthScale, lengthScale_eq_norm_of_le_half hG hz h, radialFluxWeight_eq_exp, Real.rpow_def_of_pos hr, ← Real.exp_add]
    have hl : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hr.le (by linarith)
    have := le_integralLeftCutoff_of_nonpos hl
    exact Real.one_le_exp (by linarith)
  · rw [fluxWeightDivLengthScale, radialFluxWeight_eq_one_of_half_le h, one_mul]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hG.2.2.1 z).1 (hG.2.2.1 z).2.1 (by norm_num)

theorem fluxWeightDivLengthScale_eq_of_lt_one_eighth {z : ℂ} (hz : z ∈ originComplement) (h : ‖z‖ < 1 / 8) : fluxWeightDivLengthScale z = Real.exp ((integralLeftCutoff (-2) + 2) / 5) := by
  have hz' : z ≠ 0 := hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz'
  have hl : Real.log ‖z‖ ≤ -2 := by
    have := Real.log_lt_log hr h
    linarith [log_one_eighth_lt_neg_two]
  rw [fluxWeightDivLengthScale, lengthScale_eq_norm_of_le_half hG hz (by linarith), radialFluxWeight_eq_exp, Real.rpow_def_of_pos hr, ← Real.exp_add, integralLeftCutoff_eq_add_of_le_neg_two hl]
  congr 1; ring

theorem fluxWeightDivLengthScale_eq_one_of_one_lt_norm {z : ℂ} (h : 1 < ‖z‖) : fluxWeightDivLengthScale z = 1 := by
  rw [fluxWeightDivLengthScale, radialFluxWeight_eq_one_of_half_le (by linarith), lengthScale_eq_one_of_one_le hG h.le, Real.one_rpow, one_mul]

theorem slowWeight_le_five {z : ℂ} (_hz : z ∈ originComplement) (h1 : 1 / 8 ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) : slowWeight z ≤ 5 := by
  have hr : 0 < ‖z‖ := by linarith
  have hl : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hr.le h2
  have hl' : -3 ≤ Real.log ‖z‖ := by
    have := Real.log_le_log (by norm_num) h1
    linarith [neg_three_lt_log_one_eighth]
  have hc := hG.2.1 z
  have hs : √(1 + ‖z‖ ^ 2) ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  unfold slowWeight
  nlinarith [hc.1, hc.2.1]

end RadialFluxWeight

namespace RadialFluxWeight

theorem fluxWeightDivLengthScale_mul_rpow_lengthScale (z : ℂ) (hG : ScaleFunctionsProperties) : fluxWeightDivLengthScale z * lengthScale z ^ (1 / 5 : ℝ) = radialFluxWeight z := by
  have he := (hG.2.2.1 z).1
  rw [fluxWeightDivLengthScale, mul_assoc, ← Real.rpow_add he]; norm_num

theorem isScaledDerivBounded_fluxWeightDivLengthScale (hG : ScaleFunctionsProperties) (hW : WeightClassProperties) (hT : ScaledDerivBoundedCalculus) : IsScaledDerivBounded 0 fluxWeightDivLengthScale := by
  obtain ⟨hc, -, -, -, -, -, -, -, -, hglue, -⟩ := hT ℝ ℝ ℝ
  have hell : IsWeight lengthScale := hG.2.2.2.2.2.1
  have hsm : ContDiffOn ℝ ∞ fluxWeightDivLengthScale originComplement := contDiffOn_radialFluxWeight.mul (hW.2.2.1 lengthScale _ hell).contDiffOn
  refine hglue fluxWeightDivLengthScale 0 {z | z ≠ 0 ∧ ‖z‖ < 1 / 8} {z | 1 < ‖z‖} (fun _ => Real.exp ((integralLeftCutoff (-2) + 2) / 5))
    (fun _ => 1) hsm ?_ ?_ ⟨5, ?_⟩ ?_ ?_ (hc _) (hc _)
  · exact (isOpen_compl_singleton).inter (isOpen_lt continuous_norm continuous_const)
  · exact isOpen_lt continuous_const continuous_norm
  · intro z hz hR
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_lt] at hn
    exact absurd (slowWeight_le_five hG hz (hn.1 hz) hn.2) (not_le.2 hR)
  · intro z hz; exact fluxWeightDivLengthScale_eq_of_lt_one_eighth hG hz.1 hz.2
  · intro z hz; exact fluxWeightDivLengthScale_eq_one_of_one_lt_norm hG hz

theorem isWeight_fluxWeightDivLengthScale (hG : ScaleFunctionsProperties) (hW : WeightClassProperties) (hT : ScaledDerivBoundedCalculus) : IsWeight fluxWeightDivLengthScale := by
  have hell : IsWeight lengthScale := hG.2.2.2.2.2.1
  have ht := isScaledDerivBounded_fluxWeightDivLengthScale hG hW hT
  refine ⟨ht.contDiffOn, fun z hz => lt_of_lt_of_le one_pos (one_le_fluxWeightDivLengthScale hG hz), fun k => ?_⟩
  obtain ⟨C, hC⟩ := ht.scaledJetNormSq_le k
  refine ⟨max C 0, fun z hz => ?_⟩
  have h1 := hC z hz
  rw [mul_zero, Real.rpow_zero, mul_one] at h1
  have h2 := one_le_fluxWeightDivLengthScale hG hz
  have h3 : 1 ≤ fluxWeightDivLengthScale z ^ 2 := by nlinarith
  nlinarith [le_max_left C 0, le_max_right C 0]

theorem isWeight_radialFluxWeight (hG : ScaleFunctionsProperties) (hW : WeightClassProperties) (hT : ScaledDerivBoundedCalculus) : IsWeight radialFluxWeight := by
  have hell : IsWeight lengthScale := hG.2.2.2.2.2.1
  have := hW.2.1 _ _ (isWeight_fluxWeightDivLengthScale hG hW hT) (hW.2.2.1 lengthScale (1 / 5) hell)
  have e : (fun z => fluxWeightDivLengthScale z * lengthScale z ^ (1 / 5 : ℝ)) = radialFluxWeight := funext fun z => fluxWeightDivLengthScale_mul_rpow_lengthScale z hG
  rwa [e] at this

theorem radialFluxWeight_le_exp_mul_rpow (hG : ScaleFunctionsProperties) {z : ℂ} (hz : z ∈ originComplement) : radialFluxWeight z ≤ Real.exp (2 / 5) * doubledLengthScale z ^ (1 / 5 : ℝ) := by
  have hz' : z ≠ 0 := hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz'
  have h2z : (2 * z) ∈ originComplement := mul_ne_zero two_ne_zero hz'
  have hn2 : ‖2 * z‖ = 2 * ‖z‖ := by rw [norm_mul]; norm_num
  rcases le_total ‖z‖ (1 / 2) with h | h
  · have hl : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hr.le (by linarith)
    have hm := (hG.2.2.2.1 (2 * z) h2z).2.1
    rw [hn2, min_eq_left (by linarith)] at hm
    have hm' : ‖z‖ ≤ doubledLengthScale z := by show ‖z‖ ≤ lengthScale (2 * z); linarith
    have h3 : ‖z‖ ^ (1 / 5 : ℝ) ≤ doubledLengthScale z ^ (1 / 5 : ℝ) := Real.rpow_le_rpow hr.le hm' (by norm_num)
    rw [radialFluxWeight_eq_exp]
    calc Real.exp (integralLeftCutoff (Real.log ‖z‖) / 5) ≤ Real.exp (2 / 5) * ‖z‖ ^ (1 / 5 : ℝ) := by
          rw [Real.rpow_def_of_pos hr, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith [integralLeftCutoff_le_add_two hl])
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  · rw [radialFluxWeight_eq_one_of_half_le h, show doubledLengthScale z = lengthScale (2 * z) from rfl, lengthScale_eq_one_of_one_le hG (by rw [hn2]; linarith), Real.one_rpow, mul_one]
    exact Real.one_le_exp (by norm_num)

end RadialFluxWeight

theorem existsRadialFluxWeight_of_weightCalculus [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] : ExistsRadialFluxWeight := by
  have hG : ScaleFunctionsProperties := Fact.out
  have hW : WeightClassProperties := Fact.out
  have hT : ScaledDerivBoundedCalculus := Fact.out
  open RadialFluxWeight in
  refine ⟨radialFluxWeight, isWeight_radialFluxWeight hG hW hT, radialFluxWeight_coe_norm, fun z h => ⟨radialFluxWeight_eq_one_of_half_le h, fderiv_radialFluxWeight_eq_zero_of_half_le h⟩, fun z hz => ?_,
    ⟨Real.exp (2 / 5), fun z hz => radialFluxWeight_le_exp_mul_rpow hG hz⟩⟩
  have hz' : z ≠ 0 := hz
  have hr : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz'
  have hp := RadialFluxWeight.radialFluxWeight_pos z
  have hs := leftCutoff_nonneg (Real.log ‖z‖)
  have hs' := leftCutoff_le_one (Real.log ‖z‖)
  refine ⟨?_, ?_, RadialFluxWeight.fderiv_radialFluxWeight_I_mul_self hz', ?_⟩
  · rw [RadialFluxWeight.fderiv_radialFluxWeight_self hz']; positivity
  · rw [RadialFluxWeight.fderiv_radialFluxWeight_self hz']; nlinarith
  · rw [RadialFluxWeight.fderiv_radialFluxWeight_self hz', RadialFluxWeight.fderiv_radialFluxWeight_self hr, ← RadialFluxWeight.radialFluxWeight_coe_norm]; simp

instance instFactExistsRadialFluxWeight [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] :
    Fact ExistsRadialFluxWeight := ⟨existsRadialFluxWeight_of_weightCalculus⟩

end MonopoleEquations
