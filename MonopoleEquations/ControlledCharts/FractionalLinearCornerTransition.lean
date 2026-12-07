import MonopoleEquations.ControlledCharts.QuadraticCornerTransition
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerCoordinateChanges
open MonopoleEquations MonopoleEquations.BubbleGluing

attribute [local fun_prop] analyticAt_projFst analyticAt_projSnd

def fractionalLinearCoordChange (z : ComplexTwoSpace) : ComplexTwoSpace := (z.1, (2 + z.2) / (2 - z.2))
theorem cornerCoordinates_two_of_not_isVertical (D : TubeFace) (h : isVertical D = false) : cornerCoordinates D 2 = fractionalLinearCoordChange := by
  funext z; simp [cornerCoordinates, h, fractionalLinearCoordChange]

def rationalTransition (p : ComplexTwoSpace) : ComplexTwoSpace := (p.2 * (2 - p.1) / ((2 * p.2 - 1) * p.1 + 2), ((2 * p.2 - 1) * p.1 + 2) / (2 - p.1))

theorem horizontalTubeChart_eq_rationalTransition_of_cutoff_eq_one (k : Parameters) (p : ComplexTwoSpace) (h : k.cutoffNearOne p.2 = 1) (hG : (2 * p.2 - 1) * p.1 + 2 ≠ 0)
    (h2 : 2 - p.1 ≠ 0) : horizontalTubeChart k p = rationalTransition p := by
  have hB : horizontalCoefficient k p.2 = 1 - 2 * p.2 := by simp [horizontalCoefficient, h]
  have hG' : 2 - p.1 * (1 - 2 * p.2) ≠ 0 := by
    rw [show 2 - p.1 * (1 - 2 * p.2) = (2 * p.2 - 1) * p.1 + 2 by ring]; exact hG
  have hz : horizontalZCoord k p = 4 * p.2 * p.1 / ((2 * p.2 - 1) * p.1 + 2) := by
    simp only [horizontalZCoord, hB]; rw [show 2 - p.1 * (1 - 2 * p.2) = (2 * p.2 - 1) * p.1 + 2 by ring]
  have hz2 : 2 - horizontalZCoord k p = 2 * (2 - p.1) / ((2 * p.2 - 1) * p.1 + 2) := by
    rw [hz]; generalize hg : (2 * p.2 - 1) * p.1 + 2 = G at *
    field_simp; subst hg; ring
  simp only [horizontalTubeChart, rationalTransition, h, Complex.ofReal_one, one_mul]
  ext
  · simp only; rw [hz]; generalize hg : (2 * p.2 - 1) * p.1 + 2 = G at *
    field_simp; subst hg; ring
  · simp only; rw [hz2]; generalize hg : (2 * p.2 - 1) * p.1 + 2 = G at *
    field_simp

theorem rationalTransition_isHolomorphic_and_complexDerivDet_eq (p : ComplexTwoSpace) (hG : (2 * p.2 - 1) * p.1 + 2 ≠ 0) (h2 : 2 - p.1 ≠ 0) (hw : p.2 ≠ 0) :
    IsHolomorphicWithSignAt rationalTransition 1 p ∧ complexDerivDet rationalTransition p = -4 * p.2 / ((2 - p.1) * ((2 * p.2 - 1) * p.1 + 2)) := by
  have han : AnalyticAt ℂ rationalTransition p := by
    unfold rationalTransition
    apply AnalyticAt.prod
    · fun_prop (disch := exact hG)
    · fun_prop (disch := exact h2)
  have hJ : complexDerivDet rationalTransition p = -4 * p.2 / ((2 - p.1) * ((2 * p.2 - 1) * p.1 + 2)) := by
    have ha := (hasDerivAt_linearFractional (-p.2) (2 * p.2) (2 * p.2 - 1) 2 p.1 hG).congr_of_eventuallyEq
      (f₁ := fun t => (rationalTransition (t, p.2)).1) (Eventually.of_forall fun t => by simp only [rationalTransition]; ring)
    have hG2 : (2 * p.1) * p.2 + (2 - p.1) ≠ 0 := by
      rw [show (2 * p.1) * p.2 + (2 - p.1) = (2 * p.2 - 1) * p.1 + 2 by ring]; exact hG
    have hb := (hasDerivAt_linearFractional (2 - p.1) 0 (2 * p.1) (2 - p.1) p.2 hG2).congr_of_eventuallyEq
      (f₁ := fun t => (rationalTransition (p.1, t)).1) (Eventually.of_forall fun t => by simp only [rationalTransition]; ring)
    have h2' : (-1) * p.1 + 2 ≠ 0 := by rw [show (-1) * p.1 + 2 = 2 - p.1 by ring]; exact h2
    have hc := (hasDerivAt_linearFractional (2 * p.2 - 1) 2 (-1) 2 p.1 h2').congr_of_eventuallyEq
      (f₁ := fun t => (rationalTransition (t, p.2)).2) (Eventually.of_forall fun t => by simp only [rationalTransition]; ring)
    have h2'' : 0 * p.2 + (2 - p.1) ≠ 0 := by rw [zero_mul, zero_add]; exact h2
    have hd := (hasDerivAt_linearFractional (2 * p.1) (2 - p.1) 0 (2 - p.1) p.2 h2'').congr_of_eventuallyEq
      (f₁ := fun t => (rationalTransition (p.1, t)).2) (Eventually.of_forall fun t => by simp only [rationalTransition]; ring)
    rw [complexDerivDet_eq_of_hasDerivAt han.differentiableAt ha hb hc hd]
    rw [show (2 * p.1) * p.2 + (2 - p.1) = (2 * p.2 - 1) * p.1 + 2 by ring,
      show (-1) * p.1 + 2 = 2 - p.1 by ring, zero_mul, zero_add]
    generalize hg : (2 * p.2 - 1) * p.1 + 2 = G at *
    generalize hh : 2 - p.1 = H at *
    field_simp
    have : p.1 = 2 - H := by rw [← hh]; ring
    subst hg; rw [this]; ring
  refine ⟨isHolomorphicWithSignAt_one_of_analyticAt han ?_, hJ⟩
  rw [hJ]; exact div_ne_zero (mul_ne_zero (by norm_num) hw) (mul_ne_zero h2 hG)

theorem fractionalLinearCoordChange_isHolomorphic_and_complexDerivDet_eq (z : ComplexTwoSpace) (h2 : 2 - z.2 ≠ 0) :
    IsHolomorphicWithSignAt fractionalLinearCoordChange 1 z ∧ complexDerivDet fractionalLinearCoordChange z = 4 / (2 - z.2) ^ 2 := by
  have han : AnalyticAt ℂ fractionalLinearCoordChange z := by
    unfold fractionalLinearCoordChange
    apply analyticAt_fst.prod
    fun_prop (disch := exact h2)
  have h2' : (-1) * z.2 + 2 ≠ 0 := by rw [show (-1) * z.2 + 2 = 2 - z.2 by ring]; exact h2
  have hJ : complexDerivDet fractionalLinearCoordChange z = 4 / (2 - z.2) ^ 2 := by
    have hd := (hasDerivAt_linearFractional 1 2 (-1) 2 z.2 h2').congr_of_eventuallyEq
      (f₁ := fun t => (fractionalLinearCoordChange (z.1, t)).2) (Eventually.of_forall fun t => by simp only [fractionalLinearCoordChange]; ring)
    rw [complexDerivDet_eq_mul_of_upperRight_zero han.differentiableAt (a := 1) (by simpa [fractionalLinearCoordChange] using hasDerivAt_id' z.1)
      (by simpa [fractionalLinearCoordChange] using hasDerivAt_const z.2 z.1) hd]
    rw [show (-1) * z.2 + 2 = 2 - z.2 by ring]; ring
  exact ⟨isHolomorphicWithSignAt_one_of_analyticAt han (by rw [hJ]; exact div_ne_zero (by norm_num) (pow_ne_zero 2 h2)), hJ⟩

def fractionalLinearNumerators (z : ComplexTwoSpace) : Fin 5 → ℂ :=
  ![(z.1*z.2 - 2*z.1 - 6*z.2 - 4)*(z.1*z.2 + 6*z.1 + 2*z.2 - 4),
    ((√7 : ℝ) : ℂ)*(z.1 - 2)*(z.2 + 2)*(3*z.1*z.2 + 2*z.1 - 2*z.2 + 4),
    -8*(z.1 + z.2)*(3*z.1*z.2 + 2*z.1 - 2*z.2 + 4), -((√7 : ℝ) : ℂ)*(3*z.1*z.2 + 2*z.1 - 2*z.2 + 4)^2,
    -(3*z.1 + 2)*(3*z.2 - 2)*(3*z.1*z.2 + 2*z.1 - 2*z.2 + 4)]
def fractionalLinearDenominator (z : ComplexTwoSpace) : ℂ := (z.1 - 2)*(z.1 + 2)*(z.2 - 2)*(z.2 + 2)*(3*z.1*z.2 + 2*z.1 - 2*z.2 + 4)

theorem transitionDenom_comp_fractionalLinearCoordChange_eq (z : ComplexTwoSpace) (h2 : 2 - z.2 ≠ 0) :
    (2 * (fractionalLinearCoordChange z).2 - 1) * (fractionalLinearCoordChange z).1 + 2 = (3*z.1*z.2 + 2*z.1 - 2*z.2 + 4) / (2 - z.2) := by
  simp only [fractionalLinearCoordChange]; field_simp; ring

theorem rationalTransition_fractionalLinearCoordChange_eq (z : ComplexTwoSpace) (hd : z.1 - 2 ≠ 0) (he : z.2 - 2 ≠ 0) (hR : 3*z.1*z.2 + 2*z.1 - 2*z.2 + 4 ≠ 0) :
    rationalTransition (fractionalLinearCoordChange z) = (-(z.1 - 2) * (z.2 + 2) / (3*z.1*z.2 + 2*z.1 - 2*z.2 + 4),
      (3*z.1*z.2 + 2*z.1 - 2*z.2 + 4) / ((z.1 - 2) * (z.2 - 2))) := by
  have h2 : 2 - z.2 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr he
  have h2' : 2 - z.1 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hd
  have hG := transitionDenom_comp_fractionalLinearCoordChange_eq z h2
  simp only [rationalTransition] at hG ⊢
  rw [hG]
  generalize hr : 3*z.1*z.2 + 2*z.1 - 2*z.2 + 4 = R at *
  ext
  · simp only [fractionalLinearCoordChange]; field_simp; ring
  · simp only [fractionalLinearCoordChange]; field_simp; ring

theorem potentialDenominator_comp_fractionalLinear_eq_mul (z : ComplexTwoSpace) (hd : z.1 - 2 ≠ 0) (he : z.2 - 2 ≠ 0) (hR : 3*z.1*z.2 + 2*z.1 - 2*z.2 + 4 ≠ 0) :
    potentialDenominator (-(z.1 - 2) * (z.2 + 2) / (3*z.1*z.2 + 2*z.1 - 2*z.2 + 4),
      (3*z.1*z.2 + 2*z.1 - 2*z.2 + 4) / ((z.1 - 2) * (z.2 - 2))) =
      4 * (-(z.1 - 2) * (z.2 + 2) / (3*z.1*z.2 + 2*z.1 - 2*z.2 + 4)) *
        (2 * z.1 * (z.2 + 2) / ((z.1 - 2) * (z.2 - 2))) * (-2 * z.2 / (z.2 - 2)) *
        ((z.1 + 2) * (z.2 + 2) / ((z.1 - 2) * (z.2 - 2))) := by
  have f1 : (3*z.1*z.2 + 2*z.1 - 2*z.2 + 4) / ((z.1 - 2) * (z.2 - 2)) - 1 =
      2 * z.1 * (z.2 + 2) / ((z.1 - 2) * (z.2 - 2)) := by field_simp; ring
  have f2 : -(z.1 - 2) * (z.2 + 2) / (3*z.1*z.2 + 2*z.1 - 2*z.2 + 4) *
      ((3*z.1*z.2 + 2*z.1 - 2*z.2 + 4) / ((z.1 - 2) * (z.2 - 2))) - 1 = -2 * z.2 / (z.2 - 2) := by
    generalize hr : 3*z.1*z.2 + 2*z.1 - 2*z.2 + 4 = R at *
    field_simp; ring
  have f3 : (1 + -(z.1 - 2) * (z.2 + 2) / (3*z.1*z.2 + 2*z.1 - 2*z.2 + 4)) *
      ((3*z.1*z.2 + 2*z.1 - 2*z.2 + 4) / ((z.1 - 2) * (z.2 - 2))) - 1 =
      (z.1 + 2) * (z.2 + 2) / ((z.1 - 2) * (z.2 - 2)) := by
    generalize hr : 3*z.1*z.2 + 2*z.1 - 2*z.2 + 4 = R at *
    field_simp; subst hr; ring
  simp only [potentialDenominator]; rw [f1, f2, f3]

theorem complexDerivDet_mul_comp_fractionalLinear_eq (z : ComplexTwoSpace) (hd : z.1 - 2 ≠ 0) (he : z.2 - 2 ≠ 0) (hR : 3*z.1*z.2 + 2*z.1 - 2*z.2 + 4 ≠ 0) :
    -4 * (fractionalLinearCoordChange z).2 / ((2 - (fractionalLinearCoordChange z).1) * ((2 * (fractionalLinearCoordChange z).2 - 1) * (fractionalLinearCoordChange z).1 + 2)) * (4 / (2 - z.2) ^ 2) =
      16 * (z.2 + 2) / ((z.1 - 2) * (z.2 - 2) ^ 2 * (3*z.1*z.2 + 2*z.1 - 2*z.2 + 4)) := by
  have h2 : 2 - z.2 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr he
  rw [transitionDenom_comp_fractionalLinearCoordChange_eq z h2]
  generalize hr : 3*z.1*z.2 + 2*z.1 - 2*z.2 + 4 = R at *
  simp only [fractionalLinearCoordChange]
  have h2' : 2 - z.1 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hd
  field_simp; ring

theorem fractionalLinearNumerators_div_denominator_eq (z : ComplexTwoSpace) (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) (hd : z.1 - 2 ≠ 0) (he : z.2 - 2 ≠ 0)
    (hd' : z.1 + 2 ≠ 0) (he' : z.2 + 2 ≠ 0) (hR : 3*z.1*z.2 + 2*z.1 - 2*z.2 + 4 ≠ 0) (i : Fin 5) :
    fractionalLinearNumerators z i / fractionalLinearDenominator z = logTwoFormCoefficients (rationalTransition (fractionalLinearCoordChange z)) i *
      (-4 * (fractionalLinearCoordChange z).2 / ((2 - (fractionalLinearCoordChange z).1) * ((2 * (fractionalLinearCoordChange z).2 - 1) * (fractionalLinearCoordChange z).1 + 2)) * (4 / (2 - z.2) ^ 2) *
        (z.1 * z.2) / potentialDenominator (rationalTransition (fractionalLinearCoordChange z))) := by
  rw [complexDerivDet_mul_comp_fractionalLinear_eq z hd he hR, rationalTransition_fractionalLinearCoordChange_eq z hd he hR, potentialDenominator_comp_fractionalLinear_eq_mul z hd he hR]
  fin_cases i <;> simp only [logTwoFormCoefficients, fractionalLinearNumerators, fractionalLinearDenominator, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    Fin.isValue] <;>
  · generalize hr : 3*z.1*z.2 + 2*z.1 - 2*z.2 + 4 = R at *
    field_simp
    subst hr
    ring

theorem potentialDenominator_rationalTransition_fractionalLinear_ne_zero (z : ComplexTwoSpace) (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) (hd : z.1 - 2 ≠ 0) (he : z.2 - 2 ≠ 0)
    (hd' : z.1 + 2 ≠ 0) (he' : z.2 + 2 ≠ 0) (hR : 3*z.1*z.2 + 2*z.1 - 2*z.2 + 4 ≠ 0) :
    potentialDenominator (rationalTransition (fractionalLinearCoordChange z)) ≠ 0 := by
  rw [rationalTransition_fractionalLinearCoordChange_eq z hd he hR, potentialDenominator_comp_fractionalLinear_eq_mul z hd he hR]
  have hde : (z.1 - 2) * (z.2 - 2) ≠ 0 := mul_ne_zero hd he
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0)
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd) he') hR))
    (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1) he') hde))
    (div_ne_zero (mul_ne_zero (by norm_num) h2) he))
    (div_ne_zero (mul_ne_zero hd' he') hde)

theorem sum_norm_sq_fractionalLinearNumerators_div_zero_eq_one : ∑ i, ‖fractionalLinearNumerators 0 i / fractionalLinearDenominator 0‖ ^ 2 = 1 := by
  simp [Fin.sum_univ_five, fractionalLinearNumerators, fractionalLinearDenominator, div_pow, mul_pow, abs_of_nonneg]
  norm_num

def fractionalLinearLogPotential (z : ComplexTwoSpace) : ℝ := Real.log (∑ i, ‖fractionalLinearNumerators z i / fractionalLinearDenominator z‖ ^ 2)

theorem contDiff_fractionalLinearNumerators (i : Fin 5) : ContDiff ℂ ∞ (fun z => fractionalLinearNumerators z i) := by
  fin_cases i <;> simp [fractionalLinearNumerators] <;> fun_prop
theorem contDiff_fractionalLinearDenominator : ContDiff ℂ ∞ fractionalLinearDenominator := by unfold fractionalLinearDenominator; fun_prop
theorem fractionalLinearDenominator_zero_ne_zero : fractionalLinearDenominator 0 ≠ 0 := by simp [fractionalLinearDenominator]

theorem fractionalLinearLogPotential_isSmoothNear_zero_and_eq_zero : IsSmoothNear fractionalLinearLogPotential 0 ∧ fractionalLinearLogPotential 0 = 0 := by
  refine ⟨?_, by simp only [fractionalLinearLogPotential, sum_norm_sq_fractionalLinearNumerators_div_zero_eq_one, Real.log_one]⟩
  have := isSmoothNear_log_sum_norm_sq_div fractionalLinearNumerators fractionalLinearDenominator 0 contDiff_fractionalLinearNumerators contDiff_fractionalLinearDenominator fractionalLinearDenominator_zero_ne_zero (by rw [sum_norm_sq_fractionalLinearNumerators_div_zero_eq_one]; norm_num)
  simp only [sub_zero] at this
  exact this

theorem endCoordinate_two_eq_localCoordAtOne_of_not_isVertical (D : TubeFace) (h : isVertical D = false) : endCoordinate D 2 = localCoordAtOne := by funext w; simp [endCoordinate, h]

theorem eventually_horizontal_cornerChart_pullback_eq [Fact LogAbsDetFDerivPullbackProperties] (k : Parameters) (hc : 0 < k.cutoffRadius) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 →
      IsHolomorphicWithSignAt (tubeChart k .horizontal) 1 (cornerCoordinates .horizontal 2 z) ∧ IsHolomorphicWithSignAt (cornerCoordinates .horizontal 2) 1 z ∧
      volumeFormPullback logVolumeDensity (cornerChart k .horizontal 2) z = fractionalLinearLogPotential z + 0 - 2 * logNorm z.1 - 2 * logNorm z.2 ∧
      2 * logNorm (deriv (endCoordinate .horizontal 2) (cornerCoordinates .horizontal 2 z).2 / endCoordinate .horizontal 2 (cornerCoordinates .horizontal 2 z).2) =
        0 - 2 * logNorm z.1 - 2 * logNorm z.2 - logAbsDetFDeriv (cornerCoordinates .horizontal 2) z + 2 * logNorm (cornerCoordinates .horizontal 2 z).1 := by
  have hc2 : ContinuousAt (fun z : ComplexTwoSpace => (fractionalLinearCoordChange z).2) 0 := by
    simp only [fractionalLinearCoordChange]; fun_prop (disch := norm_num)
  have ef := eventually_norm_sub_one_lt hc2 (a := k.cutoffRadius) (by simpa [fractionalLinearCoordChange] using hc)
  have ed := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => z.1 - 2) (by fun_prop) (by simp)
  have ee := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => z.2 - 2) (by fun_prop) (by simp)
  have ed' := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => z.1 + 2) (by fun_prop) (by simp)
  have ee' := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => z.2 + 2) (by fun_prop) (by simp)
  have eR := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => 3*z.1*z.2 + 2*z.1 - 2*z.2 + 4) (by fun_prop) (by simp)
  have eS := eventually_sum_norm_sq_div_ne_zero fractionalLinearNumerators fractionalLinearDenominator contDiff_fractionalLinearNumerators contDiff_fractionalLinearDenominator fractionalLinearDenominator_zero_ne_zero (by rw [sum_norm_sq_fractionalLinearNumerators_div_zero_eq_one]; norm_num)
  filter_upwards [ef, ed, ee, ed', ee', eR, eS] with z hf hd he hd' he' hR hS hz1 hz2
  have h2 : 2 - z.2 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr he
  have h2' : 2 - z.1 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hd
  have hG : (2 * (fractionalLinearCoordChange z).2 - 1) * (fractionalLinearCoordChange z).1 + 2 ≠ 0 := by
    rw [transitionDenom_comp_fractionalLinearCoordChange_eq z h2]; exact div_ne_zero hR h2
  have hw : (fractionalLinearCoordChange z).2 ≠ 0 := by
    simp only [fractionalLinearCoordChange]; exact div_ne_zero (by rwa [add_comm]) h2
  have heq : horizontalTubeChart k =ᶠ[𝓝 (fractionalLinearCoordChange z)] rationalTransition := by
    have hU : IsOpen {p : ComplexTwoSpace | ‖p.2 - 1‖ < k.cutoffRadius ∧ (2 * p.2 - 1) * p.1 + 2 ≠ 0 ∧ 2 - p.1 ≠ 0} :=
      (isOpen_lt ((continuous_snd.sub continuous_const).norm) continuous_const).inter
        ((isOpen_ne_fun (by fun_prop) continuous_const).inter (isOpen_ne_fun (by fun_prop) continuous_const))
    filter_upwards [hU.mem_nhds ⟨hf, hG, h2'⟩] with p hp
    exact horizontalTubeChart_eq_rationalTransition_of_cutoff_eq_one k p (cutoffNearOne_eq_one k hc _ hp.1) hp.2.1 hp.2.2
  have hT := rationalTransition_isHolomorphic_and_complexDerivDet_eq (fractionalLinearCoordChange z) hG h2' hw
  have hcm := fractionalLinearCoordChange_isHolomorphic_and_complexDerivDet_eq z h2
  have hP := pullbackPotential_comp_eq_log_sum_sub (horizontalTubeChart k) rationalTransition fractionalLinearCoordChange z (fun i => fractionalLinearNumerators z i / fractionalLinearDenominator z) _ _ heq hT.1 hT.2 hcm.1 hcm.2
    (fractionalLinearNumerators_div_denominator_eq z hz1 hz2 hd he hd' he' hR) (potentialDenominator_rationalTransition_fractionalLinear_ne_zero z hz1 hz2 hd he hd' he' hR) hz1 hz2 hS
  rw [cornerCoordinates_two_of_not_isVertical _ rfl]
  have hco : cornerChart k .horizontal 2 = horizontalTubeChart k ∘ fractionalLinearCoordChange := by unfold cornerChart; rw [cornerCoordinates_two_of_not_isVertical _ rfl]; rfl
  refine ⟨isHolomorphicWithSignAt_one_congr hT.1 heq, hcm.1, ?_, ?_⟩
  · rw [hco, hP.2.2.2]; simp [fractionalLinearLogPotential]
  · rw [hP.2.2.1, endCoordinate_two_eq_localCoordAtOne_of_not_isVertical _ rfl]
    have hw1 : (fractionalLinearCoordChange z).2 + 1 ≠ 0 := by
      simp only [fractionalLinearCoordChange]; rw [show (2 + z.2) / (2 - z.2) + 1 = 4 / (2 - z.2) by field_simp; ring]
      exact div_ne_zero (by norm_num) h2
    have := two_mul_logNorm_eq_of_eq_mul_div (X := deriv localCoordAtOne (fractionalLinearCoordChange z).2 / localCoordAtOne (fractionalLinearCoordChange z).2) (x1 := (fractionalLinearCoordChange z).1) (c := 1)
      (Jc := 4 / (2 - z.2) ^ 2) ?_ one_ne_zero hz1 hz1 hz2 (div_ne_zero (by norm_num) (pow_ne_zero 2 h2))
    · rw [this]; simp [logNorm]
    · rw [deriv_localCoordAtOne _ hw1]; simp only [fractionalLinearCoordChange, localCoordAtOne]; field_simp; ring_nf; simp [hz2]

end MonopoleEquations.CornerCoordinateChanges
