import MonopoleEquations.ControlledCharts.CornerCoordinateChangeLogDensity
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerCoordinateChanges
open MonopoleEquations MonopoleEquations.BubbleGluing

def mobiusCoordChange (z : ComplexTwoSpace) : ComplexTwoSpace := (z.1, 2 * z.2 / (2 + z.2))
theorem cornerCoordinates_zero_of_isVertical (D : TubeFace) (h : isVertical D = true) : cornerCoordinates D 0 = mobiusCoordChange := by
  funext z; simp [cornerCoordinates, h, mobiusCoordChange]

def mobiusCornerTransition (p : ComplexTwoSpace) : ComplexTwoSpace := (p.1, (p.2 - 1) / (p.1 * p.2))

theorem verticalTubeChart_eq_mobiusCornerTransition (k : Parameters) (p : ComplexTwoSpace) (h : k.cutoffNearOne p.2 = 0) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) :
    verticalTubeChart k p = mobiusCornerTransition p := by
  simp only [verticalTubeChart, mobiusCornerTransition, h, Complex.ofReal_zero, zero_mul, add_zero, sub_zero]
  ext
  · rfl
  · simp only; field_simp; ring

theorem isHolomorphicWithSignAt_mobiusCornerTransition (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) :
    IsHolomorphicWithSignAt mobiusCornerTransition 1 p ∧ complexDerivDet mobiusCornerTransition p = 1 / (p.1 * p.2 ^ 2) := by
  have han : AnalyticAt ℂ mobiusCornerTransition p := by
    unfold mobiusCornerTransition
    exact analyticAt_fst.prod ((analyticAt_snd.sub analyticAt_const).div (analyticAt_fst.mul analyticAt_snd)
      (mul_ne_zero h1 h2))
  have hJ : complexDerivDet mobiusCornerTransition p = 1 / (p.1 * p.2 ^ 2) := by
    have hd := (hasDerivAt_linearFractional 1 (-1) p.1 0 p.2 (by simpa using mul_ne_zero h1 h2)).congr_of_eventuallyEq
      (f₁ := fun t => (mobiusCornerTransition (p.1, t)).2) (Eventually.of_forall fun t => by simp only [mobiusCornerTransition]; ring)
    rw [complexDerivDet_eq_mul_of_upperRight_zero han.differentiableAt (a := 1) (by simpa [mobiusCornerTransition] using hasDerivAt_id' p.1)
      (by simpa [mobiusCornerTransition] using hasDerivAt_const p.2 p.1) hd]
    field_simp
    ring
  exact ⟨isHolomorphicWithSignAt_one_of_analyticAt han (by rw [hJ]; simp [h1, h2]), hJ⟩

theorem isHolomorphicWithSignAt_mobiusCoordChange (z : ComplexTwoSpace) (h2 : 2 + z.2 ≠ 0) :
    IsHolomorphicWithSignAt mobiusCoordChange 1 z ∧ complexDerivDet mobiusCoordChange z = 4 / (2 + z.2) ^ 2 := by
  have han : AnalyticAt ℂ mobiusCoordChange z := by
    unfold mobiusCoordChange
    exact analyticAt_fst.prod ((analyticAt_const.mul analyticAt_snd).div (analyticAt_const.add analyticAt_snd) h2)
  have hJ : complexDerivDet mobiusCoordChange z = 4 / (2 + z.2) ^ 2 := by
    have hd := (hasDerivAt_linearFractional 2 0 1 2 z.2 (by rw [one_mul, add_comm]; exact h2)).congr_of_eventuallyEq
      (f₁ := fun t => (mobiusCoordChange (z.1, t)).2) (Eventually.of_forall fun t => by simp only [mobiusCoordChange]; ring)
    rw [complexDerivDet_eq_mul_of_upperRight_zero han.differentiableAt (a := 1) (by simpa [mobiusCoordChange] using hasDerivAt_id' z.1)
      (by simpa [mobiusCoordChange] using hasDerivAt_const z.2 z.1) hd]
    have : (1 * z.2 + 2) = 2 + z.2 := by ring
    rw [this]; ring
  exact ⟨isHolomorphicWithSignAt_one_of_analyticAt han (by rw [hJ]; exact div_ne_zero (by norm_num) (pow_ne_zero 2 h2)), hJ⟩

def mobiusCornerNumerator (z : ComplexTwoSpace) : Fin 5 → ℂ :=
  ![-(4*z.1*z.2 - z.2 + 2)*(2*z.1*z.2 + 4*z.1 - z.2 + 2), -z.1*((√7 : ℝ) : ℂ)*(z.2 - 2)^2,
    2*(z.2 - 2)*(3*z.1*z.2 + 2*z.1 - z.2 + 2), -((√7 : ℝ) : ℂ)*(z.2 - 2)^2,
    -(3*z.2 + 2)*(3*z.1*z.2 + 2*z.1 - 2*z.2 + 4)]
def mobiusCornerDenominator (z : ComplexTwoSpace) : ℂ := 2*(z.2 + 2)*(2*z.1*z.2 - z.2 + 2)*(z.1*z.2 + 2*z.1 - z.2 + 2)

theorem mobiusCornerNumerator_div_denominator_eq (z : ComplexTwoSpace) (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) (h3 : z.2 + 2 ≠ 0) (_hA : 2*z.1*z.2 - z.2 + 2 ≠ 0)
    (_hB : z.1*z.2 + 2*z.1 - z.2 + 2 ≠ 0) (i : Fin 5) :
    mobiusCornerNumerator z i / mobiusCornerDenominator z = logTwoFormCoefficients (mobiusCornerTransition (mobiusCoordChange z)) i *
      (1 / ((mobiusCoordChange z).1 * (mobiusCoordChange z).2 ^ 2) * (4 / (2 + z.2) ^ 2) * (z.1 * z.2) / potentialDenominator (mobiusCornerTransition (mobiusCoordChange z))) := by
  have h3' : 2 + z.2 ≠ 0 := by rwa [add_comm]
  have eT : mobiusCornerTransition (mobiusCoordChange z) = (z.1, (z.2 - 2) / (2 * z.1 * z.2)) := by
    simp only [mobiusCornerTransition, mobiusCoordChange]; ext; · rfl
    · simp only; field_simp; ring
  have eJ : 1 / ((mobiusCoordChange z).1 * (mobiusCoordChange z).2 ^ 2) * (4 / (2 + z.2) ^ 2) = 1 / (z.1 * z.2 ^ 2) := by
    simp only [mobiusCoordChange]; field_simp; ring
  have eD : potentialDenominator (z.1, (z.2 - 2) / (2 * z.1 * z.2)) =
      4 * z.1 * (-(2*z.1*z.2 - z.2 + 2) / (2 * z.1 * z.2)) * (-(z.2 + 2) / (2 * z.2)) *
        (-(z.1*z.2 + 2*z.1 - z.2 + 2) / (2 * z.1 * z.2)) := by
    simp only [potentialDenominator]; field_simp; ring
  rw [eJ, eT, eD]
  fin_cases i <;> simp only [logTwoFormCoefficients, mobiusCornerNumerator, mobiusCornerDenominator, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue] <;> field_simp <;> ring

theorem potentialDenominator_mobiusCornerTransition_ne_zero (z : ComplexTwoSpace) (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) (h3 : z.2 + 2 ≠ 0) (hA : 2*z.1*z.2 - z.2 + 2 ≠ 0)
    (hB : z.1*z.2 + 2*z.1 - z.2 + 2 ≠ 0) : potentialDenominator (mobiusCornerTransition (mobiusCoordChange z)) ≠ 0 := by
  have h3' : 2 + z.2 ≠ 0 := by rwa [add_comm]
  have eT : mobiusCornerTransition (mobiusCoordChange z) = (z.1, (z.2 - 2) / (2 * z.1 * z.2)) := by
    simp only [mobiusCornerTransition, mobiusCoordChange]; ext; · rfl
    · simp only; field_simp; ring
  have eD : potentialDenominator (z.1, (z.2 - 2) / (2 * z.1 * z.2)) =
      4 * z.1 * (-(2*z.1*z.2 - z.2 + 2) / (2 * z.1 * z.2)) * (-(z.2 + 2) / (2 * z.2)) *
        (-(z.1*z.2 + 2*z.1 - z.2 + 2) / (2 * z.1 * z.2)) := by
    simp only [potentialDenominator]; field_simp; ring
  rw [eT, eD]
  have h2' : (2 : ℂ) * z.2 ≠ 0 := mul_ne_zero two_ne_zero h2
  have h12 : (2 : ℂ) * z.1 * z.2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h1) h2
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) h1)
    (div_ne_zero (neg_ne_zero.mpr hA) h12)) (div_ne_zero (neg_ne_zero.mpr h3) h2'))
    (div_ne_zero (neg_ne_zero.mpr hB) h12)

theorem sum_norm_sq_mobiusCorner_zero_eq_one : ∑ i, ‖mobiusCornerNumerator 0 i / mobiusCornerDenominator 0‖ ^ 2 = 1 := by
  simp [Fin.sum_univ_five, mobiusCornerNumerator, mobiusCornerDenominator, div_pow, mul_pow, abs_of_nonneg]
  norm_num

def mobiusCornerLogNormSq (z : ComplexTwoSpace) : ℝ := Real.log (∑ i, ‖mobiusCornerNumerator z i / mobiusCornerDenominator z‖ ^ 2)

theorem contDiff_mobiusCornerNumerator (i : Fin 5) : ContDiff ℂ ∞ (fun z => mobiusCornerNumerator z i) := by
  fin_cases i <;> simp [mobiusCornerNumerator] <;> fun_prop
theorem contDiff_mobiusCornerDenominator : ContDiff ℂ ∞ mobiusCornerDenominator := by unfold mobiusCornerDenominator; fun_prop
theorem mobiusCornerDenominator_zero_ne_zero : mobiusCornerDenominator 0 ≠ 0 := by simp [mobiusCornerDenominator]

theorem mobiusCornerLogNormSq_isSmoothNear_zero_and_eq_zero : IsSmoothNear mobiusCornerLogNormSq 0 ∧ mobiusCornerLogNormSq 0 = 0 := by
  refine ⟨?_, by simp only [mobiusCornerLogNormSq, sum_norm_sq_mobiusCorner_zero_eq_one, Real.log_one]⟩
  have := isSmoothNear_log_sum_norm_sq_div mobiusCornerNumerator mobiusCornerDenominator 0 contDiff_mobiusCornerNumerator contDiff_mobiusCornerDenominator mobiusCornerDenominator_zero_ne_zero (by rw [sum_norm_sq_mobiusCorner_zero_eq_one]; norm_num)
  simp only [sub_zero] at this
  exact this

theorem endCoordinate_zero_of_isVertical (D : TubeFace) (h : isVertical D = true) : endCoordinate D 0 = transitionAtZero := by funext w; simp [endCoordinate, h]

theorem deriv_transitionAtZero (w : ℂ) (h : 2 - w ≠ 0) : deriv transitionAtZero w = 4 / (2 - w) ^ 2 := by
  have := hasDerivAt_linearFractional 2 0 (-1) 2 w (by rw [show (-1:ℂ)*w+2 = 2 - w by ring]; exact h)
  have e : transitionAtZero = fun t => (2 * t + 0) / ((-1) * t + 2) := by funext t; simp [transitionAtZero]; ring
  rw [e, this.deriv]; ring

theorem eventually_pullbackPotential_cornerChart_vertical_zero [Fact LogAbsDetFDerivPullbackProperties] (k : Parameters) (hc : 0 < k.cutoffRadius) (hc' : k.cutoffRadius < 1 / 4) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 →
      IsHolomorphicWithSignAt (tubeChart k .vertical) 1 (cornerCoordinates .vertical 0 z) ∧ IsHolomorphicWithSignAt (cornerCoordinates .vertical 0) 1 z ∧
      volumeFormPullback logVolumeDensity (cornerChart k .vertical 0) z = mobiusCornerLogNormSq z + 0 - 2 * logNorm z.1 - 2 * logNorm z.2 ∧
      2 * logNorm (deriv (endCoordinate .vertical 0) (cornerCoordinates .vertical 0 z).2 / endCoordinate .vertical 0 (cornerCoordinates .vertical 0 z).2) =
        0 - 2 * logNorm z.1 - 2 * logNorm z.2 - logAbsDetFDeriv (cornerCoordinates .vertical 0) z + 2 * logNorm (cornerCoordinates .vertical 0 z).1 := by
  have ef : ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), 1 / 2 < ‖(mobiusCoordChange z).2 - 1‖ := by
    apply eventually_lt_norm_sub_one (f := fun z => (mobiusCoordChange z).2)
    · exact (continuousAt_const.mul continuous_snd.continuousAt).div
        (continuousAt_const.add continuous_snd.continuousAt) (by norm_num)
    · simp [mobiusCoordChange]; norm_num
  have e3 := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => z.2 + 2) (by fun_prop) (by simp)
  have eA := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => 2*z.1*z.2 - z.2 + 2) (by fun_prop) (by simp)
  have eB := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => z.1*z.2 + 2*z.1 - z.2 + 2) (by fun_prop) (by simp)
  have eS := eventually_sum_norm_sq_div_ne_zero mobiusCornerNumerator mobiusCornerDenominator contDiff_mobiusCornerNumerator contDiff_mobiusCornerDenominator mobiusCornerDenominator_zero_ne_zero (by rw [sum_norm_sq_mobiusCorner_zero_eq_one]; norm_num)
  filter_upwards [ef, e3, eA, eB, eS] with z hf h3 hA hB hS hz1 hz2
  have h3' : 2 + z.2 ≠ 0 := by rwa [add_comm]
  have hw : (mobiusCoordChange z).2 ≠ 0 := by simp only [mobiusCoordChange]; exact div_ne_zero (mul_ne_zero two_ne_zero hz2) h3'
  have heq : verticalTubeChart k =ᶠ[𝓝 (mobiusCoordChange z)] mobiusCornerTransition := by
    have hU : IsOpen {p : ComplexTwoSpace | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 1 / 2 < ‖p.2 - 1‖} :=
      (isOpen_ne_fun continuous_fst continuous_const).inter
        ((isOpen_ne_fun continuous_snd continuous_const).inter (isOpen_lt continuous_const
          ((continuous_snd.sub continuous_const).norm)))
    filter_upwards [hU.mem_nhds ⟨hz1, hw, hf⟩] with p hp
    exact verticalTubeChart_eq_mobiusCornerTransition k p (cutoffNearOne_eq_zero k hc hc' _ hp.2.2) hp.1 hp.2.1
  have hT := isHolomorphicWithSignAt_mobiusCornerTransition (mobiusCoordChange z) hz1 hw
  have hcm := isHolomorphicWithSignAt_mobiusCoordChange z h3'
  have hP := pullbackPotential_comp_eq_log_sum_sub (verticalTubeChart k) mobiusCornerTransition mobiusCoordChange z (fun i => mobiusCornerNumerator z i / mobiusCornerDenominator z) _ _ heq hT.1 hT.2 hcm.1 hcm.2
    (mobiusCornerNumerator_div_denominator_eq z hz1 hz2 h3 hA hB) (potentialDenominator_mobiusCornerTransition_ne_zero z hz1 hz2 h3 hA hB) hz1 hz2 hS
  rw [cornerCoordinates_zero_of_isVertical _ rfl]
  have hco : cornerChart k .vertical 0 = verticalTubeChart k ∘ mobiusCoordChange := by unfold cornerChart; rw [cornerCoordinates_zero_of_isVertical _ rfl]; rfl
  refine ⟨isHolomorphicWithSignAt_one_congr hT.1 heq, hcm.1, ?_, ?_⟩
  · rw [hco, hP.2.2.2]; simp [mobiusCornerLogNormSq]
  · rw [hP.2.2.1, endCoordinate_zero_of_isVertical _ rfl]
    have h2w : 2 - (mobiusCoordChange z).2 ≠ 0 := by
      simp only [mobiusCoordChange]; rw [sub_ne_zero]; intro e; rw [eq_div_iff h3'] at e
      have : (4:ℂ) = 0 := by linear_combination e
      norm_num at this
    have := two_mul_logNorm_eq_of_eq_mul_div (X := deriv transitionAtZero (mobiusCoordChange z).2 / transitionAtZero (mobiusCoordChange z).2) (x1 := (mobiusCoordChange z).1) (c := 1)
      (Jc := 4 / (2 + z.2) ^ 2) ?_ one_ne_zero hz1 hz1 hz2 (div_ne_zero (by norm_num) (pow_ne_zero 2 h3'))
    · rw [this]; simp [logNorm]
    · rw [deriv_transitionAtZero _ h2w]; simp only [mobiusCoordChange, transitionAtZero]; field_simp; ring

end MonopoleEquations.CornerCoordinateChanges
