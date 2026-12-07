import MonopoleEquations.ControlledCharts.MobiusCornerTransition
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerCoordinateChanges
open MonopoleEquations MonopoleEquations.BubbleGluing

def invShiftCoordChange (z : ComplexTwoSpace) : ComplexTwoSpace := (z.1, z.2⁻¹ + 1 / 2)
theorem cornerCoordinates_one_of_isVertical (D : TubeFace) (h : isVertical D = true) : cornerCoordinates D 1 = invShiftCoordChange := by
  funext z; simp [cornerCoordinates, h, invShiftCoordChange]

theorem invShiftCoordChange_holomorphic_and_complexDerivDet (z : ComplexTwoSpace) (h2 : z.2 ≠ 0) :
    IsHolomorphicWithSignAt invShiftCoordChange 1 z ∧ complexDerivDet invShiftCoordChange z = -1 / z.2 ^ 2 := by
  have han : AnalyticAt ℂ invShiftCoordChange z := by
    unfold invShiftCoordChange
    exact analyticAt_fst.prod ((analyticAt_snd.inv h2).add analyticAt_const)
  have hJ : complexDerivDet invShiftCoordChange z = -1 / z.2 ^ 2 := by
    have hd := (hasDerivAt_linearFractional (1 / 2) 1 1 0 z.2 (by simpa using h2)).congr_of_eventuallyEq
      (f₁ := fun t => (invShiftCoordChange (z.1, t)).2) (by
        filter_upwards [eventually_ne_nhds h2] with t ht
        simp only [invShiftCoordChange, one_mul, add_zero]; field_simp; ring)
    rw [complexDerivDet_eq_mul_of_upperRight_zero han.differentiableAt (a := 1) (by simpa [invShiftCoordChange] using hasDerivAt_id' z.1)
      (by simpa [invShiftCoordChange] using hasDerivAt_const z.2 z.1) hd]
    simp only [one_mul, add_zero, mul_zero, zero_sub, mul_one]
  exact ⟨isHolomorphicWithSignAt_one_of_analyticAt han (by rw [hJ]; exact div_ne_zero (by norm_num) (pow_ne_zero 2 h2)), hJ⟩

def invShiftNumerators (z : ComplexTwoSpace) : Fin 5 → ℂ :=
  ![(4*z.1*z.2 + z.2 - 2)*(2*z.1*z.2 + 4*z.1 + z.2 - 2), z.1*((√7 : ℝ) : ℂ)*(z.2 - 2)^2,
    2*(z.2 - 2)*(3*z.1*z.2 + 2*z.1 + z.2 - 2), ((√7 : ℝ) : ℂ)*(z.2 - 2)^2,
    (3*z.2 + 2)*(3*z.1*z.2 + 2*z.1 + 2*z.2 - 4)]
def invShiftDenominator (z : ComplexTwoSpace) : ℂ := 2*(z.2 + 2)*(2*z.1*z.2 + z.2 - 2)*(z.1*z.2 + 2*z.1 + z.2 - 2)

theorem mobiusCornerTransition_invShiftCoordChange (z : ComplexTwoSpace) (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) (h3 : z.2 + 2 ≠ 0) :
    mobiusCornerTransition (invShiftCoordChange z) = (z.1, (2 - z.2) / (z.1 * (2 + z.2))) := by
  have h3' : 2 + z.2 ≠ 0 := by rwa [add_comm]
  simp only [mobiusCornerTransition, invShiftCoordChange]; ext; · rfl
  · simp only; field_simp; ring

theorem potentialDenominator_invShiftCornerImage_eq (z : ComplexTwoSpace) (h1 : z.1 ≠ 0) (h3 : z.2 + 2 ≠ 0) :
    potentialDenominator (z.1, (2 - z.2) / (z.1 * (2 + z.2))) =
      4 * z.1 * (-(z.1*z.2 + 2*z.1 + z.2 - 2) / (z.1 * (2 + z.2))) * (-(2 * z.2) / (2 + z.2)) *
        (-(2*z.1*z.2 + z.2 - 2) / (z.1 * (2 + z.2))) := by
  have h3' : 2 + z.2 ≠ 0 := by rwa [add_comm]
  simp only [potentialDenominator]; field_simp; ring

theorem invShiftNumerators_div_invShiftDenominator_eq (z : ComplexTwoSpace) (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) (h3 : z.2 + 2 ≠ 0) (_hA : 2*z.1*z.2 + z.2 - 2 ≠ 0)
    (_hB : z.1*z.2 + 2*z.1 + z.2 - 2 ≠ 0) (i : Fin 5) :
    invShiftNumerators z i / invShiftDenominator z = logTwoFormCoefficients (mobiusCornerTransition (invShiftCoordChange z)) i *
      (1 / ((invShiftCoordChange z).1 * (invShiftCoordChange z).2 ^ 2) * (-1 / z.2 ^ 2) * (z.1 * z.2) / potentialDenominator (mobiusCornerTransition (invShiftCoordChange z))) := by
  have h3' : 2 + z.2 ≠ 0 := by rwa [add_comm]
  have eJ : 1 / ((invShiftCoordChange z).1 * (invShiftCoordChange z).2 ^ 2) * (-1 / z.2 ^ 2) = -4 / (z.1 * (2 + z.2) ^ 2) := by
    simp only [invShiftCoordChange]; field_simp; ring
  rw [eJ, mobiusCornerTransition_invShiftCoordChange z h1 h2 h3, potentialDenominator_invShiftCornerImage_eq z h1 h3]
  fin_cases i <;> simp only [logTwoFormCoefficients, invShiftNumerators, invShiftDenominator, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    Fin.isValue] <;> field_simp <;> ring

theorem potentialDenominator_invShiftCorner_ne_zero (z : ComplexTwoSpace) (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) (h3 : z.2 + 2 ≠ 0) (hA : 2*z.1*z.2 + z.2 - 2 ≠ 0)
    (hB : z.1*z.2 + 2*z.1 + z.2 - 2 ≠ 0) : potentialDenominator (mobiusCornerTransition (invShiftCoordChange z)) ≠ 0 := by
  have h3' : 2 + z.2 ≠ 0 := by rwa [add_comm]
  rw [mobiusCornerTransition_invShiftCoordChange z h1 h2 h3, potentialDenominator_invShiftCornerImage_eq z h1 h3]
  have h12 : z.1 * (2 + z.2) ≠ 0 := mul_ne_zero h1 h3'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) h1)
    (div_ne_zero (neg_ne_zero.mpr hB) h12)) (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero h2)) h3'))
    (div_ne_zero (neg_ne_zero.mpr hA) h12)

theorem sum_norm_sq_invShiftNumerators_div_zero : ∑ i, ‖invShiftNumerators 0 i / invShiftDenominator 0‖ ^ 2 = 1 := by
  simp [Fin.sum_univ_five, invShiftNumerators, invShiftDenominator, div_pow, mul_pow, abs_of_nonneg]
  norm_num

def invShiftLogPotential (z : ComplexTwoSpace) : ℝ := Real.log (∑ i, ‖invShiftNumerators z i / invShiftDenominator z‖ ^ 2)

theorem contDiff_invShiftNumerators (i : Fin 5) : ContDiff ℂ ∞ (fun z => invShiftNumerators z i) := by
  fin_cases i <;> simp [invShiftNumerators] <;> fun_prop
theorem contDiff_invShiftDenominator : ContDiff ℂ ∞ invShiftDenominator := by unfold invShiftDenominator; fun_prop
theorem invShiftDenominator_zero_ne_zero : invShiftDenominator 0 ≠ 0 := by simp [invShiftDenominator]

theorem invShiftLogPotential_isSmoothNear_zero_and_eq_zero : IsSmoothNear invShiftLogPotential 0 ∧ invShiftLogPotential 0 = 0 := by
  refine ⟨?_, by simp only [invShiftLogPotential, sum_norm_sq_invShiftNumerators_div_zero, Real.log_one]⟩
  have := isSmoothNear_log_sum_norm_sq_div invShiftNumerators invShiftDenominator 0 contDiff_invShiftNumerators contDiff_invShiftDenominator invShiftDenominator_zero_ne_zero (by rw [sum_norm_sq_invShiftNumerators_div_zero]; norm_num)
  simp only [sub_zero] at this
  exact this

theorem endCoordinate_one_of_isVertical (D : TubeFace) (h : isVertical D = true) : endCoordinate D 1 = transitionAtInfinity := by funext w; simp [endCoordinate, h]

theorem deriv_transitionAtInfinity (w : ℂ) (h : 2 * w - 1 ≠ 0) : deriv transitionAtInfinity w = -4 / (2 * w - 1) ^ 2 := by
  have := hasDerivAt_linearFractional 0 2 2 (-1) w (by rw [show (2:ℂ)*w+-1 = 2*w - 1 by ring]; exact h)
  have e : transitionAtInfinity = fun t => (0 * t + 2) / (2 * t + -1) := by funext t; simp [transitionAtInfinity]; ring
  rw [e, this.deriv]; ring

theorem half_lt_norm_inv_add_half_sub_one (z2 : ℂ) (h : ‖z2‖ < 1 / 2) (h2 : z2 ≠ 0) : 1 / 2 < ‖z2⁻¹ + 1 / 2 - 1‖ := by
  have e : z2⁻¹ + 1 / 2 - 1 = z2⁻¹ - 1 / 2 := by ring
  rw [e]
  have h1 : 2 < ‖z2⁻¹‖ := by
    rw [norm_inv]
    have hp : 0 < ‖z2‖ := norm_pos_iff.mpr h2
    rw [lt_inv_comm₀ (by norm_num) hp]; linarith
  have h3 := norm_sub_norm_le z2⁻¹ (1 / 2 : ℂ)
  have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  linarith

theorem eventually_pullbackPotential_cornerChart_vertical_one [Fact LogAbsDetFDerivPullbackProperties] (k : Parameters) (hc : 0 < k.cutoffRadius) (hc' : k.cutoffRadius < 1 / 4) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 →
      IsHolomorphicWithSignAt (tubeChart k .vertical) 1 (cornerCoordinates .vertical 1 z) ∧ IsHolomorphicWithSignAt (cornerCoordinates .vertical 1) 1 z ∧
      volumeFormPullback logVolumeDensity (cornerChart k .vertical 1) z = invShiftLogPotential z + 0 - 2 * logNorm z.1 - 2 * logNorm z.2 ∧
      2 * logNorm (deriv (endCoordinate .vertical 1) (cornerCoordinates .vertical 1 z).2 / endCoordinate .vertical 1 (cornerCoordinates .vertical 1 z).2) =
        0 - 2 * logNorm z.1 - 2 * logNorm z.2 - logAbsDetFDeriv (cornerCoordinates .vertical 1) z + 2 * logNorm (cornerCoordinates .vertical 1 z).1 := by
  have ef : ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), ‖z.2‖ < 1 / 2 := by
    have : ContinuousAt (fun z : ComplexTwoSpace => ‖z.2‖) 0 := continuous_snd.norm.continuousAt
    exact this.eventually (gt_mem_nhds (by simp))
  have e3 := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => z.2 + 2) (by fun_prop) (by simp)
  have eA := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => 2*z.1*z.2 + z.2 - 2) (by fun_prop) (by simp)
  have eB := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => z.1*z.2 + 2*z.1 + z.2 - 2) (by fun_prop) (by simp)
  have eS := eventually_sum_norm_sq_div_ne_zero invShiftNumerators invShiftDenominator contDiff_invShiftNumerators contDiff_invShiftDenominator invShiftDenominator_zero_ne_zero (by rw [sum_norm_sq_invShiftNumerators_div_zero]; norm_num)
  filter_upwards [ef, e3, eA, eB, eS] with z hf h3 hA hB hS hz1 hz2
  have h3' : 2 + z.2 ≠ 0 := by rwa [add_comm]
  have hw : (invShiftCoordChange z).2 ≠ 0 := by
    simp only [invShiftCoordChange]; intro e; rw [add_eq_zero_iff_eq_neg] at e
    have : z.2 = -2 := by rw [← inv_inv z.2, e]; norm_num
    rw [this] at hf; norm_num at hf
  have hfar : 1 / 2 < ‖(invShiftCoordChange z).2 - 1‖ := half_lt_norm_inv_add_half_sub_one z.2 hf hz2
  have heq : verticalTubeChart k =ᶠ[𝓝 (invShiftCoordChange z)] mobiusCornerTransition := by
    have hU : IsOpen {p : ComplexTwoSpace | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 1 / 2 < ‖p.2 - 1‖} :=
      (isOpen_ne_fun continuous_fst continuous_const).inter
        ((isOpen_ne_fun continuous_snd continuous_const).inter (isOpen_lt continuous_const
          ((continuous_snd.sub continuous_const).norm)))
    filter_upwards [hU.mem_nhds ⟨hz1, hw, hfar⟩] with p hp
    exact verticalTubeChart_eq_mobiusCornerTransition k p (cutoffNearOne_eq_zero k hc hc' _ hp.2.2) hp.1 hp.2.1
  have hT := isHolomorphicWithSignAt_mobiusCornerTransition (invShiftCoordChange z) hz1 hw
  have hcm := invShiftCoordChange_holomorphic_and_complexDerivDet z hz2
  have hP := pullbackPotential_comp_eq_log_sum_sub (verticalTubeChart k) mobiusCornerTransition invShiftCoordChange z (fun i => invShiftNumerators z i / invShiftDenominator z) _ _ heq hT.1 hT.2 hcm.1 hcm.2
    (invShiftNumerators_div_invShiftDenominator_eq z hz1 hz2 h3 hA hB) (potentialDenominator_invShiftCorner_ne_zero z hz1 hz2 h3 hA hB) hz1 hz2 hS
  rw [cornerCoordinates_one_of_isVertical _ rfl]
  have hco : cornerChart k .vertical 1 = verticalTubeChart k ∘ invShiftCoordChange := by unfold cornerChart; rw [cornerCoordinates_one_of_isVertical _ rfl]; rfl
  refine ⟨isHolomorphicWithSignAt_one_congr hT.1 heq, hcm.1, ?_, ?_⟩
  · rw [hco, hP.2.2.2]; simp [invShiftLogPotential]
  · rw [hP.2.2.1, endCoordinate_one_of_isVertical _ rfl]
    have h2w : 2 * (invShiftCoordChange z).2 - 1 ≠ 0 := by
      simp only [invShiftCoordChange]; rw [show 2 * (z.2⁻¹ + 1 / 2) - 1 = 2 / z.2 by field_simp; ring]
      exact div_ne_zero two_ne_zero hz2
    have := two_mul_logNorm_eq_of_eq_mul_div (X := deriv transitionAtInfinity (invShiftCoordChange z).2 / transitionAtInfinity (invShiftCoordChange z).2) (x1 := (invShiftCoordChange z).1) (c := 1)
      (Jc := -1 / z.2 ^ 2) ?_ one_ne_zero hz1 hz1 hz2 (div_ne_zero (by norm_num) (pow_ne_zero 2 hz2))
    · rw [this]; simp [logNorm]
    · rw [deriv_transitionAtInfinity _ h2w]; simp only [invShiftCoordChange, transitionAtInfinity]; field_simp; ring

end MonopoleEquations.CornerCoordinateChanges
