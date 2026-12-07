import MonopoleEquations.ControlledCharts.CornerCoordinateChangeLogDensity
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerCoordinateChanges
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem analyticAt_projFst (p : ComplexTwoSpace) : AnalyticAt ℂ (fun x : ComplexTwoSpace => x.1) p := analyticAt_fst
theorem analyticAt_projSnd (p : ComplexTwoSpace) : AnalyticAt ℂ (fun x : ComplexTwoSpace => x.2) p := analyticAt_snd
attribute [local fun_prop] analyticAt_projFst analyticAt_projSnd

def quadraticCoordChange (z : ComplexTwoSpace) : ComplexTwoSpace := (z.1 * z.2, (2 - z.2 ^ 2) / (2 + z.2 ^ 2))
theorem cornerCoordinates_two_of_isVertical (D : TubeFace) (h : isVertical D = true) : cornerCoordinates D 2 = quadraticCoordChange := by
  funext z; simp [cornerCoordinates, h, quadraticCoordChange]

def quadraticCornerTransition (p : ComplexTwoSpace) : ComplexTwoSpace := (p.1, -2 * (2 * (1 - p.2) - p.1 * (1 + p.2)) / (p.1 * (4 * p.2 + p.1 * (1 + p.2))))

theorem verticalTubeChart_eq_quadraticCornerTransition_of_cutoff (k : Parameters) (p : ComplexTwoSpace) (h : k.cutoffNearOne p.2 = 1) : verticalTubeChart k p = quadraticCornerTransition p := by
  simp [verticalTubeChart, quadraticCornerTransition, h]

theorem quadraticCornerTransition_holomorphic_and_complexDerivDet (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) (h2 : 4 * p.2 + p.1 * (1 + p.2) ≠ 0) :
    IsHolomorphicWithSignAt quadraticCornerTransition 1 p ∧ complexDerivDet quadraticCornerTransition p = 16 / (p.1 * (4 * p.2 + p.1 * (1 + p.2)) ^ 2) := by
  have han : AnalyticAt ℂ quadraticCornerTransition p := by
    unfold quadraticCornerTransition
    apply analyticAt_fst.prod
    fun_prop (disch := exact mul_ne_zero h1 h2)
  have hD : (4 * p.1 + p.1 ^ 2) * p.2 + p.1 ^ 2 ≠ 0 := by
    rw [show (4 * p.1 + p.1 ^ 2) * p.2 + p.1 ^ 2 = p.1 * (4 * p.2 + p.1 * (1 + p.2)) by ring]
    exact mul_ne_zero h1 h2
  have hJ : complexDerivDet quadraticCornerTransition p = 16 / (p.1 * (4 * p.2 + p.1 * (1 + p.2)) ^ 2) := by
    have hd := (hasDerivAt_linearFractional (4 + 2 * p.1) (2 * p.1 - 4) (4 * p.1 + p.1 ^ 2) (p.1 ^ 2) p.2 hD).congr_of_eventuallyEq
      (f₁ := fun t => (quadraticCornerTransition (p.1, t)).2) (Eventually.of_forall fun t => by simp only [quadraticCornerTransition]; ring)
    rw [complexDerivDet_eq_mul_of_upperRight_zero han.differentiableAt (a := 1) (by simpa [quadraticCornerTransition] using hasDerivAt_id' p.1)
      (by simpa [quadraticCornerTransition] using hasDerivAt_const p.2 p.1) hd]
    rw [one_mul, div_eq_div_iff (pow_ne_zero 2 hD) (mul_ne_zero h1 (pow_ne_zero 2 h2))]
    ring
  exact ⟨isHolomorphicWithSignAt_one_of_analyticAt han (by rw [hJ]; exact div_ne_zero (by norm_num) (mul_ne_zero h1 (pow_ne_zero 2 h2))), hJ⟩

theorem quadraticCoordChange_holomorphic_and_complexDerivDet (z : ComplexTwoSpace) (h2 : 2 + z.2 ^ 2 ≠ 0) (hz : z.2 ≠ 0) :
    IsHolomorphicWithSignAt quadraticCoordChange 1 z ∧ complexDerivDet quadraticCoordChange z = z.2 * (-8 * z.2 / (2 + z.2 ^ 2) ^ 2) := by
  have han : AnalyticAt ℂ quadraticCoordChange z := by
    unfold quadraticCoordChange
    apply (analyticAt_fst.mul analyticAt_snd).prod
    fun_prop (disch := exact h2)
  have hJ : complexDerivDet quadraticCoordChange z = z.2 * (-8 * z.2 / (2 + z.2 ^ 2) ^ 2) := by
    have hd0 := ((hasDerivAt_pow 2 z.2).const_sub 2).div ((hasDerivAt_pow 2 z.2).const_add 2) h2
    have hd : HasDerivAt (fun t => (quadraticCoordChange (z.1, t)).2) (-8 * z.2 / (2 + z.2 ^ 2) ^ 2) z.2 := by
      refine hd0.congr_deriv ?_
      rw [div_eq_div_iff (pow_ne_zero 2 h2) (pow_ne_zero 2 h2)]; push_cast; ring
    have ha : HasDerivAt (fun t => (quadraticCoordChange (t, z.2)).1) z.2 z.1 := by
      simpa [quadraticCoordChange] using (hasDerivAt_id' z.1).mul_const z.2
    have hc : HasDerivAt (fun t => (quadraticCoordChange (t, z.2)).2) 0 z.1 := by
      simpa [quadraticCoordChange] using hasDerivAt_const z.1 ((2 - z.2 ^ 2) / (2 + z.2 ^ 2))
    rw [complexDerivDet_eq_mul_of_lowerLeft_zero han.differentiableAt ha hc hd]
  refine ⟨isHolomorphicWithSignAt_one_of_analyticAt han ?_, hJ⟩
  rw [hJ]
  exact mul_ne_zero hz (div_ne_zero (mul_ne_zero (by norm_num) hz) (pow_ne_zero 2 h2))

def quadraticCornerNumerator (z : ComplexTwoSpace) : Fin 5 → ℂ :=
  ![-8*(z.1^2*z.2 - z.1*z.2^2 - z.1 - z.2)*(z.1^2*z.2 - z.1*z.2^2 + z.1 + z.2), 8*z.1*z.2*((√7 : ℝ) : ℂ)*(z.1 - z.2)^2,
    -16*(z.1 - z.2)*(z.1 + z.2), 8*((√7 : ℝ) : ℂ)*(z.1 - z.2)^2, 32]
def quadraticCornerDenominator (z : ComplexTwoSpace) : ℂ :=
  (z.1^2 - z.1*z.2 - 2)*(z.1^2 - z.1*z.2 + 2)*(z.1*z.2 - z.2^2 - 2)*(z.1*z.2 - z.2^2 + 2)

theorem transitionFactor_quadraticCoordChange_eq (z : ComplexTwoSpace) (h2 : 2 + z.2 ^ 2 ≠ 0) :
    4 * (quadraticCoordChange z).2 + (quadraticCoordChange z).1 * (1 + (quadraticCoordChange z).2) = 4 * (z.1*z.2 - z.2^2 + 2) / (2 + z.2 ^ 2) := by
  simp only [quadraticCoordChange]; field_simp; ring

theorem quadraticCornerTransition_quadraticCoordChange (z : ComplexTwoSpace) (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) (h3 : 2 + z.2 ^ 2 ≠ 0) (hQ : z.1*z.2 - z.2^2 + 2 ≠ 0) :
    quadraticCornerTransition (quadraticCoordChange z) = (z.1 * z.2, 2 * (z.1 - z.2) / (z.1 * (z.1*z.2 - z.2^2 + 2))) := by
  have hG := transitionFactor_quadraticCoordChange_eq z h3
  simp only [quadraticCornerTransition] at hG ⊢
  rw [hG]; ext; · rfl
  · simp only [quadraticCoordChange]; field_simp; ring

theorem potentialDenominator_quadraticCornerImage_eq (z : ComplexTwoSpace) (h1 : z.1 ≠ 0) (hQ : z.1*z.2 - z.2^2 + 2 ≠ 0) :
    potentialDenominator (z.1 * z.2, 2 * (z.1 - z.2) / (z.1 * (z.1*z.2 - z.2^2 + 2))) =
      4 * (z.1 * z.2) * (-z.2 * (z.1^2 - z.1*z.2 + 2) / (z.1 * (z.1*z.2 - z.2^2 + 2))) *
        ((z.1*z.2 - z.2^2 - 2) / (z.1*z.2 - z.2^2 + 2)) *
        (z.2 * (z.1^2 - z.1*z.2 - 2) / (z.1 * (z.1*z.2 - z.2^2 + 2))) := by
  have f1 : 2 * (z.1 - z.2) / (z.1 * (z.1*z.2 - z.2^2 + 2)) - 1 =
      -z.2 * (z.1^2 - z.1*z.2 + 2) / (z.1 * (z.1*z.2 - z.2^2 + 2)) := by
    rw [div_sub_one (mul_ne_zero h1 hQ)]; congr 1; ring
  have f2 : z.1 * z.2 * (2 * (z.1 - z.2) / (z.1 * (z.1*z.2 - z.2^2 + 2))) - 1 =
      (z.1*z.2 - z.2^2 - 2) / (z.1*z.2 - z.2^2 + 2) := by
    rw [eq_div_iff hQ]
    generalize hq : z.1*z.2 - z.2^2 + 2 = Q at *
    field_simp; subst hq; ring
  have f3 : (1 + z.1 * z.2) * (2 * (z.1 - z.2) / (z.1 * (z.1*z.2 - z.2^2 + 2))) - 1 =
      z.2 * (z.1^2 - z.1*z.2 - 2) / (z.1 * (z.1*z.2 - z.2^2 + 2)) := by
    generalize hq : z.1*z.2 - z.2^2 + 2 = Q at *
    field_simp; subst hq; ring
  simp only [potentialDenominator]; rw [f1, f2, f3]

theorem complexDerivDet_mul_quadraticCorner_eq (z : ComplexTwoSpace) (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) (h3 : 2 + z.2 ^ 2 ≠ 0) (hQ : z.1*z.2 - z.2^2 + 2 ≠ 0) :
    16 / ((quadraticCoordChange z).1 * (4 * (quadraticCoordChange z).2 + (quadraticCoordChange z).1 * (1 + (quadraticCoordChange z).2)) ^ 2) *
      (z.2 * (-8 * z.2 / (2 + z.2 ^ 2) ^ 2)) = -8 * z.2 / (z.1 * (z.1*z.2 - z.2^2 + 2) ^ 2) := by
  rw [transitionFactor_quadraticCoordChange_eq z h3]; simp only [quadraticCoordChange]; field_simp; ring

theorem quadraticCornerNumerator_div_denominator_eq (z : ComplexTwoSpace) (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) (h3 : 2 + z.2 ^ 2 ≠ 0) (hQ : z.1*z.2 - z.2^2 + 2 ≠ 0)
    (_hP1 : z.1^2 - z.1*z.2 + 2 ≠ 0) (_hne₂ : z.1*z.2 - z.2^2 - 2 ≠ 0) (_hP3 : z.1^2 - z.1*z.2 - 2 ≠ 0)
    (i : Fin 5) :
    quadraticCornerNumerator z i / quadraticCornerDenominator z = logTwoFormCoefficients (quadraticCornerTransition (quadraticCoordChange z)) i *
      (16 / ((quadraticCoordChange z).1 * (4 * (quadraticCoordChange z).2 + (quadraticCoordChange z).1 * (1 + (quadraticCoordChange z).2)) ^ 2) *
        (z.2 * (-8 * z.2 / (2 + z.2 ^ 2) ^ 2)) * (z.1 * z.2) / potentialDenominator (quadraticCornerTransition (quadraticCoordChange z))) := by
  rw [complexDerivDet_mul_quadraticCorner_eq z h1 h2 h3 hQ, quadraticCornerTransition_quadraticCoordChange z h1 h2 h3 hQ, potentialDenominator_quadraticCornerImage_eq z h1 hQ]
  fin_cases i <;> simp only [logTwoFormCoefficients, quadraticCornerNumerator, quadraticCornerDenominator, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    Fin.isValue] <;>
  · generalize hq : z.1*z.2 - z.2^2 + 2 = Q at *
    generalize hp1 : z.1^2 - z.1*z.2 + 2 = P1 at *
    generalize hp2 : z.1*z.2 - z.2^2 - 2 = P₂ at *
    generalize hp3 : z.1^2 - z.1*z.2 - 2 = P3 at *
    field_simp
    subst hq hp1 hp2 hp3
    ring

theorem potentialDenominator_quadraticCorner_ne_zero (z : ComplexTwoSpace) (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) (h3 : 2 + z.2 ^ 2 ≠ 0) (hQ : z.1*z.2 - z.2^2 + 2 ≠ 0)
    (hP1 : z.1^2 - z.1*z.2 + 2 ≠ 0) (hP₂ : z.1*z.2 - z.2^2 - 2 ≠ 0) (hP3 : z.1^2 - z.1*z.2 - 2 ≠ 0) :
    potentialDenominator (quadraticCornerTransition (quadraticCoordChange z)) ≠ 0 := by
  rw [quadraticCornerTransition_quadraticCoordChange z h1 h2 h3 hQ, potentialDenominator_quadraticCornerImage_eq z h1 hQ]
  have h1Q : z.1 * (z.1*z.2 - z.2^2 + 2) ≠ 0 := mul_ne_zero h1 hQ
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (mul_ne_zero h1 h2))
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) hP1) h1Q)) (div_ne_zero hP₂ hQ))
    (div_ne_zero (mul_ne_zero h2 hP3) h1Q)

theorem sum_norm_sq_quadraticCornerNumerator_div_zero : ∑ i, ‖quadraticCornerNumerator 0 i / quadraticCornerDenominator 0‖ ^ 2 = 4 := by
  simp [Fin.sum_univ_five, quadraticCornerNumerator, quadraticCornerDenominator, div_pow, mul_pow, abs_of_nonneg]
  norm_num

def quadraticCornerLogNormSq (z : ComplexTwoSpace) : ℝ := Real.log (∑ i, ‖quadraticCornerNumerator z i / quadraticCornerDenominator z‖ ^ 2) - 2 * logNorm 2

theorem contDiff_quadraticCornerNumerator (i : Fin 5) : ContDiff ℂ ∞ (fun z => quadraticCornerNumerator z i) := by
  fin_cases i <;> simp [quadraticCornerNumerator] <;> fun_prop
theorem contDiff_quadraticCornerDenominator : ContDiff ℂ ∞ quadraticCornerDenominator := by unfold quadraticCornerDenominator; fun_prop
theorem quadraticCornerDenominator_zero_ne_zero : quadraticCornerDenominator 0 ≠ 0 := by simp [quadraticCornerDenominator]

theorem quadraticCornerLogNormSq_isSmoothNear_zero_and_eq_zero : IsSmoothNear quadraticCornerLogNormSq 0 ∧ quadraticCornerLogNormSq 0 = 0 := by
  refine ⟨isSmoothNear_log_sum_norm_sq_div quadraticCornerNumerator quadraticCornerDenominator _ contDiff_quadraticCornerNumerator contDiff_quadraticCornerDenominator quadraticCornerDenominator_zero_ne_zero (by rw [sum_norm_sq_quadraticCornerNumerator_div_zero]; norm_num), ?_⟩
  simp only [quadraticCornerLogNormSq, sum_norm_sq_quadraticCornerNumerator_div_zero, logNorm]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; simp

theorem endCoordinate_two_of_isVertical (D : TubeFace) (h : isVertical D = true) : endCoordinate D 2 = localCoordAtOne := by funext w; simp [endCoordinate, h]

theorem deriv_localCoordAtOne (w : ℂ) (h : w + 1 ≠ 0) : deriv localCoordAtOne w = 4 / (w + 1) ^ 2 := by
  have := hasDerivAt_linearFractional 2 (-2) 1 1 w (by rw [one_mul]; exact h)
  have e : localCoordAtOne = fun t => (2 * t + -2) / (1 * t + 1) := by funext t; simp [localCoordAtOne]; ring
  rw [e, this.deriv]; ring

theorem eventually_pullbackPotential_cornerChart_vertical_two [Fact LogAbsDetFDerivPullbackProperties] (k : Parameters) (hc : 0 < k.cutoffRadius) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 →
      IsHolomorphicWithSignAt (tubeChart k .vertical) 1 (cornerCoordinates .vertical 2 z) ∧ IsHolomorphicWithSignAt (cornerCoordinates .vertical 2) 1 z ∧
      volumeFormPullback logVolumeDensity (cornerChart k .vertical 2) z = quadraticCornerLogNormSq z + 2 * logNorm 2 - 2 * logNorm z.1 - 2 * logNorm z.2 ∧
      2 * logNorm (deriv (endCoordinate .vertical 2) (cornerCoordinates .vertical 2 z).2 / endCoordinate .vertical 2 (cornerCoordinates .vertical 2 z).2) =
        2 * logNorm 2 - 2 * logNorm z.1 - 2 * logNorm z.2 - logAbsDetFDeriv (cornerCoordinates .vertical 2) z + 2 * logNorm (cornerCoordinates .vertical 2 z).1 := by
  have hc2 : ContinuousAt (fun z : ComplexTwoSpace => (quadraticCoordChange z).2) 0 := by
    simp only [quadraticCoordChange]; fun_prop (disch := norm_num)
  have ef := eventually_norm_sub_one_lt hc2 (a := k.cutoffRadius) (by simpa [quadraticCoordChange] using hc)
  have e3 := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => 2 + z.2 ^ 2) (by fun_prop) (by simp)
  have eQ := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => z.1*z.2 - z.2^2 + 2) (by fun_prop) (by simp)
  have e1 := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => z.1^2 - z.1*z.2 + 2) (by fun_prop) (by simp)
  have e2 := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => z.1*z.2 - z.2^2 - 2) (by fun_prop) (by simp)
  have e4 := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => z.1^2 - z.1*z.2 - 2) (by fun_prop) (by simp)
  have eS := eventually_sum_norm_sq_div_ne_zero quadraticCornerNumerator quadraticCornerDenominator contDiff_quadraticCornerNumerator contDiff_quadraticCornerDenominator quadraticCornerDenominator_zero_ne_zero (by rw [sum_norm_sq_quadraticCornerNumerator_div_zero]; norm_num)
  filter_upwards [ef, e3, eQ, e1, e2, e4, eS] with z hf h3 hQ hP1 hP₂ hP3 hS hz1 hz2
  have hx : (quadraticCoordChange z).1 ≠ 0 := mul_ne_zero hz1 hz2
  have hGn : 4 * (quadraticCoordChange z).2 + (quadraticCoordChange z).1 * (1 + (quadraticCoordChange z).2) ≠ 0 := by
    rw [transitionFactor_quadraticCoordChange_eq z h3]; exact div_ne_zero (mul_ne_zero (by norm_num) hQ) h3
  have heq : verticalTubeChart k =ᶠ[𝓝 (quadraticCoordChange z)] quadraticCornerTransition := by
    have hU : IsOpen {p : ComplexTwoSpace | ‖p.2 - 1‖ < k.cutoffRadius} :=
      isOpen_lt ((continuous_snd.sub continuous_const).norm) continuous_const
    filter_upwards [hU.mem_nhds hf] with p hp
    exact verticalTubeChart_eq_quadraticCornerTransition_of_cutoff k p (cutoffNearOne_eq_one k hc _ hp)
  have hT := quadraticCornerTransition_holomorphic_and_complexDerivDet (quadraticCoordChange z) hx hGn
  have hcm := quadraticCoordChange_holomorphic_and_complexDerivDet z h3 hz2
  have hP := pullbackPotential_comp_eq_log_sum_sub (verticalTubeChart k) quadraticCornerTransition quadraticCoordChange z (fun i => quadraticCornerNumerator z i / quadraticCornerDenominator z) _ _ heq hT.1 hT.2 hcm.1 hcm.2
    (quadraticCornerNumerator_div_denominator_eq z hz1 hz2 h3 hQ hP1 hP₂ hP3) (potentialDenominator_quadraticCorner_ne_zero z hz1 hz2 h3 hQ hP1 hP₂ hP3) hz1 hz2 hS
  rw [cornerCoordinates_two_of_isVertical _ rfl]
  have hco : cornerChart k .vertical 2 = verticalTubeChart k ∘ quadraticCoordChange := by unfold cornerChart; rw [cornerCoordinates_two_of_isVertical _ rfl]; rfl
  refine ⟨isHolomorphicWithSignAt_one_congr hT.1 heq, hcm.1, ?_, ?_⟩
  · rw [hco, hP.2.2.2]; simp only [quadraticCornerLogNormSq]; ring
  · rw [hP.2.2.1, endCoordinate_two_of_isVertical _ rfl]
    have hw1 : (quadraticCoordChange z).2 + 1 ≠ 0 := by
      simp only [quadraticCoordChange]; rw [show (2 - z.2 ^ 2) / (2 + z.2 ^ 2) + 1 = 4 / (2 + z.2 ^ 2) by field_simp; ring]
      exact div_ne_zero (by norm_num) h3
    have hJc : z.2 * (-8 * z.2 / (2 + z.2 ^ 2) ^ 2) ≠ 0 :=
      mul_ne_zero hz2 (div_ne_zero (mul_ne_zero (by norm_num) hz2) (pow_ne_zero 2 h3))
    have := two_mul_logNorm_eq_of_eq_mul_div (X := deriv localCoordAtOne (quadraticCoordChange z).2 / localCoordAtOne (quadraticCoordChange z).2) (x1 := (quadraticCoordChange z).1) (c := 2)
      (Jc := z.2 * (-8 * z.2 / (2 + z.2 ^ 2) ^ 2)) ?_ two_ne_zero hx hz1 hz2 hJc
    · rw [this]
    · rw [deriv_localCoordAtOne _ hw1]; simp only [quadraticCoordChange, localCoordAtOne]; field_simp; ring_nf; simp [hz2]

end MonopoleEquations.CornerCoordinateChanges
