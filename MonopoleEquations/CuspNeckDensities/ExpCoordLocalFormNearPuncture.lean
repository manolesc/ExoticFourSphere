import MonopoleEquations.CuspNeckDensities.InitialDensityCuspDepth
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.PotentialSmoothness
noncomputable section
namespace MonopoleEquations.PeriodicInitialDensity

lemma ten_lt_of_baseModulus_half_lt (P : LengthIndependentData) (hP : P.IsAdmissible) {l : ℝ} (hl : P.baseModulus / 2 < l) : 10 < l := by
  have hc := admissibleConstants_of_isAdmissible P hP
  nlinarith [hP.hundred_mul_terminalDepth_add_lengthOffset_le, hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, hc.one_le_lengthOffset]

section
variable [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold]

lemma cuspDepth_eq_zero_and_bounds_of_norm_gt (c : ConstantChoice) (hc : AdmissibleConstants c) {l : ℝ} (hl : 10 < l) {V : ℂ} (hV : ‖V‖ < 1 / 2)
    (hz : Real.exp (-(3 * l / 4)) < ‖localCoordAtOne (exp V)‖) :
    exp V ≠ 1 ∧ V ≠ puncturePos l ∧ V ≠ -puncturePos l ∧ cuspDepth c l V = 0 ∧ -(3 / 2 * l) < logNorm (localCoordAtOne (exp V)) ∧
    ∀ j', |scaleOfModulus c l * c.lengthOffset| < 1 ∧ |scaleOfModulus c l * (c.lengthOffset + c.neighbourDepth .horizontalDeck j' (exp V))| < 1 := by
  have hl4 : (4:ℝ) ≤ l := by linarith
  have hζ0 : localCoordAtOne (exp V) ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith [Real.exp_pos (-(3 * l / 4))]
  have he1 : exp V ≠ 1 := by intro h; apply hζ0; rw [h]; simp [localCoordAtOne]
  have hlg : -(3 * l / 4) < logNorm (localCoordAtOne (exp V)) := by
    have := Real.log_lt_log (Real.exp_pos _) hz
    rw [Real.log_exp] at this; simp only [logNorm]; exact this
  have hpun := (Fact.out : PunctureEstimatesHold) l hl
  have hsmall : Real.exp (-(2 * l)) / 2 < Real.exp (-(3 * l / 4)) := by
    have := Real.exp_le_exp.2 (show -(2 * l) ≤ -(3 * l / 4) by linarith)
    linarith [Real.exp_pos (-(2 * l))]
  have hE : 0 < Real.exp (-(2 * l)) / 2 := by positivity
  refine ⟨he1, ?_, ?_, ?_, by linarith, ?_⟩
  · intro h
    rw [h, hpun.localCoordAtOne_exp_puncturePos.1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE] at hz; linarith
  · intro h
    rw [h, hpun.localCoordAtOne_exp_puncturePos.2, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE] at hz; linarith
  · rw [cuspDepth_eq_of_norm_lt_half hl4 hV]
    show c.triangularEndDepthSum .horizontalNeg (conj (twistCoordinate (((Real.exp (2 * l) : ℝ) : ℂ) * localCoordAtOne (exp V)))) = 0
    apply triangularEndDepthSum_twistCoordinate_eq_zero hc
    apply three_le_norm_exp_two_mul_mul hl (a := 3) (by norm_num) _ le_rfl
    have e1 : Real.exp (-l) * Real.exp (l / 4) = Real.exp (-(3 * l / 4)) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : (3:ℝ) ≤ Real.exp (l / 4) := by linarith [Real.add_one_le_exp (l / 4)]
    nlinarith [Real.exp_pos (-l)]
  · intro j'
    have hD : isVertical TubeFace.horizontalDeck = false := rfl
    have hs1 : (0:ℝ) ≤ c.initialDepth := by linarith [hc.twenty_le_initialDepth]
    apply scaleOfModulus_estimate_of_le_two_mul c hc (by linarith) (neighbourDepth_nonneg hc _ _ _)
    have hre := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm V) hV)
    fin_cases j'
    · show c.neighbourDepth .horizontalDeck 0 (exp V) ≤ 2 * l
      rw [neighbourDepth_zero_of_not_isVertical hD, logNorm_exp]
      exact (smoothRamp_le_abs hs1).trans (by rw [abs_le]; constructor <;> linarith)
    · show c.neighbourDepth .horizontalDeck 1 (exp V) ≤ 2 * l
      rw [neighbourDepth_one_of_not_isVertical hD, logNorm_exp]
      exact (smoothRamp_le_abs hs1).trans (by rw [abs_le]; constructor <;> linarith)
    · show c.neighbourDepth .horizontalDeck 2 (exp V) ≤ 2 * l
      rw [neighbourDepth_two_of_not_isVertical hD]
      exact (smoothRamp_le_max_zero hs1).trans (max_le (by linarith) (by linarith))

end

section
variable [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties]

lemma eventuallyEq_potentialViaExpCoord_of_norm_lt_half (P : LengthIndependentData) (hP : P.IsAdmissible) {q0 : ℝ × ℝ × ℂ} (hq : q0 ∈ admissibleDomain P) {j k : ℤ}
    (hred : latticeReduce q0.1 q0.2.2 = latticeRelativeCoord j k q0) (h1 : ‖latticeRelativeCoord j k q0‖ < 1 / 2)
    (h2 : Real.exp (-(q0.1 / 2)) ≤ ‖localCoordAtOne (exp (latticeRelativeCoord j k q0))‖) :
    ContDiffAt ℝ ∞ (potentialViaExpCoord P.constants j k) q0 ∧ ∀ᶠ q in 𝓝 q0, q ∈ admissibleDomain P ∧ initialDensity P.constants q.1 q.2.1 q.2.2 = potentialViaExpCoord P.constants j k q := by
  have hc := admissibleConstants_of_isAdmissible P hP
  obtain ⟨hl, -, ht⟩ := hq
  have hl10 := ten_lt_of_baseModulus_half_lt P hP hl
  have hl4 : (4:ℝ) ≤ q0.1 := by linarith
  have hz0 : Real.exp (-(3 * q0.1 / 4)) < ‖localCoordAtOne (exp (latticeRelativeCoord j k q0))‖ :=
    lt_of_lt_of_le (Real.exp_lt_exp.2 (by linarith)) h2
  obtain ⟨he1, -, -, hbe, -, hj⟩ := cuspDepth_eq_zero_and_bounds_of_norm_gt P.constants hc hl10 h1 hz0
  have hphi0 : latticeRelativeCoord j k q0 ≠ 0 := by
    intro h; rw [h, Complex.exp_zero] at he1; exact he1 rfl
  have he : exp (latticeRelativeCoord j k q0) + 1 ≠ 0 := (exp_ne_one_and_add_one_ne_zero_of_norm_lt (by linarith) hphi0).2.1
  have ht0 : |q0.2.1| * P.constants.lengthOffset < 1 := by
    rw [eq_latticeRelativeCoord_add_latticePoint j k q0, cuspDepth_add_latticePoint _ hl4, hbe, add_zero] at ht; exact ht
  refine ⟨contDiffAt_potentialViaExpCoord hc (Fact.out : ProfileFunctionProperties) j k (by linarith) he1 hj, ?_⟩
  have cφ : ContinuousAt (latticeRelativeCoord j k) q0 := (continuous_latticeRelativeCoord j k).continuousAt
  have ev1 : ∀ᶠ q in 𝓝 q0, ‖latticeRelativeCoord j k q‖ < 1 / 2 :=
    cφ.norm.eventually_lt continuousAt_const h1
  have cζ : ContinuousAt (fun q => ‖localCoordAtOne (exp (latticeRelativeCoord j k q))‖) q0 :=
    ((contDiffAt_localCoordAtOne_exp he).continuousAt.comp cφ).norm
  have cE : ContinuousAt (fun q : ℝ × ℝ × ℂ => Real.exp (-(3 * q.1 / 4))) q0 := by fun_prop
  have ev2 : ∀ᶠ q in 𝓝 q0, Real.exp (-(3 * q.1 / 4)) < ‖localCoordAtOne (exp (latticeRelativeCoord j k q))‖ :=
    cE.eventually_lt cζ hz0
  have ev3 : ∀ᶠ q in 𝓝 q0, P.baseModulus / 2 < q.1 :=
    continuousAt_const.eventually_lt continuousAt_fst hl
  have cT : ContinuousAt (fun q : ℝ × ℝ × ℂ => |q.2.1| * P.constants.lengthOffset) q0 := by fun_prop
  have ev4 : ∀ᶠ q in 𝓝 q0, |q.2.1| * P.constants.lengthOffset < 1 := cT.eventually_lt continuousAt_const ht0
  filter_upwards [ev1, ev2, ev3, ev4] with q a b c d
  have hq10 := ten_lt_of_baseModulus_half_lt P hP c
  have hq4 : (4:ℝ) ≤ q.1 := by linarith
  obtain ⟨hq1, hp1, hp2, hqbe, hqlg, -⟩ := cuspDepth_eq_zero_and_bounds_of_norm_gt P.constants hc hq10 a b
  have hrs : latticeReduce q.1 (latticeRelativeCoord j k q) = latticeRelativeCoord j k q := latticeReduce_eq_self_of_norm_lt hq4 (by linarith)
  refine ⟨⟨c, ?_, ?_⟩, ?_⟩
  · rw [eq_latticeRelativeCoord_add_latticePoint j k q, add_latticePoint_mem_offPunctures_iff hq4]
    simp only [offPunctures, Set.mem_setOf_eq, hrs]
    exact ⟨hp1, hp2⟩
  · rw [eq_latticeRelativeCoord_add_latticePoint j k q, cuspDepth_add_latticePoint _ hq4, hqbe, add_zero]; exact d
  · have hre : |(latticeRelativeCoord j k q).re| < 3 / 4 * q.1 := by
      have := lt_of_le_of_lt (Complex.abs_re_le_norm _) a; linarith
    rw [eq_latticeRelativeCoord_add_latticePoint j k q, initialDensity_add_latticePoint_of_four_le hq4, initialDensity_eq_basePotential_horizontalDeck P hP q.1 q.2.1 c (latticeRelativeCoord j k q) hre hq1 hqlg]
    rfl

end
end MonopoleEquations.PeriodicInitialDensity
