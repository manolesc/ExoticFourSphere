import MonopoleEquations.CuspNeckDensities.ExponentialNormBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.PotentialSmoothness
noncomputable section
namespace MonopoleEquations.PeriodicInitialDensity

def admissibleDomain (P : LengthIndependentData) : Set (ℝ × ℝ × ℂ) :=
  {q | P.baseModulus / 2 < q.1 ∧ q.2.2 ∈ offPunctures q.1 ∧ |q.2.1| * (P.constants.lengthOffset + cuspDepth P.constants q.1 q.2.2) < 1}

lemma smoothRamp_le_max_zero {a s : ℝ} (ha : 0 ≤ a) : smoothRamp a s ≤ max s 0 := by
  by_cases hs : s ≤ a
  · rw [smoothRamp_of_le hs]; exact le_max_right _ _
  · have h1 := Real.smoothTransition.le_one (s - a)
    have h2 := Real.smoothTransition.nonneg (s - a)
    have : smoothRamp a s ≤ s := by simp only [smoothRamp]; nlinarith
    exact this.trans (le_max_left _ _)

lemma scaleOfModulus_estimate_of_le_two_mul (c : ConstantChoice) (hc : AdmissibleConstants c) {l x : ℝ} (hl : 0 < l) (hx0 : 0 ≤ x) (hx : x ≤ 2 * l) :
    |scaleOfModulus c l * c.lengthOffset| < 1 ∧ |scaleOfModulus c l * (c.lengthOffset + x)| < 1 := by
  have hA := hc.one_le_lengthOffset
  have hM : 0 < 2 * l + 2 * c.lengthOffset := by linarith
  have ht : scaleOfModulus c l = (2 * l + 2 * c.lengthOffset)⁻¹ := rfl
  have hp : 0 < scaleOfModulus c l := by rw [ht]; exact inv_pos.2 hM
  have key : scaleOfModulus c l * (2 * l + 2 * c.lengthOffset) = 1 := by rw [ht]; exact inv_mul_cancel₀ hM.ne'
  constructor
  · rw [abs_of_pos (by positivity)]; nlinarith
  · rw [abs_of_pos (by positivity)]; nlinarith

lemma exp_add_one_ne_zero_of_norm_lt_three [Fact TwoArtanhHalfProperties] {V : ℂ} (h : ‖V‖ < 3) : exp V + 1 ≠ 0 := by
  by_cases h0 : V = 0
  · rw [h0]; norm_num
  · exact (exp_ne_one_and_add_one_ne_zero_of_norm_lt h h0).2.1

section
variable [Fact TwoArtanhHalfProperties]

lemma initialDensity_add_latticePoint_of_four_le {c : ConstantChoice} {l : ℝ} (hl4 : 4 ≤ l) (t : ℝ) (V : ℂ) (j k : ℤ) :
    initialDensity c l t (V + rectangularLatticePoint l j k) = initialDensity c l t V := by
  have hB : OnBubbleSide l (V + rectangularLatticePoint l j k) ↔ OnBubbleSide l V := by simp only [OnBubbleSide, latticeReduce_add_latticePoint hl4]
  by_cases h : OnBubbleSide l V
  · rw [initialDensity_of_onBubbleSide h, initialDensity_of_onBubbleSide (hB.2 h), latticeReduce_add_latticePoint hl4]
  · rw [initialDensity_of_not_onBubbleSide h, initialDensity_of_not_onBubbleSide (fun h' => h (hB.1 h')), latticeReduce_add_latticePoint hl4]

lemma add_latticePoint_mem_offPunctures_iff {l : ℝ} (hl4 : 4 ≤ l) (V : ℂ) (j k : ℤ) : V + rectangularLatticePoint l j k ∈ offPunctures l ↔ V ∈ offPunctures l := by
  simp only [offPunctures, Set.mem_setOf_eq, latticeReduce_add_latticePoint hl4]

lemma cuspDepth_add_latticePoint (c : ConstantChoice) {l : ℝ} (hl4 : 4 ≤ l) (V : ℂ) (j k : ℤ) : cuspDepth c l (V + rectangularLatticePoint l j k) = cuspDepth c l V := by
  simp only [cuspDepth, latticeReduce_add_latticePoint hl4]

lemma eq_latticeRelativeCoord_add_latticePoint (j k : ℤ) (q : ℝ × ℝ × ℂ) : q.2.2 = latticeRelativeCoord j k q + rectangularLatticePoint q.1 j k := by simp [latticeRelativeCoord]

lemma triangularEndDepthSum_twistCoordinate_eq_zero {c : ConstantChoice} (hc : AdmissibleConstants c) {η : ℂ} (h : 3 ≤ ‖η‖) : c.triangularEndDepthSum .horizontalNeg (conj (twistCoordinate η)) = 0 := by
  have hD : isVertical .horizontalNeg = false := rfl
  have := abs_logNorm_twistCoordinate_le_one h
  rw [triangularEndDepthSum_horizontalNeg, neighbourDepth_zero_of_not_isVertical hD, neighbourDepth_one_of_not_isVertical hD, logNorm_conj, smoothRamp_of_le (by linarith [hc.twenty_le_initialDepth, (abs_le.1 this).1]),
    smoothRamp_of_le (by linarith [hc.twenty_le_initialDepth, (abs_le.1 this).2]), add_zero]

lemma cuspDepth_eq_of_norm_lt_half {c : ConstantChoice} {l : ℝ} (hl4 : 4 ≤ l) {V : ℂ} (hV : ‖V‖ < 1 / 2) :
    cuspDepth c l V = c.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog l V)) := by
  have := latticeReduce_eq_self_of_norm_lt hl4 (z := V) (by linarith)
  simp only [cuspDepth, this, hV, if_true]

end

lemma logNorm_ge_of_exp_neg_div_le_norm {z : ℂ} {x : ℝ} (h : Real.exp (-x) / 15 ≤ ‖z‖) : -x - 14 ≤ logNorm z := by
  have hp : 0 < Real.exp (-x) / 15 := by positivity
  have := Real.log_le_log hp h
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at this
  have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 15)
  simp only [logNorm]; linarith

lemma three_le_norm_exp_two_mul_mul {l : ℝ} (hl : 10 < l) {z : ℂ} {a : ℝ} (ha : 0 < a) (h : Real.exp (-l) * a ≤ ‖z‖) (ha3 : 3 ≤ a) :
    3 ≤ ‖((Real.exp (2 * l) : ℝ) : ℂ) * z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have e1 : Real.exp (2 * l) * Real.exp (-l) = Real.exp l := by rw [← Real.exp_add]; ring_nf
  have e2 : 1 ≤ Real.exp l := Real.one_le_exp (by linarith)
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos (2 * l)).le
  nlinarith

section
variable [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties]

lemma norm_puncturePos_lt_one_eighth {l : ℝ} (hl : 10 < l) : ‖((puncturePos l : ℝ) : ℂ)‖ < 1 / 8 := by
  have hp := ((Fact.out : PunctureEstimatesHold) l hl).puncturePos_bounds
  have h3 : 0 ≤ puncturePos l := le_trans (by positivity) hp.1
  have e := exp_neg_le_one_div_one_add (x := 2 * l) (by linarith)
  have : 1 / (1 + 2 * l) < 1 / 8 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h3]; linarith [hp.2]

lemma mem_offPunctures_of_quarter_le_norm {l : ℝ} (hl : 10 < l) {V : ℂ} (hre : |V.re| < l / 2 + 1) (him : |V.im| < π + 1)
    (hV : 1 / 4 ≤ ‖V‖) : V ∈ offPunctures l := by
  have hp := (Fact.out : PunctureEstimatesHold) l hl
  have hpt := norm_puncturePos_lt_one_eighth hl
  rw [Complex.norm_real, Real.norm_eq_abs] at hpt
  refine (((hp.isOpen_offPunctures_and_invariant.2 V 0 0).2.2).2) fun j' k' => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : ‖V - rectangularLatticePoint l j' k'‖ < 1 := by rw [h]; simp; linarith
    obtain ⟨rfl, rfl⟩ := eq_zero_of_norm_sub_latticePoint_lt_one (by linarith) hre him h1
    rw [h] at hV; simp [rectangularLatticePoint] at hV; linarith
  · have h1 : ‖V - rectangularLatticePoint l j' k'‖ < 1 := by rw [h]; simp; linarith
    obtain ⟨rfl, rfl⟩ := eq_zero_of_norm_sub_latticePoint_lt_one (by linarith) hre him h1
    rw [h] at hV; simp [rectangularLatticePoint] at hV; linarith

lemma latticeReduce_eq_self_of_norm_lt_one {l : ℝ} (hl : 10 < l) {V : ℂ} (hre : |V.re| < l / 2 + 1) (him : |V.im| < π + 1)
    (h : ‖latticeReduce l V‖ < 1) : latticeReduce l V = V := by
  obtain ⟨h1, h2⟩ := eq_zero_of_norm_sub_latticePoint_lt_one (by linarith) hre him (j := realLatticeIndex l V) (k := imagLatticeIndex V) h
  simp [latticeReduce, h1, h2, rectangularLatticePoint]

end
end MonopoleEquations.PeriodicInitialDensity
