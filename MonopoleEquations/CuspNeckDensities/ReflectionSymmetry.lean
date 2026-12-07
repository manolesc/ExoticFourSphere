import MonopoleEquations.CuspNeckDensities.DeformedCoordinateInjective
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DeformedCoordinateInjectivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma reflection_im (P : LengthIndependentData) (x : ℂ) : (P.reflection x).im = x.im := by simp [LengthIndependentData.reflection]

lemma reflection_reflection (P : LengthIndependentData) (x : ℂ) : P.reflection (P.reflection x) = x := by
  have e : P.reflection (P.reflection x) = -conj (P.reflection x) - ((P.baseModulus * P.twists.angularTwist x.im : ℝ) : ℂ) := by
    rw [LengthIndependentData.reflection, reflection_im]
  rw [e]; apply Complex.ext <;> simp [LengthIndependentData.reflection]

section
variable [Fact ModulusTransitionPropertiesHold] [Fact TwoArtanhHalfProperties] [Fact BubbleTwistProperties] [Fact PunctureEstimatesHold]

lemma latticeReduce_reflection (P : LengthIndependentData) (h : P.IsAdmissible) (x : ℂ) (hr : ‖latticeReduce P.baseModulus x‖ < 1 / 2) :
    latticeReduce P.baseModulus (P.reflection x) = -conj (latticeReduce P.baseModulus x) := by
  have hl := le_baseModulus P h
  set r := latticeReduce P.baseModulus x with hrd
  set J := realLatticeIndex P.baseModulus x
  set K := imagLatticeIndex x
  have hx : x = rectangularLatticePoint P.baseModulus J K + r := by simp [hrd, latticeReduce, J, K]
  have hri : |r.im| ≤ 2 := by linarith [Complex.abs_im_le_norm r]
  have hg : P.twists.angularTwist x.im = K := by
    have e : x.im = r.im + 2 * π * K := by rw [hx]; simp [rectangularLatticePoint]; ring
    rw [e, angularTwist_add_int_mul_two_pi_of_abs_le P.twists hri K]
  have e : P.reflection x = rectangularLatticePoint P.baseModulus (-J - K) K + -conj r := by
    rw [LengthIndependentData.reflection, hg, hx]
    apply Complex.ext <;> simp [rectangularLatticePoint] <;> ring
  rw [e]
  exact (latticeIndex_latticeReduce_latticePoint_add (by linarith) _ _ _ (by rw [norm_neg, Complex.norm_conj]; linarith)).2.2

lemma twistCoordOfLog_neg_conj (l : ℝ) (r : ℂ) : twistCoordOfLog l (-conj r) = (conj (twistCoordOfLog l r))⁻¹ := by
  have A : TwoArtanhHalfProperties := Fact.out
  unfold twistCoordOfLog
  rw [(A.localCoord_exp_neg_and_conj (conj r)).1, (A.localCoord_exp_neg_and_conj r).2, ← twistCoordinate_neg_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, mul_neg]

lemma cuspDepth_reflection (P : LengthIndependentData) (h : P.IsAdmissible) (x : ℂ) : P.cuspDepthOfData (P.reflection x) = P.cuspDepthOfData x := by
  unfold LengthIndependentData.cuspDepthOfData cuspDepth
  by_cases hr : ‖latticeReduce P.baseModulus x‖ < 1 / 2
  · have hr' : ‖latticeReduce P.baseModulus (P.reflection x)‖ < 1 / 2 := by
      rw [latticeReduce_reflection P h x hr, norm_neg, Complex.norm_conj]; exact hr
    rw [if_pos hr, if_pos hr', latticeReduce_reflection P h x hr, twistCoordOfLog_neg_conj, map_inv₀, triangularEndDepthSum_inv_conj]
  · have hr' : ¬ ‖latticeReduce P.baseModulus (P.reflection x)‖ < 1 / 2 := by
      intro h'
      apply hr
      have := latticeReduce_reflection P h (P.reflection x) h'
      rw [reflection_reflection] at this
      rw [this, norm_neg, Complex.norm_conj]; exact h'
    rw [if_neg hr, if_neg hr']

lemma reflection_puncture (P : LengthIndependentData) (h : P.IsAdmissible) (j k : ℤ) :
    P.reflection (rectangularLatticePoint P.baseModulus j k + P.basePuncture) = rectangularLatticePoint P.baseModulus (-j - k) k - P.basePuncture ∧
    P.reflection (rectangularLatticePoint P.baseModulus j k - P.basePuncture) = rectangularLatticePoint P.baseModulus (-j - k) k + P.basePuncture := by
  have hg : P.twists.angularTwist (2 * π * k) = k := by simpa using angularTwist_add_int_mul_two_pi_of_abs_le P.twists (θ := 0) (by simp) k
  constructor
  · have him : (rectangularLatticePoint P.baseModulus j k + (P.basePuncture : ℂ)).im = 2 * π * k := by simp [rectangularLatticePoint]; ring
    rw [LengthIndependentData.reflection, him, hg]; apply Complex.ext <;> simp [rectangularLatticePoint] <;> ring
  · have him : (rectangularLatticePoint P.baseModulus j k - (P.basePuncture : ℂ)).im = 2 * π * k := by simp [rectangularLatticePoint]; ring
    rw [LengthIndependentData.reflection, him, hg]; apply Complex.ext <;> simp [rectangularLatticePoint] <;> ring

lemma mem_offPunctures_of_reflection_mem (P : LengthIndependentData) (h : P.IsAdmissible) (x : ℂ) (hx : P.reflection x ∈ offPunctures P.baseModulus) : x ∈ offPunctures P.baseModulus := by
  rw [mem_offPunctures_iff P h] at hx ⊢
  intro j k
  constructor
  · intro he; apply (hx (-j - k) k).2; rw [he, (reflection_puncture P h j k).1]
  · intro he; apply (hx (-j - k) k).1; rw [he, (reflection_puncture P h j k).2]

theorem reflection_symmetry_properties (P : LengthIndependentData) (h : P.IsAdmissible) : ∀ x, P.reflection (P.reflection x) = x ∧ (P.reflection x ∈ offPunctures P.baseModulus ↔ x ∈ offPunctures P.baseModulus) ∧
    P.cuspDepthOfData (P.reflection x) = P.cuspDepthOfData x ∧
    ∀ τ B, 3 ≤ τ → P.baseBound - 1 < B → P.deformedCoordinateAtBaseModulus τ B (P.reflection x) = -conj (P.deformedCoordinateAtBaseModulus τ B x) := by
  intro x
  refine ⟨reflection_reflection P x, ⟨mem_offPunctures_of_reflection_mem P h x, fun hx => mem_offPunctures_of_reflection_mem P h (P.reflection x) (by rwa [reflection_reflection])⟩, cuspDepth_reflection P h x, ?_⟩
  intro τ B hτ _
  have hl := le_baseModulus P h
  obtain ⟨hs, hs1⟩ := basePuncture_pos_and_le P h
  have s2 : smoothStep (τ - 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hX : ∀ y, P.deformedCoordinateAtBaseModulus τ B y = ((periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam (smoothStep (τ - 4)) B
      (y.re + 1 * P.baseModulus / 2 * P.twists.angularTwist y.im) : ℝ) : ℂ) + (y.im : ℂ) * I := by
    intro y
    simp [LengthIndependentData.deformedCoordinateAtBaseModulus, LengthIndependentData.shearedCoordinate, s2, twistedCoordinate_baseModulus P h, latticeTransplant_scaledBubbleTwist_zero (show (4 : ℝ) ≤ P.baseModulus by linarith) P.twists, horizontalShear, LengthIndependentData.collarStretch]
  have hP : P.halfBaseModulus = P.baseModulus / 2 := rfl
  rw [hX, hX, reflection_im]
  have e : (P.reflection x).re + 1 * P.baseModulus / 2 * P.twists.angularTwist x.im = -(x.re + 1 * P.baseModulus / 2 * P.twists.angularTwist x.im) := by
    simp [LengthIndependentData.reflection]; ring
  rw [e, periodicCollarStretch_neg hs (by linarith) (by linarith)]
  apply Complex.ext <;> simp
end

end MonopoleEquations.DeformedCoordinateInjectivity
