import MonopoleEquations.CuspNeckDensities.ScaledBubbleTwist
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeTransplantCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

section
variable (t : TwistFunctions) [Fact BubbleTwistProperties] [Fact LatticeTransplantSmoothFamily] [Fact TwoArtanhHalfProperties] {l : ℝ}

lemma latticeTransplant_add_latticePoint (hl : 10 < l) (a : ℝ) (z : ℂ) (j k : ℤ) :
    latticeTransplant l (scaledBubbleTwist t.radialTwist l a) (z + rectangularLatticePoint l j k) = latticeTransplant l (scaledBubbleTwist t.radialTwist l a) z + rectangularLatticePoint l j k :=
  ((latticeTransplant_scaledBubbleTwist_spec t).2 (l, a) hl z).1 j k
lemma latticeTransplant_eq_of_norm_sub_latticePoint_lt (hl : 10 < l) (a : ℝ) {z : ℂ} {j k : ℤ} (h : ‖z - rectangularLatticePoint l j k‖ < 1) :
    latticeTransplant l (scaledBubbleTwist t.radialTwist l a) z = rectangularLatticePoint l j k + twoArtanhHalf (scaledBubbleTwist t.radialTwist l a (localCoordAtOne (exp (z - rectangularLatticePoint l j k)))) ∧
      ‖latticeTransplant l (scaledBubbleTwist t.radialTwist l a) z - rectangularLatticePoint l j k‖ < 1 :=
  ((latticeTransplant_scaledBubbleTwist_spec t).2 (l, a) hl z).2.1 j k h
lemma latticeTransplant_eq_self_of_le_norm_latticeReduce (hl : 10 < l) (a : ℝ) {z : ℂ} (h : 1 / 10 ≤ ‖latticeReduce l z‖) : latticeTransplant l (scaledBubbleTwist t.radialTwist l a) z = z :=
  ((latticeTransplant_scaledBubbleTwist_spec t).2 (l, a) hl z).2.2.1 h
lemma norm_latticeReduce_latticeTransplant_lt (hl : 10 < l) (a : ℝ) {z : ℂ} (h : ‖latticeReduce l z‖ < 1 / 10) :
    ‖latticeReduce l (latticeTransplant l (scaledBubbleTwist t.radialTwist l a) z)‖ < 1 / 10 :=
  ((latticeTransplant_scaledBubbleTwist_spec t).2 (l, a) hl z).2.2.2 h
lemma latticeTransplant_neg_latticeTransplant (hl : 10 < l) (a : ℝ) (z : ℂ) :
    latticeTransplant l (scaledBubbleTwist t.radialTwist l (-a)) (latticeTransplant l (scaledBubbleTwist t.radialTwist l a) z) = z :=
  (latticeTransplant_scaledBubbleTwist_spec t).1.left_inv (l, a) hl z

lemma latticeIndex_latticeTransplant (hl : 10 < l) (a : ℝ) (z : ℂ) :
    realLatticeIndex l (latticeTransplant l (scaledBubbleTwist t.radialTwist l a) z) = realLatticeIndex l z ∧ imagLatticeIndex (latticeTransplant l (scaledBubbleTwist t.radialTwist l a) z) = imagLatticeIndex z := by
  have h4 : (4:ℝ) ≤ l := by linarith
  rcases le_or_gt (1/10) ‖latticeReduce l z‖ with h | h
  · rw [latticeTransplant_eq_self_of_le_norm_latticeReduce t hl a h]; exact ⟨rfl, rfl⟩
  · have h1 : ‖z - rectangularLatticePoint l (realLatticeIndex l z) (imagLatticeIndex z)‖ < 1 := by change ‖latticeReduce l z‖ < 1; linarith
    exact latticeIndex_eq_of_norm_sub_latticePoint_lt h4 (by linarith [(latticeTransplant_eq_of_norm_sub_latticePoint_lt t hl a h1).2])

lemma latticeReduce_latticeTransplant (hl : 10 < l) (a : ℝ) (z : ℂ) :
    latticeReduce l (latticeTransplant l (scaledBubbleTwist t.radialTwist l a) z) = latticeTransplant l (scaledBubbleTwist t.radialTwist l a) (latticeReduce l z) := by
  have hjk := latticeIndex_latticeTransplant t hl a z
  rw [latticeReduce_eq_add_latticePoint l z, latticeTransplant_add_latticePoint t hl a, latticePoint_neg]
  simp only [latticeReduce, hjk.1, hjk.2, sub_eq_add_neg]

lemma norm_sub_latticePoint_lt_one_iff_latticeTransplant (hl : 10 < l) (a : ℝ) (z : ℂ) (j k : ℤ) :
    ‖z - rectangularLatticePoint l j k‖ < 1 ↔ ‖latticeTransplant l (scaledBubbleTwist t.radialTwist l a) z - rectangularLatticePoint l j k‖ < 1 := by
  refine ⟨fun h => (latticeTransplant_eq_of_norm_sub_latticePoint_lt t hl a h).2, fun h => ?_⟩
  have := (latticeTransplant_eq_of_norm_sub_latticePoint_lt t hl (-a) h).2
  rwa [latticeTransplant_neg_latticeTransplant t hl a] at this

lemma latticeTransplant_eq_twoArtanhHalf_of_norm_lt (hl : 10 < l) (a : ℝ) {r : ℂ} (h : ‖r‖ < 1 / 10) :
    latticeTransplant l (scaledBubbleTwist t.radialTwist l a) r = twoArtanhHalf (scaledBubbleTwist t.radialTwist l a (localCoordAtOne (exp r))) ∧ ‖latticeTransplant l (scaledBubbleTwist t.radialTwist l a) r‖ < 1 / 10 ∧
      ‖localCoordAtOne (exp r)‖ < 3 / 20 ∧ localCoordAtOne (exp (latticeTransplant l (scaledBubbleTwist t.radialTwist l a) r)) = scaledBubbleTwist t.radialTwist l a (localCoordAtOne (exp r)) := by
  have h4 : (4:ℝ) ≤ l := by linarith
  have hr : latticeReduce l r = r := latticeReduce_eq_self_of_norm_lt h4 (by linarith)
  have e1 := (latticeTransplant_eq_of_norm_sub_latticePoint_lt t hl a (j := 0) (k := 0) (by rw [latticePoint_zero_zero, sub_zero]; linarith)).1
  rw [latticePoint_zero_zero, sub_zero, zero_add] at e1
  have e2 := norm_latticeReduce_latticeTransplant_lt t hl a (z := r) (by rw [hr]; exact h)
  rw [latticeReduce_latticeTransplant t hl a, hr] at e2
  have e3 : ‖localCoordAtOne (exp r)‖ < 3 / 20 := by
    have := ((Fact.out : TwoArtanhHalfProperties).norm_localCoord_exp_bounds r (by linarith)).2; linarith
  refine ⟨e1, e2, e3, ?_⟩
  rw [e1]; apply localCoordAtOne_exp_twoArtanhHalf
  have := norm_scaledBubbleTwist_le_max t (l := l) (a := a) (localCoordAtOne (exp r)); have := exp_neg_two_mul_le_of_ten_lt hl
  have : max ‖localCoordAtOne (exp r)‖ (3 * Real.exp (-(2 * l))) < 2 := max_lt (by linarith) (by linarith)
  linarith

lemma eq_of_scaledBubbleTwist_eq_half_exp {l a : ℝ} {ζ : ℂ} (h : scaledBubbleTwist t.radialTwist l a ζ = ((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ)) :
    ζ = ((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ) := by
  have hE : ((Real.exp (-(2 * l)) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  rw [scaledBubbleTwist_eq] at h
  have hT : bubbleTwist t.radialTwist a (((Real.exp (2 * l)) : ℝ) * ζ) = 1 / 2 := by
    apply mul_left_cancel₀ hE; rw [h]; push_cast; ring
  have h2 := ((((Fact.out : BubbleTwistProperties) t).2.2 a (((Real.exp (2 * l)) : ℝ) * ζ)).2.2.2.2.2.1).1
    (by rw [hT]; norm_num)
  have hη : (((Real.exp (2 * l)) : ℝ) : ℂ) * ζ = 1 / 2 := by linear_combination h2 / 2
  rw [← exp_neg_two_mul_mul_exp_two_mul_mul l ζ, hη]; push_cast; ring

lemma eq_of_scaledBubbleTwist_eq_neg_half_exp {l a : ℝ} {ζ : ℂ} (h : scaledBubbleTwist t.radialTwist l a ζ = -((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ)) :
    ζ = -((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ) := by
  have hE : ((Real.exp (-(2 * l)) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  rw [scaledBubbleTwist_eq] at h
  have hT : bubbleTwist t.radialTwist a (((Real.exp (2 * l)) : ℝ) * ζ) = -1 / 2 := by
    apply mul_left_cancel₀ hE; rw [h]; push_cast; ring
  have h2 := ((((Fact.out : BubbleTwistProperties) t).2.2 a (((Real.exp (2 * l)) : ℝ) * ζ)).2.2.2.2.1).1
    (by rw [hT]; norm_num)
  have hη : (((Real.exp (2 * l)) : ℝ) : ℂ) * ζ = -1 / 2 := by linear_combination h2 / 2
  rw [← exp_neg_two_mul_mul_exp_two_mul_mul l ζ, hη]; push_cast; ring

lemma three_mul_exp_neg_two_mul_lt_exp_neg (l : ℝ) (hl : 10 < l) : 3 * Real.exp (-(2 * l)) < Real.exp (-l) := by
  rw [show -l = -(2 * l) + l by ring, Real.exp_add]
  nlinarith [Real.exp_pos (-(2 * l)), Real.add_one_le_exp l]

lemma onBubbleSide_latticeTransplant_of_onBubbleSide (hl : 10 < l) (a : ℝ) {z : ℂ} (h : OnBubbleSide l z) : OnBubbleSide l (latticeTransplant l (scaledBubbleTwist t.radialTwist l a) z) := by
  have h4 : (4:ℝ) ≤ l := by linarith
  obtain ⟨h1, h2⟩ := h
  unfold OnBubbleSide; rw [latticeReduce_latticeTransplant t hl a]
  have hr : latticeReduce l (latticeReduce l z) = latticeReduce l z := latticeReduce_latticeReduce h4 z
  rcases le_or_gt (1/10) ‖latticeReduce l z‖ with h3 | h3
  · rw [latticeTransplant_eq_self_of_le_norm_latticeReduce t hl a (by rwa [hr])]; exact ⟨h1, h2⟩
  · obtain ⟨e1, e2, e3, e4⟩ := latticeTransplant_eq_twoArtanhHalf_of_norm_lt t hl a h3
    refine ⟨by linarith, ?_⟩
    rw [e4]
    exact lt_of_le_of_lt (norm_scaledBubbleTwist_le_max t _) (max_lt h2 (three_mul_exp_neg_two_mul_lt_exp_neg l hl))

lemma onBubbleSide_latticeTransplant_iff (hl : 10 < l) (a : ℝ) (z : ℂ) : OnBubbleSide l (latticeTransplant l (scaledBubbleTwist t.radialTwist l a) z) ↔ OnBubbleSide l z := by
  refine ⟨fun h => ?_, onBubbleSide_latticeTransplant_of_onBubbleSide t hl a⟩
  have := onBubbleSide_latticeTransplant_of_onBubbleSide t hl (-a) h; rwa [latticeTransplant_neg_latticeTransplant t hl a] at this

lemma norm_puncturePos_lt_three (hl : 10 < l) [Fact PunctureEstimatesHold] : ‖((puncturePos l : ℝ) : ℂ)‖ < 3 := by
  have := ((Fact.out : PunctureEstimatesHold) l hl).puncturePos_bounds; have := exp_neg_two_mul_le_of_ten_lt hl
  rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> nlinarith [Real.exp_pos (-(2 * l))]

lemma latticeTransplant_scaledBubbleTwist_mem_offPunctures [Fact PunctureEstimatesHold] (hl : 10 < l) (a : ℝ) {z : ℂ} (h : z ∈ offPunctures l) : latticeTransplant l (scaledBubbleTwist t.radialTwist l a) z ∈ offPunctures l := by
  have h4 : (4:ℝ) ≤ l := by linarith
  obtain ⟨h1, h2⟩ := h
  show latticeReduce l _ ≠ _ ∧ latticeReduce l _ ≠ _
  rw [latticeReduce_latticeTransplant t hl a]
  have hr : latticeReduce l (latticeReduce l z) = latticeReduce l z := latticeReduce_latticeReduce h4 z
  rcases le_or_gt (1/10) ‖latticeReduce l z‖ with h3 | h3
  · rw [latticeTransplant_eq_self_of_le_norm_latticeReduce t hl a (by rwa [hr])]; exact ⟨h1, h2⟩
  · obtain ⟨e1, e2, e3, e4⟩ := latticeTransplant_eq_twoArtanhHalf_of_norm_lt t hl a h3
    have hp := ((Fact.out : PunctureEstimatesHold) l hl).localCoordAtOne_exp_puncturePos
    have hps := norm_puncturePos_lt_three hl
    constructor
    · intro e
      rw [e, hp.1] at e4
      have := eq_of_scaledBubbleTwist_eq_half_exp t e4.symm
      rw [← hp.1] at this
      apply h1
      rw [← twoArtanhHalf_localCoordAtOne_exp (by linarith : ‖latticeReduce l z‖ < 3), this, twoArtanhHalf_localCoordAtOne_exp hps]
    · intro e
      rw [e, hp.2] at e4
      have := eq_of_scaledBubbleTwist_eq_neg_half_exp t e4.symm
      rw [← hp.2] at this
      apply h2
      rw [← twoArtanhHalf_localCoordAtOne_exp (by linarith : ‖latticeReduce l z‖ < 3), this, twoArtanhHalf_localCoordAtOne_exp (by rwa [norm_neg])]

lemma latticeTransplant_scaledBubbleTwist_mem_offPunctures_iff [Fact PunctureEstimatesHold] (hl : 10 < l) (a : ℝ) (z : ℂ) : latticeTransplant l (scaledBubbleTwist t.radialTwist l a) z ∈ offPunctures l ↔ z ∈ offPunctures l := by
  refine ⟨fun h => ?_, latticeTransplant_scaledBubbleTwist_mem_offPunctures t hl a⟩
  have := latticeTransplant_scaledBubbleTwist_mem_offPunctures t hl (-a) h; rwa [latticeTransplant_neg_latticeTransplant t hl a] at this
end

end MonopoleEquations.LatticeTransplantCoordinates
