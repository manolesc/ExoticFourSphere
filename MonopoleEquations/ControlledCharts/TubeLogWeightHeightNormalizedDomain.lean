import MonopoleEquations.ControlledCharts.TubeLogWeightLogEstimates
open Set Metric Filter FourManifoldQuotient
open scoped ComplexConjugate
noncomputable section
namespace MonopoleEquations.TubeLogWeightHeight
open MonopoleEquations.BubbleGluing

theorem fromNormalized_fst_ne_zero (g : GluingData) (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) : (g.fromNormalized D p).1 ≠ 0 := by
  have h := hp.2.2
  cases D <;> exact h.1

theorem fst_ne_zero_of_mem_normalizedTubeDomain (g : GluingData) (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) : p.1 ≠ 0 := by
  intro h; apply fromNormalized_fst_ne_zero g D p hp
  cases D <;> simp [GluingData.fromNormalized, h]

theorem max_two_mul_zero (x : ℝ) : max (2 * x) 0 = 2 * max x 0 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]

theorem abs_smoothRamp_sub_max_le_five (x : ℝ) : |smoothRampFromFour x - max x 0| ≤ 5 := by
  have := abs_smoothRamp_sub_max_le_add_one (a := 4) (by norm_num) x; norm_num at this; exact this

theorem bound_of_mem_normalizedTubeDomain_vertical (g : GluingData) (c : ConstantChoice) (hs : 0 ≤ c.initialDepth) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .vertical) :
    |logNorm p.1 - heightOverBoundary g.depth .vertical (tubeLogWeight c.initialDepth .vertical (g.fromNormalized .vertical p)) (fun j => c.neighbourDepth .vertical j (g.fromNormalized .vertical p).2)|
      ≤ 2 * c.initialDepth + 6 := by
  have h1 := fst_ne_zero_of_mem_normalizedTubeDomain g .vertical p hp
  have e1 : logNorm (g.fromNormalized .vertical p).1 = logNorm p.1 + (-g.depth / 2 - neckProfileAtZero p.2) := by
    simp only [GluingData.fromNormalized]; rw [logNorm_mul_ofReal h1 (Real.exp_pos _), Real.log_exp]
  have e2 : (g.fromNormalized .vertical p).2 = p.2 := rfl
  simp [heightOverBoundary, tubeLogWeight, rampedDepthCorrection, ConstantChoice.neighbourDepth, endDepth, isVertical, faceMultiplicity, cornerInTriangle, Fin.sum_univ_three, e1, e2, neckProfileAtZero]
  have a1 := abs_smoothRamp_sub_max_le_add_one hs (-logNorm (localCoordAtOne p.2))
  have a2 := abs_smoothRamp_sub_max_le_add_one hs (-logNorm (transitionAtZero p.2))
  have a3 := abs_smoothRamp_sub_max_le_five (-logNorm (localCoordAtOne p.2))
  have a4 := abs_smoothRamp_sub_max_le_five (-logNorm (transitionAtZero p.2))
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

theorem tubeLogWeight_eq_height_of_mem_verticalDeck (g : GluingData) (c : ConstantChoice) (hs : 0 ≤ c.initialDepth) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .verticalDeck) :
    |logNorm p.1 - heightOverBoundary g.depth .verticalDeck (tubeLogWeight c.initialDepth .verticalDeck (g.fromNormalized .verticalDeck p)) (fun j => c.neighbourDepth .verticalDeck j (g.fromNormalized .verticalDeck p).2)|
      ≤ 2 * c.initialDepth + 6 := by
  have h1 := fst_ne_zero_of_mem_normalizedTubeDomain g .verticalDeck p hp
  have e1 : logNorm (g.fromNormalized .verticalDeck p).1 = logNorm p.1 + (-g.depth / 2 - neckProfileAtZero p.2) := by
    simp only [GluingData.fromNormalized]; rw [logNorm_mul_ofReal h1 (Real.exp_pos _), Real.log_exp]
  have e2 : (g.fromNormalized .verticalDeck p).2 = p.2 := rfl
  simp [heightOverBoundary, tubeLogWeight, rampedDepthCorrection, ConstantChoice.neighbourDepth, endDepth, isVertical, faceMultiplicity, cornerInTriangle, Fin.sum_univ_three, e1, e2, neckProfileAtZero]
  have a1 := abs_smoothRamp_sub_max_le_add_one hs (-logNorm (localCoordAtOne p.2))
  have a2 := abs_smoothRamp_sub_max_le_add_one hs (-logNorm (transitionAtZero p.2))
  have a3 := abs_smoothRamp_sub_max_le_five (-logNorm (localCoordAtOne p.2))
  have a4 := abs_smoothRamp_sub_max_le_five (-logNorm (transitionAtZero p.2))
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

theorem tubeLogWeight_eq_height_of_mem_verticalInv (g : GluingData) (c : ConstantChoice) (hs : 0 ≤ c.initialDepth) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .verticalInv) :
    |logNorm p.1 - heightOverBoundary g.depth .verticalInv (tubeLogWeight c.initialDepth .verticalInv (g.fromNormalized .verticalInv p)) (fun j => c.neighbourDepth .verticalInv j (g.fromNormalized .verticalInv p).2)|
      ≤ 2 * c.initialDepth + 6 := by
  have h1 := fst_ne_zero_of_mem_normalizedTubeDomain g .verticalInv p hp
  have e1 : logNorm (g.fromNormalized .verticalInv p).1 = logNorm p.1 + (-g.depth / 2 - neckProfileAtZero p.2) := by
    simp only [GluingData.fromNormalized]; rw [logNorm_mul_ofReal h1 (Real.exp_pos _), Real.log_exp]
  have e2 : (g.fromNormalized .verticalInv p).2 = p.2 := rfl
  simp [heightOverBoundary, tubeLogWeight, rampedDepthCorrection, ConstantChoice.neighbourDepth, endDepth, isVertical, faceMultiplicity, cornerInTriangle, Fin.sum_univ_three, e1, e2, neckProfileAtZero]
  have a1 := abs_smoothRamp_sub_max_le_add_one hs (-logNorm (localCoordAtOne p.2))
  have a2 := abs_smoothRamp_sub_max_le_add_one hs (-logNorm (transitionAtZero p.2))
  have a3 := abs_smoothRamp_sub_max_le_five (-logNorm (localCoordAtOne p.2))
  have a4 := abs_smoothRamp_sub_max_le_five (-logNorm (transitionAtZero p.2))
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

theorem tubeLogWeight_eq_height_of_mem_verticalInvDeck (g : GluingData) (c : ConstantChoice) (hs : 0 ≤ c.initialDepth) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .verticalInvDeck) :
    |logNorm p.1 - heightOverBoundary g.depth .verticalInvDeck (tubeLogWeight c.initialDepth .verticalInvDeck (g.fromNormalized .verticalInvDeck p)) (fun j => c.neighbourDepth .verticalInvDeck j (g.fromNormalized .verticalInvDeck p).2)|
      ≤ 2 * c.initialDepth + 6 := by
  have h1 := fst_ne_zero_of_mem_normalizedTubeDomain g .verticalInvDeck p hp
  have e1 : logNorm (g.fromNormalized .verticalInvDeck p).1 = logNorm p.1 + (-g.depth / 2 - neckProfileAtInfinity p.2) := by
    simp only [GluingData.fromNormalized]; rw [logNorm_mul_ofReal h1 (Real.exp_pos _), Real.log_exp]
  have e2 : (g.fromNormalized .verticalInvDeck p).2 = p.2 := rfl
  simp [heightOverBoundary, tubeLogWeight, rampedDepthCorrection, ConstantChoice.neighbourDepth, endDepth, isVertical, faceMultiplicity, cornerInTriangle, Fin.sum_univ_three, e1, e2, neckProfileAtInfinity]
  have a1 := abs_smoothRamp_sub_max_le_add_one hs (-logNorm (localCoordAtOne p.2))
  have a2 := abs_smoothRamp_sub_max_le_add_one hs (-logNorm (transitionAtInfinity p.2))
  have a3 := abs_smoothRamp_sub_max_le_five (-logNorm (localCoordAtOne p.2))
  have a4 := abs_smoothRamp_sub_max_le_five (-logNorm (transitionAtInfinity p.2))
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

theorem tubeLogWeight_eq_height_of_mem_horizontal (g : GluingData) (c : ConstantChoice) (hs : 0 ≤ c.initialDepth) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontal) :
    |logNorm p.1 - heightOverBoundary g.depth .horizontal (tubeLogWeight c.initialDepth .horizontal (g.fromNormalized .horizontal p)) (fun j => c.neighbourDepth .horizontal j (g.fromNormalized .horizontal p).2)|
      ≤ 2 * c.initialDepth + 6 := by
  have h1 := fst_ne_zero_of_mem_normalizedTubeDomain g .horizontal p hp
  have e1 : logNorm (g.fromNormalized .horizontal p).1 = logNorm p.1 + -g.depth := by
    simp only [GluingData.fromNormalized, GluingData.expNegDepth]; rw [logNorm_mul_ofReal h1 (Real.exp_pos _), Real.log_exp]
  have e2 : (g.fromNormalized .horizontal p).2 = p.2 := rfl
  simp [heightOverBoundary, tubeLogWeight, rampedDepthCorrection, ConstantChoice.neighbourDepth, endDepth, isVertical, faceMultiplicity, cornerInTriangle, Fin.sum_univ_three, e1, e2]
  rw [abs_le]; constructor <;> linarith

theorem tubeLogWeight_eq_height_of_mem_horizontalNegDeck (g : GluingData) (c : ConstantChoice) (hs : 0 ≤ c.initialDepth) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalNegDeck) :
    |logNorm p.1 - heightOverBoundary g.depth .horizontalNegDeck (tubeLogWeight c.initialDepth .horizontalNegDeck (g.fromNormalized .horizontalNegDeck p)) (fun j => c.neighbourDepth .horizontalNegDeck j (g.fromNormalized .horizontalNegDeck p).2)|
      ≤ 2 * c.initialDepth + 6 := by
  have h1 := fst_ne_zero_of_mem_normalizedTubeDomain g .horizontalNegDeck p hp
  have e1 : logNorm (g.fromNormalized .horizontalNegDeck p).1 = logNorm p.1 + -g.depth := by
    simp only [GluingData.fromNormalized, GluingData.expNegDepth]; rw [logNorm_mul_ofReal h1 (Real.exp_pos _), Real.log_exp]
  have e2 : (g.fromNormalized .horizontalNegDeck p).2 = p.2 := rfl
  simp [heightOverBoundary, tubeLogWeight, rampedDepthCorrection, ConstantChoice.neighbourDepth, endDepth, isVertical, faceMultiplicity, cornerInTriangle, Fin.sum_univ_three, e1, e2]
  rw [abs_le]; constructor <;> linarith

end MonopoleEquations.TubeLogWeightHeight
