import MonopoleEquations.QuotientGluingModel.NodeCornerScaledLogNorm
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeighborTubeCompatibility
open MonopoleEquations.BubbleGluing

variable {g : GluingData}
lemma logNorm_pow (z : ℂ) (n : ℕ) : logNorm (z ^ n) = n * logNorm z := by unfold logNorm; rw [norm_pow, Real.log_pow]
lemma logNorm_neg_expNegDepth_div_mul {z : ℂ} (hz : z ≠ 0) : logNorm (-(g.expNegDepth : ℂ) / (g.expNegTwoThirdsDepth * z)) = -g.depth / 3 - logNorm z := by
  rw [logNorm_div (neg_ne_zero.mpr expNegDepth_ne_zero) (mul_ne_zero expNegTwoThirdsDepth_ne_zero hz), logNorm_neg, logNorm_mul expNegTwoThirdsDepth_ne_zero hz, logNorm_expNegDepth, logNorm_expNegTwoThirdsDepth]; ring
lemma logNorm_div_expNegTwoThirdsDepth {z : ℂ} (hz : z ≠ 0) : logNorm (z / g.expNegTwoThirdsDepth) = logNorm z + 2 * g.depth / 3 := by
  rw [logNorm_div hz expNegTwoThirdsDepth_ne_zero, logNorm_expNegTwoThirdsDepth]; ring
namespace StandingAssumptions
variable (E : StandingAssumptions g)
include E

lemma sector_zero_scaledLogNorm_eq {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInvDeck) (hp' : p' ∈ g.normalizedTubeDomain .verticalInv)
    (hc : IsCornerIndexTwo g.params (g.fromNormalized .verticalInvDeck p) (g.fromNormalized .verticalInv p')) :
    (g.fromNormalized .verticalInv p').1 / g.expNegTwoThirdsDepth ≠ 0 ∧ localCoordAtOne (g.fromNormalized .verticalInv p').2 / g.expNegTwoThirdsDepth ≠ 0 ∧
    g.scaledLogNorm ((g.fromNormalized .verticalInv p').1 / g.expNegTwoThirdsDepth) = g.scaledLogNorm p'.1 + (g.scaledLogNorm (localCoordAtOne p'.2) + 2000 / 3) / 4 ∧
    g.scaledLogNorm (localCoordAtOne (g.fromNormalized .verticalInv p').2 / g.expNegTwoThirdsDepth) = g.scaledLogNorm (localCoordAtOne p'.2) + 2000 / 3 ∧
    g.scaledLogNorm ((g.fromNormalized .verticalInv p').1 / g.expNegTwoThirdsDepth) = g.scaledLogNorm p.1 + (g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3) / 4 ∧
    g.scaledLogNorm (localCoordAtOne (g.fromNormalized .verticalInv p').2 / g.expNegTwoThirdsDepth) = 2 * g.scaledLogNorm p.1 - (g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3) / 2 := by
  obtain ⟨n1, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨-, r2, r3, -, e1, e2⟩ := E.neckProfiles_eq_of_isCornerIndexTwo hp.2.2 hp'.2.2 hc
  have hP' := (E.ne_zero_and_norm_lt_of_mem_verticalTubeDomain hp'.2.2).1
  have x2 : localCoordAtOne p'.2 ≠ 0 := E.localCoordAtOne_ne_zero_of_norm_sub_one_lt m1 (by have := hc.2.1; simp only [fromNormalized_verticalInv] at this; linarith [E.cutoffRadius_lt])
  have e3 := congrArg logNorm e2
  simp only [fromNormalized_verticalInvDeck, fromNormalized_verticalInv] at r2 r3 e1 e3 hP' ⊢
  rw [logNorm_mul_exp_neckProfileAtInfinity n1] at e1 e3; rw [logNorm_mul_exp_neckProfileAtZero n2] at e3
  refine ⟨div_ne_zero hP' expNegTwoThirdsDepth_ne_zero, div_ne_zero x2 expNegTwoThirdsDepth_ne_zero, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [E.scaledLogNorm_eq, logNorm_div_expNegTwoThirdsDepth hP', logNorm_div_expNegTwoThirdsDepth x2, logNorm_mul_exp_neckProfileAtZero n2]; have := E.depth_pos
    field_simp; linarith

lemma sector_three_scaledLogNorm_eq {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .vertical) (hp' : p' ∈ g.normalizedTubeDomain .verticalDeck)
    (hc : IsCornerIndexTwo g.params (g.fromNormalized .vertical p) (g.fromNormalized .verticalDeck p')) :
    (g.fromNormalized .vertical p).1 / g.expNegTwoThirdsDepth ≠ 0 ∧ localCoordAtOne (g.fromNormalized .vertical p).2 / g.expNegTwoThirdsDepth ≠ 0 ∧
    g.scaledLogNorm ((g.fromNormalized .vertical p).1 / g.expNegTwoThirdsDepth) = g.scaledLogNorm p.1 + (g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3) / 4 ∧
    g.scaledLogNorm (localCoordAtOne (g.fromNormalized .vertical p).2 / g.expNegTwoThirdsDepth) = g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3 ∧
    g.scaledLogNorm ((g.fromNormalized .vertical p).1 / g.expNegTwoThirdsDepth) = g.scaledLogNorm p'.1 + (g.scaledLogNorm (localCoordAtOne p'.2) + 2000 / 3) / 4 ∧
    g.scaledLogNorm (localCoordAtOne (g.fromNormalized .vertical p).2 / g.expNegTwoThirdsDepth) = 2 * g.scaledLogNorm p'.1 - (g.scaledLogNorm (localCoordAtOne p'.2) + 2000 / 3) / 2 := by
  obtain ⟨n1, -, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨r1, -, r3, -, e1, e2⟩ := E.neckProfiles_eq_of_isCornerIndexTwo hp.2.2 hp'.2.2 hc
  have hP := (E.ne_zero_and_norm_lt_of_mem_verticalTubeDomain hp.2.2).1
  have x1 : localCoordAtOne p.2 ≠ 0 := E.localCoordAtOne_ne_zero_of_norm_sub_one_lt m1 (by have := hc.1; simp only [fromNormalized_vertical] at this; linarith [E.cutoffRadius_lt])
  have e3 := congrArg logNorm e2
  simp only [fromNormalized_vertical, fromNormalized_verticalDeck] at r1 r3 e1 e3 hP ⊢
  rw [logNorm_mul_exp_neckProfileAtZero n1] at e1 e3; rw [logNorm_mul_exp_neckProfileAtZero n2] at e3
  refine ⟨div_ne_zero hP expNegTwoThirdsDepth_ne_zero, div_ne_zero x1 expNegTwoThirdsDepth_ne_zero, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [E.scaledLogNorm_eq, logNorm_div_expNegTwoThirdsDepth hP, logNorm_div_expNegTwoThirdsDepth x1, logNorm_mul_exp_neckProfileAtZero n1]; have := E.depth_pos
    field_simp; linarith
end StandingAssumptions
end MonopoleEquations.NeighborTubeCompatibility
