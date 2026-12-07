import MonopoleEquations.QuotientGluingModel.SectorLogNormPowers
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeighborTubeCompatibility
open MonopoleEquations.BubbleGluing

variable {g : GluingData}
lemma sectors_zero_chart (P : ComplexTwoSpace) : (g.sectors 0).chart P = (P.1 / g.expNegTwoThirdsDepth, localCoordAtOne P.2 / g.expNegTwoThirdsDepth) := rfl
lemma sectors_one_chart (P : ComplexTwoSpace) : (g.sectors 1).chart P =
    (-(g.expNegDepth : ℂ) / (g.expNegTwoThirdsDepth * P.1), (g.expNegDepth : ℂ) ^ 2 / (g.expNegTwoThirdsDepth * P.1 ^ 2 * transitionAtZero P.2)) := rfl
lemma sectors_two_chart (P : ComplexTwoSpace) : (g.sectors 2).chart P = (-(g.expNegDepth : ℂ) / (g.expNegTwoThirdsDepth * conj P.1), -conj (transitionAtZero P.2) / g.expNegTwoThirdsDepth) := rfl
lemma sectors_three_chart (P : ComplexTwoSpace) : (g.sectors 3).chart P = (P.1 / g.expNegTwoThirdsDepth, localCoordAtOne P.2 / g.expNegTwoThirdsDepth) := rfl
lemma sectors_four_chart (P : ComplexTwoSpace) : (g.sectors 4).chart P =
    (-(g.expNegDepth : ℂ) / (g.expNegTwoThirdsDepth * conj P.1), -(g.expNegDepth : ℂ) ^ 2 / (g.expNegTwoThirdsDepth * conj P.1 ^ 2 * conj (transitionAtZero P.2))) := rfl
lemma sectors_five_chart (P : ComplexTwoSpace) : (g.sectors 5).chart P = (-(g.expNegDepth : ℂ) / (g.expNegTwoThirdsDepth * P.1), -transitionAtInfinity P.2 / g.expNegTwoThirdsDepth) := rfl

lemma logNorm_expNegDepth_sq_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logNorm ((g.expNegDepth : ℂ) ^ 2 / (g.expNegTwoThirdsDepth * a ^ 2 * b)) = -4 * g.depth / 3 - 2 * logNorm a - logNorm b := by
  rw [logNorm_div (pow_ne_zero 2 expNegDepth_ne_zero) (mul_ne_zero (mul_ne_zero expNegTwoThirdsDepth_ne_zero (pow_ne_zero 2 ha)) hb),
    logNorm_mul (mul_ne_zero expNegTwoThirdsDepth_ne_zero (pow_ne_zero 2 ha)) hb, logNorm_mul expNegTwoThirdsDepth_ne_zero (pow_ne_zero 2 ha), logNorm_pow, logNorm_pow,
    logNorm_expNegDepth, logNorm_expNegTwoThirdsDepth]; push_cast; ring
lemma expNegDepth_sq_div_ne_zero {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : (g.expNegDepth : ℂ) ^ 2 / (g.expNegTwoThirdsDepth * a ^ 2 * b) ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 expNegDepth_ne_zero) (mul_ne_zero (mul_ne_zero expNegTwoThirdsDepth_ne_zero (pow_ne_zero 2 ha)) hb)
lemma neg_expNegDepth_div_ne_zero {a : ℂ} (ha : a ≠ 0) : -(g.expNegDepth : ℂ) / (g.expNegTwoThirdsDepth * a) ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr expNegDepth_ne_zero) (mul_ne_zero expNegTwoThirdsDepth_ne_zero ha)

namespace StandingAssumptions
variable (E : StandingAssumptions g)
include E

lemma sector_one_scaledLogNorm_eq {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNegDeck) (hp' : p' ∈ g.normalizedTubeDomain .vertical)
    (hc : IsCornerInfinityZero (g.fromNormalized .horizontalNegDeck p) (g.fromNormalized .vertical p')) :
    ((g.sectors 1).chart (g.fromNormalized .vertical p')).1 ≠ 0 ∧ ((g.sectors 1).chart (g.fromNormalized .vertical p')).2 ≠ 0 ∧
    g.scaledLogNorm ((g.sectors 1).chart (g.fromNormalized .vertical p')).1 = (g.scaledLogNorm (transitionAtZero p'.2) + 2000 / 3) / 4 - g.scaledLogNorm p'.1 ∧
    g.scaledLogNorm ((g.sectors 1).chart (g.fromNormalized .vertical p')).2 = -(g.scaledLogNorm (transitionAtZero p'.2) + 2000 / 3) / 2 - 2 * g.scaledLogNorm p'.1 ∧
    g.scaledLogNorm ((g.sectors 1).chart (g.fromNormalized .vertical p')).1 = -(1000 / 3 - g.scaledLogNorm p.2) ∧
    g.scaledLogNorm ((g.sectors 1).chart (g.fromNormalized .vertical p')).2 = -(1000 / 3 - g.scaledLogNorm p.2) - g.scaledLogNorm p.1 := by
  obtain ⟨n1, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨hv₀, -, -, e1, e2, r1, -⟩ := E.logNorm_eq_of_isCornerInfinityZero hp.2.2 hp'.2.2 hc
  have hP' := (E.ne_zero_and_norm_lt_of_mem_verticalTubeDomain hp'.2.2).1
  rw [sectors_one_chart]
  simp only [fromNormalized_horizontalNegDeck, fromNormalized_vertical] at e1 e2 r1 hv₀ hP' ⊢
  rw [logNorm_mul_expNegDepth n1] at e1 r1; rw [logNorm_mul_exp_neckProfileAtZero n2] at e2
  refine ⟨neg_expNegDepth_div_ne_zero hP', expNegDepth_sq_div_ne_zero hP' hv₀, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [E.scaledLogNorm_eq, logNorm_neg_expNegDepth_div_mul hP', logNorm_expNegDepth_sq_div hP' hv₀, logNorm_mul_exp_neckProfileAtZero n2]; have := E.depth_pos
    field_simp; linarith

lemma sector_two_scaledLogNorm_eq {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontal) (hp' : p' ∈ g.normalizedTubeDomain .verticalInv)
    (hc : IsCornerInfinityZero (g.fromNormalized .horizontal p) (g.fromNormalized .verticalInv p')) :
    ((g.sectors 2).chart (g.fromNormalized .verticalInv p')).1 ≠ 0 ∧ ((g.sectors 2).chart (g.fromNormalized .verticalInv p')).2 ≠ 0 ∧
    g.scaledLogNorm ((g.sectors 2).chart (g.fromNormalized .verticalInv p')).1 = (g.scaledLogNorm (transitionAtZero p'.2) + 2000 / 3) / 4 - g.scaledLogNorm p'.1 ∧
    g.scaledLogNorm ((g.sectors 2).chart (g.fromNormalized .verticalInv p')).2 = g.scaledLogNorm (transitionAtZero p'.2) + 2000 / 3 ∧
    g.scaledLogNorm ((g.sectors 2).chart (g.fromNormalized .verticalInv p')).1 = -(1000 / 3 - g.scaledLogNorm p.2) ∧
    g.scaledLogNorm ((g.sectors 2).chart (g.fromNormalized .verticalInv p')).2 = g.scaledLogNorm p.1 - (1000 / 3 - g.scaledLogNorm p.2) := by
  obtain ⟨n1, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨hv₀, -, -, e1, e2, r1, -⟩ := E.logNorm_eq_of_isCornerInfinityZero hp.2.2 hp'.2.2 hc
  have hP' := (E.ne_zero_and_norm_lt_of_mem_verticalTubeDomain hp'.2.2).1
  rw [sectors_two_chart]
  simp only [fromNormalized_horizontal, fromNormalized_verticalInv] at e1 e2 r1 hv₀ hP' ⊢
  rw [logNorm_mul_expNegDepth n1] at e1 r1; rw [logNorm_mul_exp_neckProfileAtZero n2] at e2
  have cP : conj (p'.1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero p'.2) : ℝ) : ℂ)) ≠ 0 := by
    rwa [map_ne_zero]
  have k2 : logNorm (-conj (transitionAtZero p'.2) / g.expNegTwoThirdsDepth) = logNorm (transitionAtZero p'.2) + 2 * g.depth / 3 := by
    rw [logNorm_div_expNegTwoThirdsDepth (neg_ne_zero.mpr ((map_ne_zero _).mpr hv₀)), logNorm_neg, logNorm_conj]
  refine ⟨neg_expNegDepth_div_ne_zero cP, div_ne_zero (neg_ne_zero.mpr ((map_ne_zero _).mpr hv₀)) expNegTwoThirdsDepth_ne_zero, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [E.scaledLogNorm_eq, logNorm_neg_expNegDepth_div_mul cP, k2, logNorm_conj, logNorm_mul_exp_neckProfileAtZero n2]; have := E.depth_pos
    field_simp; linarith

lemma sector_four_scaledLogNorm_eq {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hp' : p' ∈ g.normalizedTubeDomain .verticalDeck)
    (hc : IsCornerInfinityZero (g.fromNormalized .horizontalNeg p) (g.fromNormalized .verticalDeck p')) :
    ((g.sectors 4).chart (g.fromNormalized .verticalDeck p')).1 ≠ 0 ∧ ((g.sectors 4).chart (g.fromNormalized .verticalDeck p')).2 ≠ 0 ∧
    g.scaledLogNorm ((g.sectors 4).chart (g.fromNormalized .verticalDeck p')).1 = (g.scaledLogNorm (transitionAtZero p'.2) + 2000 / 3) / 4 - g.scaledLogNorm p'.1 ∧
    g.scaledLogNorm ((g.sectors 4).chart (g.fromNormalized .verticalDeck p')).2 = -(g.scaledLogNorm (transitionAtZero p'.2) + 2000 / 3) / 2 - 2 * g.scaledLogNorm p'.1 ∧
    g.scaledLogNorm ((g.sectors 4).chart (g.fromNormalized .verticalDeck p')).1 = -(1000 / 3 - g.scaledLogNorm p.2) ∧
    g.scaledLogNorm ((g.sectors 4).chart (g.fromNormalized .verticalDeck p')).2 = -(1000 / 3 - g.scaledLogNorm p.2) - g.scaledLogNorm p.1 := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨hv₀, -, hw, e1, e2, r1, -⟩ := E.logNorm_eq_of_isCornerInfinityZero hp.2.2 hp'.2.2 hc
  have hP' := (E.ne_zero_and_norm_lt_of_mem_verticalTubeDomain hp'.2.2).1
  obtain ⟨t1, t2, -⟩ := logNorm_fst_fromNormalized_horizontalNeg_and_norm_snd E n1 m0 m1
  rw [norm_inv, t2, ← norm_inv] at hw
  have hl : logNorm (g.fromNormalized .horizontalNeg p).2 = logNorm p.2 := logNorm_eq_of_norm_eq t2
  rw [hl] at e1 e2 r1
  rw [t1, E.logNorm_cutoffOneSub_eq_zero_of_norm_le (inv_ne_zero m0) (E.norm_le_cutoffRadius_of_norm_lt_tubeRadius hw)] at e1 r1
  rw [sectors_four_chart]
  simp only [fromNormalized_verticalDeck] at e1 e2 r1 hv₀ hP' ⊢
  rw [logNorm_mul_exp_neckProfileAtZero n2] at e2
  have cP : conj (p'.1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero p'.2) : ℝ) : ℂ)) ≠ 0 := by rwa [map_ne_zero]
  have cv : conj (transitionAtZero p'.2) ≠ 0 := by rwa [map_ne_zero]
  have k2 : logNorm (-(g.expNegDepth : ℂ) ^ 2 / (g.expNegTwoThirdsDepth * conj (p'.1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero p'.2) : ℝ) : ℂ)) ^ 2 *
      conj (transitionAtZero p'.2))) = -4 * g.depth / 3 - 2 * logNorm (p'.1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero p'.2) : ℝ) : ℂ)) -
      logNorm (transitionAtZero p'.2) := by
    rw [neg_div, logNorm_neg, logNorm_expNegDepth_sq_div cP cv, logNorm_conj, logNorm_conj]
  have k2' : -(g.expNegDepth : ℂ) ^ 2 / (g.expNegTwoThirdsDepth * conj (p'.1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero p'.2) : ℝ) : ℂ)) ^ 2 *
      conj (transitionAtZero p'.2)) ≠ 0 := by rw [neg_div]; exact neg_ne_zero.mpr (expNegDepth_sq_div_ne_zero cP cv)
  refine ⟨neg_expNegDepth_div_ne_zero cP, k2', ?_, ?_, ?_, ?_⟩ <;>
  · simp only [E.scaledLogNorm_eq, logNorm_neg_expNegDepth_div_mul cP, k2, logNorm_conj, logNorm_mul_exp_neckProfileAtZero n2]; have := E.depth_pos
    field_simp; linarith

lemma sector_five_scaledLogNorm_eq {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hp' : p' ∈ g.normalizedTubeDomain .verticalInvDeck)
    (hc : IsCornerZeroInfinity (g.fromNormalized .horizontalNeg p) (g.fromNormalized .verticalInvDeck p')) :
    ((g.sectors 5).chart (g.fromNormalized .verticalInvDeck p')).1 ≠ 0 ∧ ((g.sectors 5).chart (g.fromNormalized .verticalInvDeck p')).2 ≠ 0 ∧
    g.scaledLogNorm ((g.sectors 5).chart (g.fromNormalized .verticalInvDeck p')).1 = (g.scaledLogNorm (transitionAtInfinity p'.2) + 2000 / 3) / 4 - g.scaledLogNorm p'.1 ∧
    g.scaledLogNorm ((g.sectors 5).chart (g.fromNormalized .verticalInvDeck p')).2 = g.scaledLogNorm (transitionAtInfinity p'.2) + 2000 / 3 ∧
    g.scaledLogNorm ((g.sectors 5).chart (g.fromNormalized .verticalInvDeck p')).1 = -(g.scaledLogNorm p.2 + 1000 / 3) ∧
    g.scaledLogNorm ((g.sectors 5).chart (g.fromNormalized .verticalInvDeck p')).2 = g.scaledLogNorm p.1 - (g.scaledLogNorm p.2 + 1000 / 3) := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨vi', -, hw, e1, e2, -, r2⟩ := E.logNorm_eq_of_isCornerZeroInfinity hp.2.2 hp'.2.2 hc
  have hP' := (E.ne_zero_and_norm_lt_of_mem_verticalTubeDomain hp'.2.2).1
  obtain ⟨t1, t2, -⟩ := logNorm_fst_fromNormalized_horizontalNeg_and_norm_snd E n1 m0 m1
  rw [t2] at hw
  have hl : logNorm (g.fromNormalized .horizontalNeg p).2 = logNorm p.2 := logNorm_eq_of_norm_eq t2
  rw [hl] at e2
  rw [t1, E.logNorm_cutoffOneSub_eq_of_inv_le_norm (E.inv_cutoffRadius_le_norm_inv_of_norm_lt_tubeRadius m0 hw), logNorm_inv] at e1 r2
  rw [sectors_five_chart]
  simp only [fromNormalized_verticalInvDeck] at e1 e2 r2 vi' hP' ⊢
  rw [logNorm_mul_exp_neckProfileAtInfinity n2] at e2
  have k2 : logNorm (-transitionAtInfinity p'.2 / g.expNegTwoThirdsDepth) = logNorm (transitionAtInfinity p'.2) + 2 * g.depth / 3 := by
    rw [logNorm_div_expNegTwoThirdsDepth (neg_ne_zero.mpr vi'), logNorm_neg]
  refine ⟨neg_expNegDepth_div_ne_zero hP', div_ne_zero (neg_ne_zero.mpr vi') expNegTwoThirdsDepth_ne_zero, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [E.scaledLogNorm_eq, logNorm_neg_expNegDepth_div_mul hP', k2, logNorm_mul_exp_neckProfileAtInfinity n2]; have := E.depth_pos
    field_simp; linarith
end StandingAssumptions
end MonopoleEquations.NeighborTubeCompatibility
