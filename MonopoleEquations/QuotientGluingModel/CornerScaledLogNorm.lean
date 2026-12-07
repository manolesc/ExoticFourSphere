import MonopoleEquations.QuotientGluingModel.CornerLogNormValues
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeighborTubeCompatibility
open MonopoleEquations.BubbleGluing

variable {g : GluingData}
namespace StandingAssumptions
variable (E : StandingAssumptions g)
include E
lemma norm_le_cutoffRadius_of_norm_lt_tubeRadius {w : ℂ} (h : ‖w‖ < tubeRadius g.params) : ‖w‖ ≤ cutoffRadius := by
  have := E.tubeRadius_lt_inv_ten_pow_twelve; unfold cutoffRadius; linarith
lemma inv_cutoffRadius_le_norm_inv_of_norm_lt_tubeRadius {w : ℂ} (h0 : w ≠ 0) (h : ‖w‖ < tubeRadius g.params) : cutoffRadius⁻¹ ≤ ‖w⁻¹‖ := by
  have := E.tubeRadius_lt_inv_ten_pow_twelve; unfold cutoffRadius; rw [norm_inv]
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr h0
  rw [le_inv_comm₀ (by norm_num) hp]; norm_num; linarith
lemma ne_zero_and_ne_one_of_mem_normalizedTubeDomain {p : ComplexTwoSpace} {D : TubeFace} (hp : p ∈ g.normalizedTubeDomain D) : p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 :=
  ⟨E.from_normalized.fst_ne_zero_of_mem_normalizedTubeDomain D p hp, hp.1, hp.2.1⟩

lemma scaledLogNorm_of_isCornerZeroInfinity_horizontal_verticalDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontal) (hp' : p' ∈ g.normalizedTubeDomain .verticalDeck)
    (hc : IsCornerZeroInfinity (g.fromNormalized .horizontal p) (g.fromNormalized .verticalDeck p')) :
    g.scaledLogNorm p'.1 = g.scaledLogNorm p.2 + 500 ∧ g.scaledLogNorm p.1 = g.scaledLogNorm (transitionAtInfinity p'.2) + 1000 := by
  obtain ⟨n1, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨-, -, -, e1, e2, r1, -⟩ := E.logNorm_eq_of_isCornerZeroInfinity hp.2.2 hp'.2.2 hc
  simp only [fromNormalized_horizontal, fromNormalized_verticalDeck] at e1 e2 r1
  rw [logNorm_mul_expNegDepth n1] at e1; rw [logNorm_mul_exp_neckProfileAtZero n2] at e2
  simp only [E.scaledLogNorm_eq]; have := E.depth_pos
  constructor <;> field_simp <;> linarith
lemma scaledLogNorm_of_isCornerZeroInfinity_horizontalNegDeck_verticalInv {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNegDeck) (hp' : p' ∈ g.normalizedTubeDomain .verticalInv)
    (hc : IsCornerZeroInfinity (g.fromNormalized .horizontalNegDeck p) (g.fromNormalized .verticalInv p')) :
    g.scaledLogNorm p'.1 = g.scaledLogNorm p.2 + 500 ∧ g.scaledLogNorm p.1 = g.scaledLogNorm (transitionAtInfinity p'.2) + 1000 := by
  obtain ⟨n1, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨-, -, -, e1, e2, r1, -⟩ := E.logNorm_eq_of_isCornerZeroInfinity hp.2.2 hp'.2.2 hc
  simp only [fromNormalized_horizontalNegDeck, fromNormalized_verticalInv] at e1 e2 r1
  rw [logNorm_mul_expNegDepth n1] at e1; rw [logNorm_mul_exp_neckProfileAtZero n2] at e2
  simp only [E.scaledLogNorm_eq]; have := E.depth_pos
  constructor <;> field_simp <;> linarith
lemma scaledLogNorm_of_isCornerZeroInfinity_horizontalDeck_vertical {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (hp' : p' ∈ g.normalizedTubeDomain .vertical)
    (hc : IsCornerZeroInfinity (g.fromNormalized .horizontalDeck p) (g.fromNormalized .vertical p')) :
    g.scaledLogNorm p'.1 = g.scaledLogNorm p.2 + 500 ∧ g.scaledLogNorm p.1 = g.scaledLogNorm (transitionAtInfinity p'.2) + 3000 := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨-, -, hw, e1, e2, r1, -⟩ := E.logNorm_eq_of_isCornerZeroInfinity hp.2.2 hp'.2.2 hc
  simp only [fromNormalized_horizontalDeck, fromNormalized_vertical] at e1 e2 r1 hw
  rw [logNorm_mul_expNegDepth_pow_three_div_cutoffOneSub E n1 m0 m1, E.logNorm_cutoffOneSub_eq_zero_of_norm_le m0 (E.norm_le_cutoffRadius_of_norm_lt_tubeRadius hw)] at e1; rw [logNorm_mul_exp_neckProfileAtZero n2] at e2
  simp only [E.scaledLogNorm_eq]; have := E.depth_pos
  constructor <;> field_simp <;> linarith
lemma scaledLogNorm_of_isCornerZeroInfinity_horizontalNeg_verticalInvDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hp' : p' ∈ g.normalizedTubeDomain .verticalInvDeck)
    (hc : IsCornerZeroInfinity (g.fromNormalized .horizontalNeg p) (g.fromNormalized .verticalInvDeck p')) :
    g.scaledLogNorm p'.1 = 3 * (g.scaledLogNorm p.2 + 1000 / 3) / 4 + g.scaledLogNorm p.1 / 4 ∧
      g.scaledLogNorm p.1 = 3 * (g.scaledLogNorm (transitionAtInfinity p'.2) + 2000 / 3) / 4 + g.scaledLogNorm p'.1 := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨-, -, hw, e1, e2, -, r2⟩ := E.logNorm_eq_of_isCornerZeroInfinity hp.2.2 hp'.2.2 hc
  obtain ⟨t1, t2, -⟩ := logNorm_fst_fromNormalized_horizontalNeg_and_norm_snd E n1 m0 m1
  rw [t2] at hw
  have hl : logNorm (g.fromNormalized .horizontalNeg p).2 = logNorm p.2 := logNorm_eq_of_norm_eq t2
  rw [hl] at e2
  rw [t1, E.logNorm_cutoffOneSub_eq_of_inv_le_norm (E.inv_cutoffRadius_le_norm_inv_of_norm_lt_tubeRadius m0 hw), logNorm_inv] at e1 r2
  simp only [fromNormalized_verticalInvDeck] at e1 e2 r2
  rw [logNorm_mul_exp_neckProfileAtInfinity n2] at e2
  simp only [E.scaledLogNorm_eq]; have := E.depth_pos
  constructor <;> field_simp <;> linarith

lemma scaledLogNorm_of_isCornerInfinityZero_horizontal_verticalInv {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontal) (hp' : p' ∈ g.normalizedTubeDomain .verticalInv)
    (hc : IsCornerInfinityZero (g.fromNormalized .horizontal p) (g.fromNormalized .verticalInv p')) :
    g.scaledLogNorm p'.1 = 3 * (1000 / 3 - g.scaledLogNorm p.2) / 4 + g.scaledLogNorm p.1 / 4 ∧
      g.scaledLogNorm p.1 = 3 * (g.scaledLogNorm (transitionAtZero p'.2) + 2000 / 3) / 4 + g.scaledLogNorm p'.1 := by
  obtain ⟨n1, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨-, -, -, e1, e2, r1, -⟩ := E.logNorm_eq_of_isCornerInfinityZero hp.2.2 hp'.2.2 hc
  simp only [fromNormalized_horizontal, fromNormalized_verticalInv] at e1 e2 r1
  rw [logNorm_mul_expNegDepth n1] at e1 r1; rw [logNorm_mul_exp_neckProfileAtZero n2] at e2
  simp only [E.scaledLogNorm_eq]; have := E.depth_pos
  constructor <;> field_simp <;> linarith
lemma scaledLogNorm_of_isCornerInfinityZero_horizontalNegDeck_vertical {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNegDeck) (hp' : p' ∈ g.normalizedTubeDomain .vertical)
    (hc : IsCornerInfinityZero (g.fromNormalized .horizontalNegDeck p) (g.fromNormalized .vertical p')) :
    g.scaledLogNorm p'.1 = 3 * (1000 / 3 - g.scaledLogNorm p.2) / 4 + g.scaledLogNorm p.1 / 4 ∧
      g.scaledLogNorm p.1 = 3 * (g.scaledLogNorm (transitionAtZero p'.2) + 2000 / 3) / 4 + g.scaledLogNorm p'.1 := by
  obtain ⟨n1, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨-, -, -, e1, e2, r1, -⟩ := E.logNorm_eq_of_isCornerInfinityZero hp.2.2 hp'.2.2 hc
  simp only [fromNormalized_horizontalNegDeck, fromNormalized_vertical] at e1 e2 r1
  rw [logNorm_mul_expNegDepth n1] at e1 r1; rw [logNorm_mul_exp_neckProfileAtZero n2] at e2
  simp only [E.scaledLogNorm_eq]; have := E.depth_pos
  constructor <;> field_simp <;> linarith
lemma scaledLogNorm_of_isCornerInfinityZero_horizontalDeck_verticalInvDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (hp' : p' ∈ g.normalizedTubeDomain .verticalInvDeck)
    (hc : IsCornerInfinityZero (g.fromNormalized .horizontalDeck p) (g.fromNormalized .verticalInvDeck p')) :
    g.scaledLogNorm p'.1 = 500 - g.scaledLogNorm p.2 ∧ g.scaledLogNorm p.1 = g.scaledLogNorm (transitionAtZero p'.2) + 3000 := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨-, -, hw, e1, e2, -, r2⟩ := E.logNorm_eq_of_isCornerInfinityZero hp.2.2 hp'.2.2 hc
  simp only [fromNormalized_horizontalDeck, fromNormalized_verticalInvDeck] at e1 e2 r2 hw
  have hl : cutoffRadius⁻¹ ≤ ‖p.2‖ := by
    have := E.inv_cutoffRadius_le_norm_inv_of_norm_lt_tubeRadius (inv_ne_zero m0) hw; rwa [inv_inv] at this
  rw [logNorm_mul_expNegDepth_pow_three_div_cutoffOneSub E n1 m0 m1, E.logNorm_cutoffOneSub_eq_of_inv_le_norm hl] at e1; rw [logNorm_mul_exp_neckProfileAtInfinity n2] at e2
  simp only [E.scaledLogNorm_eq]; have := E.depth_pos
  constructor <;> field_simp <;> linarith
lemma scaledLogNorm_of_isCornerInfinityZero_horizontalNeg_verticalDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hp' : p' ∈ g.normalizedTubeDomain .verticalDeck)
    (hc : IsCornerInfinityZero (g.fromNormalized .horizontalNeg p) (g.fromNormalized .verticalDeck p')) :
    g.scaledLogNorm p'.1 = 3 * (1000 / 3 - g.scaledLogNorm p.2) / 4 + g.scaledLogNorm p.1 / 4 ∧
      g.scaledLogNorm p.1 = 3 * (g.scaledLogNorm (transitionAtZero p'.2) + 2000 / 3) / 4 + g.scaledLogNorm p'.1 := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨-, -, hw, e1, e2, r1, -⟩ := E.logNorm_eq_of_isCornerInfinityZero hp.2.2 hp'.2.2 hc
  obtain ⟨t1, t2, -⟩ := logNorm_fst_fromNormalized_horizontalNeg_and_norm_snd E n1 m0 m1
  rw [norm_inv, t2, ← norm_inv] at hw
  have hl : logNorm (g.fromNormalized .horizontalNeg p).2 = logNorm p.2 := logNorm_eq_of_norm_eq t2
  rw [hl] at e1 e2 r1
  rw [t1, E.logNorm_cutoffOneSub_eq_zero_of_norm_le (inv_ne_zero m0) (E.norm_le_cutoffRadius_of_norm_lt_tubeRadius hw)] at e1 r1
  simp only [fromNormalized_verticalDeck] at e1 e2 r1
  rw [logNorm_mul_exp_neckProfileAtZero n2] at e2
  simp only [E.scaledLogNorm_eq]; have := E.depth_pos
  constructor <;> field_simp <;> linarith
end StandingAssumptions
end MonopoleEquations.NeighborTubeCompatibility
