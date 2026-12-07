import MonopoleEquations.QuotientGluingModel.CornerScaledLogNorm
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeighborTubeCompatibility
open MonopoleEquations.BubbleGluing

variable {g : GluingData}
namespace StandingAssumptions
variable (E : StandingAssumptions g)
include E
lemma neckProfiles_eq_of_isCornerIndexTwo {P P' : ComplexTwoSpace} (hP : P ∈ verticalTubeDomain g.params) (hP' : P' ∈ verticalTubeDomain g.params) (hc : IsCornerIndexTwo g.params P P') :
    neckProfileAtZero P.2 = -logNorm (localCoordAtOne P.2) / 4 ∧ neckProfileAtInfinity P.2 = -logNorm (localCoordAtOne P.2) / 4 ∧ neckProfileAtZero P'.2 = -logNorm (localCoordAtOne P'.2) / 4 ∧
      neckProfileAtInfinity P'.2 = -logNorm (localCoordAtOne P'.2) / 4 ∧ logNorm (localCoordAtOne P.2) + logNorm (localCoordAtOne P'.2) = 2 * logNorm P.1 ∧ P.1 = P'.1 := by
  obtain ⟨a1, -, -, a4⟩ := E.ne_zero_and_norm_lt_of_mem_verticalTubeDomain hP
  obtain ⟨-, -, -, b4⟩ := E.ne_zero_and_norm_lt_of_mem_verticalTubeDomain hP'
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hc' := E.cutoffRadius_lt
  obtain ⟨r1, r2⟩ := E.neckProfiles_eq_of_norm_sub_one_lt a4 c1
  obtain ⟨r3, r4⟩ := E.neckProfiles_eq_of_norm_sub_one_lt b4 c2
  refine ⟨r1, r2, r3, r4, ?_, c3⟩
  have x1 := E.localCoordAtOne_ne_zero_of_norm_sub_one_lt a4 (by linarith)
  have x2 := E.localCoordAtOne_ne_zero_of_norm_sub_one_lt b4 (by linarith)
  rw [← logNorm_mul x1 x2, c4]; unfold logNorm; rw [norm_pow, Real.log_pow]; push_cast; ring
lemma logNorm_eq_of_isNodeCorner {P P' : ComplexTwoSpace} (hc : IsNodeCorner g.params P P') :
    logNorm P.1 = logNorm (localCoordAtOne P'.2) ∧ logNorm P'.1 = logNorm (localCoordAtOne P.2) ∧ ‖P.2 - 1‖ ≤ cutoffRadius / 2 ∧ ‖P'.2 - 1‖ ≤ cutoffRadius / 2 := by
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hc' := E.cutoffRadius_lt
  refine ⟨by rw [c3, logNorm_neg], by rw [c4, logNorm_neg], ?_, ?_⟩ <;> unfold cutoffRadius <;> linarith
lemma snd_fromNormalized_horizontalNeg_eq_of_norm_sub_one_lt {p : ComplexTwoSpace} (hp : p.1 ≠ 0) (h0 : p.2 ≠ 0) (h1 : p.2 ≠ 1)
    (h : ‖(g.fromNormalized .horizontalNeg p).2 - 1‖ < g.params.cutoffRadius) : (g.fromNormalized .horizontalNeg p).2 = p.2 := by
  have t2 := (logNorm_fst_fromNormalized_horizontalNeg_and_norm_snd E hp h0 h1).2.1
  have hc' := E.cutoffRadius_lt
  have a := abs_norm_sub_norm_le (g.fromNormalized .horizontalNeg p).2 1
  rw [t2] at a; simp at a
  have ab : |‖p.2‖ - 1| < 1 / 1000 := by linarith
  rw [abs_lt] at ab
  have hx : 0 < ‖p.2‖ := by linarith
  have l1 := Real.log_le_sub_one_of_pos hx
  have l2 := Real.one_sub_inv_le_log_of_pos hx
  have l3 : ‖p.2‖⁻¹ < 2 := by rw [inv_lt_comm₀ hx (by norm_num)]; linarith
  have hb : |logNorm p.2| ≤ 1 := by unfold logNorm; rw [abs_le]; constructor <;> linarith
  show p.2 * exp (-((g.twists.radialTwist (logNorm p.2) : ℝ) : ℂ) * I) = p.2
  rw [g.twists.radialTwist_eq_zero _ hb]; simp

lemma scaledLogNorm_eq_of_isCornerIndexTwo_vertical_verticalDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .vertical) (hp' : p' ∈ g.normalizedTubeDomain .verticalDeck)
    (hc : IsCornerIndexTwo g.params (g.fromNormalized .vertical p) (g.fromNormalized .verticalDeck p')) :
    g.scaledLogNorm p'.1 = g.scaledLogNorm p.1 / 2 + 3 * (g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3) / 8 ∧
      g.scaledLogNorm p.1 = g.scaledLogNorm p'.1 / 2 + 3 * (g.scaledLogNorm (localCoordAtOne p'.2) + 2000 / 3) / 8 := by
  obtain ⟨n1, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨r1, -, r3, -, e1, e2⟩ := E.neckProfiles_eq_of_isCornerIndexTwo hp.2.2 hp'.2.2 hc
  have e3 := congrArg logNorm e2
  simp only [fromNormalized_vertical, fromNormalized_verticalDeck] at r1 r3 e1 e3
  rw [logNorm_mul_exp_neckProfileAtZero n1] at e1 e3; rw [logNorm_mul_exp_neckProfileAtZero n2] at e3
  simp only [E.scaledLogNorm_eq]; have := E.depth_pos
  constructor <;> field_simp <;> linarith
lemma scaledLogNorm_eq_of_isCornerIndexTwo_verticalInvDeck_verticalInv {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInvDeck) (hp' : p' ∈ g.normalizedTubeDomain .verticalInv)
    (hc : IsCornerIndexTwo g.params (g.fromNormalized .verticalInvDeck p) (g.fromNormalized .verticalInv p')) :
    g.scaledLogNorm p'.1 = g.scaledLogNorm p.1 / 2 + 3 * (g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3) / 8 ∧
      g.scaledLogNorm p.1 = g.scaledLogNorm p'.1 / 2 + 3 * (g.scaledLogNorm (localCoordAtOne p'.2) + 2000 / 3) / 8 := by
  obtain ⟨n1, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨-, r2, r3, -, e1, e2⟩ := E.neckProfiles_eq_of_isCornerIndexTwo hp.2.2 hp'.2.2 hc
  have e3 := congrArg logNorm e2
  simp only [fromNormalized_verticalInvDeck, fromNormalized_verticalInv] at r2 r3 e1 e3
  rw [logNorm_mul_exp_neckProfileAtInfinity n1] at e1 e3; rw [logNorm_mul_exp_neckProfileAtZero n2] at e3
  simp only [E.scaledLogNorm_eq]; have := E.depth_pos
  constructor <;> field_simp <;> linarith

lemma scaledLogNorm_eq_of_isNodeCorner_horizontal_horizontalDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontal) (hp' : p' ∈ g.normalizedTubeDomain .horizontalDeck)
    (hc : IsNodeCorner g.params (g.fromNormalized .horizontal p) (g.fromNormalized .horizontalDeck p')) :
    g.scaledLogNorm p'.1 = g.scaledLogNorm (localCoordAtOne p.2) + 2000 + g.scaledLogNorm p.1 ∧ g.scaledLogNorm p.1 = g.scaledLogNorm (localCoordAtOne p'.2) + 1000 := by
  obtain ⟨n1, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  obtain ⟨e1, e2, -, w2⟩ := E.logNorm_eq_of_isNodeCorner hc
  simp only [fromNormalized_horizontal, fromNormalized_horizontalDeck] at e1 e2 w2
  rw [logNorm_mul_expNegDepth n1] at e1
  rw [logNorm_mul_expNegDepth_pow_three_div_cutoffOneSub E n2 m0 m1, E.logNorm_cutoffOneSub_eq_of_norm_sub_one_le (by unfold cutoffRadius at w2 ⊢; linarith)] at e2
  simp only [E.scaledLogNorm_eq]; have := E.depth_pos
  constructor <;> field_simp <;> linarith
lemma scaledLogNorm_eq_of_isNodeCorner_horizontalNegDeck_horizontalNeg {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNegDeck) (hp' : p' ∈ g.normalizedTubeDomain .horizontalNeg)
    (hc : IsNodeCorner g.params (g.fromNormalized .horizontalNegDeck p) (g.fromNormalized .horizontalNeg p')) :
    g.scaledLogNorm p'.1 = g.scaledLogNorm (localCoordAtOne p.2) + 2000 - g.scaledLogNorm p.1 ∧ g.scaledLogNorm p.1 = g.scaledLogNorm (localCoordAtOne p'.2) + 1000 := by
  obtain ⟨n1, -, -⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp; obtain ⟨n2, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp'
  have hw : (g.fromNormalized .horizontalNeg p').2 = p'.2 := E.snd_fromNormalized_horizontalNeg_eq_of_norm_sub_one_lt n2 m0 m1 hc.2.1
  have w3 : ‖p'.2 - 1‖ < g.params.cutoffRadius := hw ▸ hc.2.1
  obtain ⟨e1, e2, -, w2⟩ := E.logNorm_eq_of_isNodeCorner hc
  rw [hw] at e1 w2
  rw [E.from_normalized.fromNormalized_horizontalNeg_of_norm_sub_one_le p' w2] at e2
  simp only [fromNormalized_horizontalNegDeck] at e1 e2
  rw [logNorm_mul_expNegDepth n1] at e1
  have x1 : localCoordAtOne p'.2 ≠ 0 := E.localCoordAtOne_ne_zero_of_norm_sub_one_lt m1 (by linarith [E.cutoffRadius_lt])
  rw [logNorm_mul (mul_ne_zero n2 expNegDepth_ne_zero) x1, logNorm_mul n2 expNegDepth_ne_zero, logNorm_expNegDepth] at e2
  simp only [E.scaledLogNorm_eq]; have := E.depth_pos
  constructor <;> field_simp <;> linarith
end StandingAssumptions
end MonopoleEquations.NeighborTubeCompatibility
