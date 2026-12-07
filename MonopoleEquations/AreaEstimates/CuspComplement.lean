import MonopoleEquations.AreaEstimates.NeckCoordinateInequalities
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckGluingCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem mem_cuspComplement_iff [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] (c : ConstantChoice) (hs : 0 < c.initialDepth) (g : GluingData) (hL : 10 < g.depth)
    (hM : c.initialDepth + 1 < 12 / 25 * g.depth) (z : ℂ) :
    z ∈ g.cuspComplement ↔ z ∈ offPunctures g.depth ∧ cuspDepth c g.depth z < g.depth / 2 := by
  have hl4 : (4 : ℝ) ≤ g.depth := by linarith
  have key := forall_latticePoint_iff_latticeReduce hl4 z (fun w => 2 * localCoordAtOne (exp w) ≠ (g.expNegDepth : ℂ) ^ 2 ∧ 2 * localCoordAtOne (exp w) ≠ -(g.expNegDepth : ℂ) ^ 2 ∧
      |g.scaledLogNorm (g.horizontalNegBaseCoord (localCoordAtOne (exp w)))| < 250)
  refine Iff.trans key ?_
  simp only [horizontalNegBaseCoord_localCoordAtOne_exp, GluingData.scaledLogNorm, GluingData.heightUnit, logNorm_conj, abs_div_lt_iff_two_mul_abs_lt (by linarith : (0 : ℝ) < g.depth)]
  show _ ↔ (latticeReduce g.depth z ≠ puncturePos g.depth ∧ latticeReduce g.depth z ≠ -puncturePos g.depth) ∧ _
  rcases lt_or_ge ‖latticeReduce g.depth z‖ (1 / 2) with h1 | h1
  · rw [cuspDepth_of_norm_latticeReduce_lt c hs g.depth z h1, smoothRamp_lt_iff (by positivity) (by linarith)]
    have P := two_mul_localCoordAtOne_exp_ne_sq_iff g hL (by linarith : ‖latticeReduce g.depth z‖ < 1)
    constructor
    · intro H; obtain ⟨a, b, d⟩ := H (by linarith); exact ⟨P.1 ⟨a, b⟩, d⟩
    · rintro ⟨hp, hb⟩ _; exact ⟨(P.2 hp).1, (P.2 hp).2, hb⟩
  · rw [cuspDepth_eq_zero_of_half_le_norm_latticeReduce c g.depth z h1]
    rcases lt_or_ge ‖latticeReduce g.depth z‖ 1 with h2 | h2
    · obtain ⟨m, hp1, hp2⟩ := bound_of_half_le_norm_of_norm_lt_one hL h2 h1
      have P := two_mul_localCoordAtOne_exp_ne_sq_iff g hL h2
      constructor
      · intro _; exact ⟨⟨hp1, hp2⟩, by linarith⟩
      · intro _ _; exact ⟨(P.2 ⟨hp1, hp2⟩).1, (P.2 ⟨hp1, hp2⟩).2, by linarith⟩
    · have ps := norm_puncturePos_le hL
      constructor
      · intro _
        refine ⟨⟨fun h => ?_, fun h => ?_⟩, by linarith⟩
        · rw [h] at h2; linarith [ps.1]
        · rw [h] at h2; linarith [ps.2]
      · intro _ h; linarith

theorem mem_cuspComplementBoundedLog_iff [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] (c : ConstantChoice) (hs : 0 < c.initialDepth) (g : GluingData) (hL : 10 < g.depth)
    (hM : c.initialDepth + 1 < 12 / 25 * g.depth) (z : ℂ) :
    z ∈ g.cuspComplementBoundedLog ↔ z ∈ offPunctures g.depth ∧ cuspDepth c g.depth z ≤ 12 / 25 * g.depth := by
  have hl4 : (4 : ℝ) ≤ g.depth := by linarith
  have key := forall_latticePoint_iff_latticeReduce hl4 z (fun w => |g.scaledLogNorm (g.normalizedBaseCoord w)| ≤ 240)
  show (z ∈ g.cuspComplement ∧ _) ↔ _
  rw [mem_cuspComplement_iff c hs g hL hM z]
  refine (and_congr_right fun _ => key).trans ?_
  simp only [GluingData.normalizedBaseCoord, horizontalNegBaseCoord_localCoordAtOne_exp, GluingData.scaledLogNorm, GluingData.heightUnit, logNorm_conj, abs_div_le_iff_two_mul_abs_le (by linarith : (0 : ℝ) < g.depth)]
  rcases lt_or_ge ‖latticeReduce g.depth z‖ (1 / 2) with h1 | h1
  · rw [cuspDepth_of_norm_latticeReduce_lt c hs g.depth z h1, smoothRamp_le_iff (by positivity) hM]
    have t := smoothRamp_le_self (a := c.initialDepth) (by positivity : (0 : ℝ) ≤ 2 * |FourManifoldQuotient.logNorm (twistCoordOfLog g.depth (latticeReduce g.depth z))|)
    constructor
    · rintro ⟨⟨a, _⟩, d⟩; exact ⟨a, d (by linarith)⟩
    · rintro ⟨a, d⟩; exact ⟨⟨a, by linarith⟩, fun _ => d⟩
  · rw [cuspDepth_eq_zero_of_half_le_norm_latticeReduce c g.depth z h1]
    constructor
    · rintro ⟨⟨a, _⟩, _⟩; exact ⟨a, by linarith⟩
    · rintro ⟨a, _⟩
      refine ⟨⟨a, by linarith⟩, fun h2 => ?_⟩
      have := (bound_of_half_le_norm_of_norm_lt_one hL h2 h1).1; linarith

end MonopoleEquations.NeckGluingCoordinates
