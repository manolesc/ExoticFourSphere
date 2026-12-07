import MonopoleEquations.QuotientGluingModel.SmoothRampProfileBounds
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeighborTubeCompatibility
open MonopoleEquations.BubbleGluing

variable {g : GluingData}
lemma exp_mul_exp_mul_exp_mul_exp (a b c d : ℝ) : Real.exp a * Real.exp b * Real.exp c * Real.exp d = Real.exp (a + b + c + d) := by
  simp [Real.exp_add]
lemma norm_expNegDepth : ‖(g.expNegDepth : ℂ)‖ = Real.exp (-g.depth) := by
  unfold GluingData.expNegDepth; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
lemma norm_expNegDepth_pow_three : ‖(g.expNegDepth : ℂ) ^ 3‖ = Real.exp (-3 * g.depth) := by
  rw [norm_pow, norm_expNegDepth, ← Real.exp_nat_mul]; congr 1; push_cast; ring
namespace StandingAssumptions
variable (E : StandingAssumptions g)
include E
lemma one_le_exp_mul_depth_div (a : ℝ) (ha : 0 ≤ a) : 1 ≤ Real.exp (a * g.depth / 1000) :=
  Real.one_le_exp (by have := E.depth_pos; positivity)

lemma mem_verticalTubeDomain_neckProfileAtZero {p : ComplexTwoSpace} (hp1 : p.1 ≠ 0) (hf0 : p.2 ≠ 0) (hf1 : p.2 ≠ 1) (hl : g.scaledLogNorm p.1 < 50)
    (h0 : -100 < g.scaledLogNorm (transitionAtZero p.2) + 2000 / 3) (h2 : -100 < g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3) :
    (p.1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero p.2) : ℝ) : ℂ), p.2) ∈ verticalTubeDomain g.params :=
  E.mem_verticalTubeDomain_of_profile_bounds hp1 hl hf0 hf1
    (fun _ => by
      have := E.smoothRamp_sub_div_four_le_depth_div_five (a := transitionAtZero p.2) (b := localCoordAtOne p.2) (E.mul_depth_div_lt_logNorm_of_lt_scaledLogNorm (by linarith : -(2300 / 3) < g.scaledLogNorm (transitionAtZero p.2)))
      unfold neckProfileAtZero; linarith)
    (fun h => by
      have := E.smoothRamp_sub_div_four_le_of_one_le_norm (a := transitionAtZero p.2) (b := localCoordAtOne p.2) (norm_bounds_of_norm_sub_one_lt (by linarith [E.cutoffRadius_lt])).2.1
      unfold neckProfileAtZero; linarith)
    (E.mul_depth_div_lt_logNorm_of_lt_scaledLogNorm (by linarith))
lemma mem_verticalTubeDomain_neckProfileAtInfinity {p : ComplexTwoSpace} (hp1 : p.1 ≠ 0) (hf0 : p.2 ≠ 0) (hf1 : p.2 ≠ 1) (hl : g.scaledLogNorm p.1 < 50)
    (h1 : -100 < g.scaledLogNorm (transitionAtInfinity p.2) + 2000 / 3) (h2 : -100 < g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3) :
    (p.1 * ((Real.exp (-g.depth / 2 - neckProfileAtInfinity p.2) : ℝ) : ℂ), p.2) ∈ verticalTubeDomain g.params :=
  E.mem_verticalTubeDomain_of_profile_bounds hp1 hl hf0 hf1
    (fun _ => by
      have := E.smoothRamp_sub_div_four_le_depth_div_five (a := transitionAtInfinity p.2) (b := localCoordAtOne p.2) (E.mul_depth_div_lt_logNorm_of_lt_scaledLogNorm (by linarith : -(2300 / 3) < g.scaledLogNorm (transitionAtInfinity p.2)))
      unfold neckProfileAtInfinity; linarith)
    (fun h => by
      have := E.smoothRamp_sub_div_four_le_of_one_le_norm (a := transitionAtInfinity p.2) (b := localCoordAtOne p.2) (norm_bounds_of_norm_sub_one_lt (by linarith [E.cutoffRadius_lt])).2.2
      unfold neckProfileAtInfinity; linarith)
    (E.mul_depth_div_lt_logNorm_of_lt_scaledLogNorm (by linarith))

lemma mul_expNegDepth_mem_horizontalTubeDomain {p : ComplexTwoSpace} (hp1 : p.1 ≠ 0) (h0 : p.2 ≠ 0) (h1 : p.2 ≠ 1) (hl : g.scaledLogNorm p.1 < 50)
    (hw : -100 < 1000 / 3 - g.scaledLogNorm p.2) : (p.1 * (g.expNegDepth : ℂ), p.2) ∈ horizontalTubeDomain g.params := by
  refine ⟨mul_ne_zero hp1 expNegDepth_ne_zero, ?_, h0, h1⟩
  have a := E.norm_lt_exp_of_scaledLogNorm_lt hp1 hl
  have b := E.norm_lt_exp_of_scaledLogNorm_lt h0 (by linarith : g.scaledLogNorm p.2 < 1300 / 3)
  have hm : max 1 ‖p.2‖ ≤ Real.exp (1300 / 3 * g.depth / 1000) := max_le (E.one_le_exp_mul_depth_div _ (by norm_num)) b.le
  simp only
  rw [norm_mul, norm_expNegDepth]
  calc ‖p.1‖ * Real.exp (-g.depth) * max 1 ‖p.2‖
      ≤ Real.exp (50 * g.depth / 1000) * Real.exp (-g.depth) * Real.exp (1300 / 3 * g.depth / 1000) * Real.exp 0 := by
        rw [Real.exp_zero, mul_one]; gcongr
    _ = 1 * Real.exp ((50 / 1000 - 1 + 1300 / 3000) * g.depth) := by rw [exp_mul_exp_mul_exp_mul_exp, one_mul]; congr 1; ring
    _ < tubeRadius g.params := E.mul_exp_mul_depth_lt_tubeRadius (by norm_num) (by norm_num)

lemma exp_div_two_le_norm_sub_one {w : ℂ} (h1 : w ≠ 1) (hX : -1100 < g.scaledLogNorm (localCoordAtOne w)) :
    Real.exp (-1100 * g.depth / 1000) / 2 ≤ ‖w - 1‖ := by
  have he : Real.exp (-1100 * g.depth / 1000) ≤ 1 := Real.exp_le_one_iff.mpr (by have := E.depth_pos; nlinarith)
  by_cases h : 1 ≤ ‖w - 1‖
  · linarith
  · push Not at h
    have hA : ‖w + 1‖ ≥ 2 - ‖w - 1‖ := by
      have := norm_sub_le (w + 1) (w - 1); rw [show (w + 1) - (w - 1) = (2 : ℂ) by ring] at this
      simp at this; linarith
    have hw1 : w + 1 ≠ 0 := by intro e; rw [e] at hA; simp at hA; linarith
    have hX0 : localCoordAtOne w ≠ 0 := by
      unfold localCoordAtOne; exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h1)) hw1
    have hg := E.exp_lt_norm_of_lt_scaledLogNorm hX0 hX
    have hle : ‖localCoordAtOne w‖ ≤ 2 * ‖w - 1‖ := by
      unfold localCoordAtOne; rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hw1), norm_mul]; simp
      nlinarith [norm_nonneg (w - 1)]
    linarith

lemma mul_expNegDepth_pow_three_div_mem_horizontalTubeDomain {p : ComplexTwoSpace} (hp1 : p.1 ≠ 0) (h0 : p.2 ≠ 0) (h1 : p.2 ≠ 1) (hl : g.scaledLogNorm p.1 < 50)
    (hw : -100 < 500 - g.scaledLogNorm p.2) (hX : -100 < g.scaledLogNorm (localCoordAtOne p.2) + 1000) :
    (p.1 * (g.expNegDepth : ℂ) ^ 3 / cutoffOneSubAtThreePoints p.2, p.2) ∈ horizontalTubeDomain g.params := by
  have hpp := E.cutoff_profile.cutoffOneSub_ne_zero _ h0 h1
  refine ⟨div_ne_zero (mul_ne_zero hp1 (pow_ne_zero 3 expNegDepth_ne_zero)) hpp, ?_, h0, h1⟩
  have a := E.norm_lt_exp_of_scaledLogNorm_lt hp1 hl
  have b := E.norm_lt_exp_of_scaledLogNorm_lt h0 (by linarith : g.scaledLogNorm p.2 < 600)
  have hm : max 1 ‖p.2‖ ≤ Real.exp (600 * g.depth / 1000) := max_le (E.one_le_exp_mul_depth_div _ (by norm_num)) b.le
  have hw1 := E.exp_div_two_le_norm_sub_one h1 (by linarith : -1100 < g.scaledLogNorm (localCoordAtOne p.2))
  have hs := (E.cutoff_profile.norm_cutoffOneSub_comparable p.2 h0).1
  rw [norm_sub_rev] at hs
  have hppl : Real.exp (-1100 * g.depth / 1000) / 4 ≤ ‖cutoffOneSubAtThreePoints p.2‖ := by linarith
  have hinv : ‖cutoffOneSubAtThreePoints p.2‖⁻¹ ≤ 4 * Real.exp (1100 * g.depth / 1000) := by
    rw [inv_le_comm₀ (norm_pos_iff.mpr hpp) (by positivity)]
    calc (4 * Real.exp (1100 * g.depth / 1000))⁻¹ = Real.exp (-1100 * g.depth / 1000) / 4 := by
          rw [mul_inv, ← Real.exp_neg]; ring_nf
      _ ≤ ‖cutoffOneSubAtThreePoints p.2‖ := hppl
  simp only
  rw [norm_div, norm_mul, norm_expNegDepth_pow_three, div_eq_mul_inv]
  calc ‖p.1‖ * Real.exp (-3 * g.depth) * ‖cutoffOneSubAtThreePoints p.2‖⁻¹ * max 1 ‖p.2‖
      ≤ Real.exp (50 * g.depth / 1000) * Real.exp (-3 * g.depth) * (4 * Real.exp (1100 * g.depth / 1000)) *
          Real.exp (600 * g.depth / 1000) := by gcongr
    _ = 4 * (Real.exp (50 * g.depth / 1000) * Real.exp (-3 * g.depth) * Real.exp (1100 * g.depth / 1000) *
          Real.exp (600 * g.depth / 1000)) := by ring
    _ = 4 * Real.exp ((50 / 1000 - 3 + 1100 / 1000 + 600 / 1000) * g.depth) := by rw [exp_mul_exp_mul_exp_mul_exp]; congr 2; ring
    _ < tubeRadius g.params := E.mul_exp_mul_depth_lt_tubeRadius (by norm_num) (by norm_num)

lemma fromNormalized_horizontalNeg_mem_horizontalTubeDomain {p : ComplexTwoSpace} (hp1 : p.1 ≠ 0) (h0 : p.2 ≠ 0) (h1 : p.2 ≠ 1) (hl : g.scaledLogNorm p.1 < 50)
    (hw0 : -100 < g.scaledLogNorm p.2 + 1000 / 3) (hw1 : -100 < 1000 / 3 - g.scaledLogNorm p.2) :
    g.fromNormalized .horizontalNeg p ∈ horizontalTubeDomain g.params := by
  obtain ⟨t1, t2, t3⟩ := logNorm_fst_fromNormalized_horizontalNeg_and_norm_snd E hp1 h0 h1
  have hi0 : p.2⁻¹ ≠ 0 := inv_ne_zero h0
  have hpp : cutoffOneSubAtThreePoints p.2⁻¹ ≠ 0 := E.cutoff_profile.cutoffOneSub_ne_zero _ hi0 (by intro e; exact h1 (inv_eq_one.mp e))
  refine ⟨?_, ?_, t3, ?_⟩
  · show p.1 * g.expNegDepth * cutoffOneSubAtThreePoints p.2⁻¹ * exp (-(g.twists.radialTwist (logNorm p.2) / 2 : ℝ) * I) ≠ 0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hp1 expNegDepth_ne_zero) hpp) (exp_neg_mul_I_ne_zero _)
  · have a := E.norm_lt_exp_of_scaledLogNorm_lt hp1 hl
    have b := E.norm_lt_exp_of_scaledLogNorm_lt h0 (by linarith : g.scaledLogNorm p.2 < 1300 / 3)
    have hinv : g.scaledLogNorm p.2⁻¹ < 1300 / 3 := by
      have e : g.scaledLogNorm p.2⁻¹ = -g.scaledLogNorm p.2 := by rw [E.scaledLogNorm_eq, E.scaledLogNorm_eq, logNorm_inv]; ring
      rw [e]; linarith
    have b' := E.norm_lt_exp_of_scaledLogNorm_lt hi0 hinv
    have hone := E.one_le_exp_mul_depth_div (1300 / 3) (by norm_num)
    have hm : max 1 ‖(g.fromNormalized .horizontalNeg p).2‖ ≤ Real.exp (1300 / 3 * g.depth / 1000) := by
      rw [t2]; exact max_le hone b.le
    have hs := (E.cutoff_profile.norm_cutoffOneSub_comparable p.2⁻¹ hi0).2
    have h1w : ‖1 - p.2⁻¹‖ ≤ 2 * Real.exp (1300 / 3 * g.depth / 1000) := by
      have := norm_sub_le (1 : ℂ) p.2⁻¹; simp at this
      rw [← norm_inv] at this; linarith
    have hn1 : ‖(g.fromNormalized .horizontalNeg p).1‖ = ‖p.1‖ * Real.exp (-g.depth) * ‖cutoffOneSubAtThreePoints p.2⁻¹‖ := by
      show ‖p.1 * g.expNegDepth * cutoffOneSubAtThreePoints p.2⁻¹ * exp (-(g.twists.radialTwist (logNorm p.2) / 2 : ℝ) * I)‖ = _
      rw [norm_mul, norm_mul, norm_mul, norm_expNegDepth]
      have : ‖exp (-((g.twists.radialTwist (logNorm p.2) / 2 : ℝ) : ℂ) * I)‖ = 1 := norm_exp_neg_mul_I _
      rw [this, mul_one]
    rw [hn1]
    calc ‖p.1‖ * Real.exp (-g.depth) * ‖cutoffOneSubAtThreePoints p.2⁻¹‖ * max 1 ‖(g.fromNormalized .horizontalNeg p).2‖
        ≤ Real.exp (50 * g.depth / 1000) * Real.exp (-g.depth) * (2 * (2 * Real.exp (1300 / 3 * g.depth / 1000))) *
            Real.exp (1300 / 3 * g.depth / 1000) := by
          gcongr
          linarith
      _ = 4 * (Real.exp (50 * g.depth / 1000) * Real.exp (-g.depth) * Real.exp (1300 / 3 * g.depth / 1000) *
            Real.exp (1300 / 3 * g.depth / 1000)) := by ring
      _ = 4 * Real.exp ((50 / 1000 - 1 + 1300 / 3000 + 1300 / 3000) * g.depth) := by
          rw [exp_mul_exp_mul_exp_mul_exp]; congr 2; ring
      _ < tubeRadius g.params := E.mul_exp_mul_depth_lt_tubeRadius (by norm_num) (by norm_num)
  · intro e
    have hn : ‖p.2‖ = 1 := by rw [← t2, e]; simp
    have hb : |logNorm p.2| ≤ 1 := by unfold logNorm; rw [hn]; simp
    have : (g.fromNormalized .horizontalNeg p).2 = p.2 := by
      show p.2 * exp (-((g.twists.radialTwist (logNorm p.2) : ℝ) : ℂ) * I) = p.2
      rw [g.twists.radialTwist_eq_zero _ hb]; simp
    exact h1 (this ▸ e)
end StandingAssumptions

lemma mem_normalizedTubeDomain_of_bounds (E : StandingAssumptions g) : ∀ D (p : ComplexTwoSpace), p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → |g.scaledLogNorm p.1| < 50 →
    (∀ j, -100 < g.neighborOffset D j p.2) → p ∈ g.normalizedTubeDomain D := by
  intro D p hp1 h0 h1 habs her
  have hl : g.scaledLogNorm p.1 < 50 := (abs_lt.mp habs).2
  refine ⟨h0, h1, ?_⟩
  cases D
  · exact E.mem_verticalTubeDomain_neckProfileAtZero hp1 h0 h1 hl (her 0) (her 2)
  · exact E.mem_verticalTubeDomain_neckProfileAtZero hp1 h0 h1 hl (her 0) (her 2)
  · exact E.mem_verticalTubeDomain_neckProfileAtZero hp1 h0 h1 hl (her 0) (her 2)
  · exact E.mem_verticalTubeDomain_neckProfileAtInfinity hp1 h0 h1 hl (her 1) (her 2)
  · exact E.mul_expNegDepth_mem_horizontalTubeDomain hp1 h0 h1 hl (her 1)
  · exact E.mul_expNegDepth_pow_three_div_mem_horizontalTubeDomain hp1 h0 h1 hl (her 1) (her 2)
  · exact E.fromNormalized_horizontalNeg_mem_horizontalTubeDomain hp1 h0 h1 hl (her 0) (her 1)
  · exact E.mul_expNegDepth_mem_horizontalTubeDomain hp1 h0 h1 hl (her 1)
end MonopoleEquations.NeighborTubeCompatibility
