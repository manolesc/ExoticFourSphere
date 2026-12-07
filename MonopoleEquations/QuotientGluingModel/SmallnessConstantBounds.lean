import MonopoleEquations.QuotientGluingModel.ExpNegDepthEstimates
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing Complex

noncomputable section
namespace MonopoleEquations.TubeChartOpenDomains
variable {g : GluingData}

def smallnessConstant (g : GluingData) : ℝ := Real.exp (-3 * g.depth) * Real.exp (-1050 * g.heightUnit) / 4

lemma heightUnit_pos (P : g.CutoffProfileProperties) : 0 < g.heightUnit := by unfold GluingData.heightUnit; linarith [P.depth_ge]

lemma exp_neg_mul_heightUnit_le_one (P : g.CutoffProfileProperties) : Real.exp (-1050 * g.heightUnit) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [heightUnit_pos P])

lemma smallnessConstant_le_exp_mul_exp_div_four (P : g.CutoffProfileProperties) {a : ℝ} (ha : -3 * g.depth ≤ a) : smallnessConstant g ≤ Real.exp a * Real.exp (-1050 * g.heightUnit) / 4 := by
  unfold smallnessConstant
  have := Real.exp_le_exp.2 ha
  have h2 := (Real.exp_pos (-1050 * g.heightUnit)).le
  gcongr

lemma smallnessConstant_le_exp_neg_depth_div_two (P : g.CutoffProfileProperties) : smallnessConstant g ≤ Real.exp (-g.depth / 2) / 2 := by
  have h := smallnessConstant_le_exp_mul_exp_div_four P (a := -g.depth / 2) (by linarith [P.depth_ge])
  have := exp_neg_mul_heightUnit_le_one P
  have h3 := (Real.exp_pos (-g.depth / 2)).le
  nlinarith

lemma smallnessConstant_le_expNegDepth (P : g.CutoffProfileProperties) : smallnessConstant g ≤ g.expNegDepth := by
  have h := smallnessConstant_le_exp_mul_exp_div_four P (a := -g.depth) (by linarith [P.depth_ge])
  have := exp_neg_mul_heightUnit_le_one P
  have h3 := (Real.exp_pos (-g.depth)).le
  unfold GluingData.expNegDepth; nlinarith

lemma expNegDepth_pow_three : g.expNegDepth ^ 3 = Real.exp (-3 * g.depth) := by
  unfold GluingData.expNegDepth; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma smallnessConstant_le_expNegDepth_pow_three_div_four (P : g.CutoffProfileProperties) : smallnessConstant g ≤ g.expNegDepth ^ 3 / 4 := by
  rw [expNegDepth_pow_three]; unfold smallnessConstant
  have := exp_neg_mul_heightUnit_le_one P
  have h3 := (Real.exp_pos (-3 * g.depth)).le
  nlinarith

lemma smallnessConstant_le_expNegDepth_mul_half (P : g.CutoffProfileProperties) {x : ℝ} (hx : Real.exp (-1050 * g.heightUnit) / 2 ≤ x) : smallnessConstant g ≤ g.expNegDepth * (x / 2) := by
  have h := smallnessConstant_le_exp_mul_exp_div_four P (a := -g.depth) (by linarith [P.depth_ge])
  have h3 := (Real.exp_pos (-g.depth)).le
  unfold GluingData.expNegDepth; nlinarith

lemma scaledLogNorm_localCoordAtOne_ge_of_horizontalNeg (Nb : g.TubeNeighborProperties) {q : ComplexTwoSpace} (hq : q ∈ g.normalizedTubeDomain .horizontalNeg) (hu : g.normalizedTubeChart .horizontalNeg q ∈ g.setOfLogRadiusGe (-50)) :
    -1050 ≤ g.scaledLogNorm (localCoordAtOne q.2) := by
  have : -50 ≤ g.neighborOffset .horizontalNeg 2 q.2 := by
    by_cases he : g.neighborOffset .horizontalNeg 2 q.2 < 100
    · obtain ⟨p'', hp'', heq⟩ := Nb.exists_normalizedTubeChart_neighbor_eq .horizontalNeg 2 q hq he
      have h1 := hu.2 _ p'' hp'' heq
      obtain ⟨j, hj, hlr, -⟩ := Nb.neighbor_of_normalizedTubeChart_eq .horizontalNeg (neighbor .horizontalNeg 2) (by decide) q hq p'' hp'' heq.symm
      fin_cases j
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · simp [neighborLogRadius] at hlr; linarith
    · linarith
  simp [GluingData.neighborOffset] at this; linarith

lemma norm_mul_smallnessConstant_le_relativeNormalSize (P : g.CutoffProfileProperties) (Nb : g.TubeNeighborProperties) (B : BasicCutoffProperties) (hc0 : 0 < g.params.cutoffRadius) (hc4 : g.params.cutoffRadius < 1 / 1000)
    (D : TubeFace) {q : ComplexTwoSpace} (hq : q ∈ g.normalizedTubeDomain D) (hu : g.normalizedTubeChart D q ∈ g.setOfLogRadiusGe (-50)) :
    ‖q.1‖ * smallnessConstant g ≤ relativeNormalSize g.params D (g.fromNormalized D q) := by
  have hw0 : q.2 ≠ 0 := hq.1
  have hw1 : q.2 ≠ 1 := hq.2.1
  have hn := norm_nonneg q.1
  cases D
  · exact (mul_le_mul_of_nonneg_left (smallnessConstant_le_exp_neg_depth_div_two P) hn).trans (norm_mul_exp_neg_depth_le_div_sqrt_interpolatedNorm P B hc0 hc4 hw1 (neckProfileAtZero_le_smoothRamp_div_four P _))
  · exact (mul_le_mul_of_nonneg_left (smallnessConstant_le_exp_neg_depth_div_two P) hn).trans (norm_mul_exp_neg_depth_le_div_sqrt_interpolatedNorm P B hc0 hc4 hw1 (neckProfileAtZero_le_smoothRamp_div_four P _))
  · exact (mul_le_mul_of_nonneg_left (smallnessConstant_le_exp_neg_depth_div_two P) hn).trans (norm_mul_exp_neg_depth_le_div_sqrt_interpolatedNorm P B hc0 hc4 hw1 (neckProfileAtZero_le_smoothRamp_div_four P _))
  · exact (mul_le_mul_of_nonneg_left (smallnessConstant_le_exp_neg_depth_div_two P) hn).trans (norm_mul_exp_neg_depth_le_div_sqrt_interpolatedNorm P B hc0 hc4 hw1 (neckProfileAtInfinity_le_smoothRamp_div_four P _))
  · exact (mul_le_mul_of_nonneg_left (smallnessConstant_le_expNegDepth P) hn).trans norm_mul_expNegDepth_le_mul_max_one_norm
  · exact ((mul_le_mul_of_nonneg_left (smallnessConstant_le_expNegDepth_pow_three_div_four P) hn).trans (le_of_eq (by ring))).trans (norm_mul_expNegDepth_pow_three_le_div_cutoffOneSub P hw0 hw1)
  · have hx := exp_neg_mul_heightUnit_div_two_le_norm_sub_one (heightUnit_pos P) hw1 (scaledLogNorm_localCoordAtOne_ge_of_horizontalNeg Nb hq hu)
    exact ((mul_le_mul_of_nonneg_left (smallnessConstant_le_expNegDepth_mul_half P hx) hn).trans (le_of_eq (by ring))).trans
      (norm_mul_expNegDepth_mul_norm_sub_one_le P hw0 (g.twists.radialTwist (logNorm q.2) / 2) (g.twists.radialTwist (logNorm q.2)))
  · exact (mul_le_mul_of_nonneg_left (smallnessConstant_le_expNegDepth P) hn).trans norm_mul_expNegDepth_le_mul_max_one_norm

end MonopoleEquations.TubeChartOpenDomains
