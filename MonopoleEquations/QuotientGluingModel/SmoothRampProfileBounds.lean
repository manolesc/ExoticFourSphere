import MonopoleEquations.QuotientGluingModel.NeighborTubeChartOverlap
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeighborTubeCompatibility
open MonopoleEquations.BubbleGluing

variable {g : GluingData}
namespace StandingAssumptions
variable (E : StandingAssumptions g)
include E
lemma sub_five_le_smoothRamp (s : ℝ) : s - 5 ≤ smoothRampFromFour s := by
  have := (E.cutoff_profile.smoothRamp_nonneg_and_le_max s).1
  by_cases h : 5 ≤ s
  · rw [E.cutoff_profile.smoothRamp_eq_self_of_le s h]; linarith
  · linarith
lemma smoothRamp_le_max_zero (s : ℝ) : smoothRampFromFour s ≤ max s 0 := (E.cutoff_profile.smoothRamp_nonneg_and_le_max s).2
lemma mul_depth_div_lt_logNorm_of_lt_scaledLogNorm {z : ℂ} {a : ℝ} (h : a < g.scaledLogNorm z) : a * g.depth / 1000 < logNorm z := by
  rw [E.scaledLogNorm_eq] at h; have := E.depth_pos
  rw [lt_div_iff₀ this] at h; linarith
lemma exp_lt_norm_of_lt_scaledLogNorm {z : ℂ} {a : ℝ} (hz : z ≠ 0) (h : a < g.scaledLogNorm z) : Real.exp (a * g.depth / 1000) < ‖z‖ := by
  have := E.mul_depth_div_lt_logNorm_of_lt_scaledLogNorm h
  unfold logNorm at this
  rwa [Real.lt_log_iff_exp_lt (norm_pos_iff.mpr hz)] at this
lemma smoothRamp_sub_div_four_le_depth_div_five {a b : ℂ} (hx : -(2300 / 3) * g.depth / 1000 < logNorm a) :
    (smoothRampFromFour (-logNorm a) - smoothRampFromFour (-logNorm b)) / 4 ≤ g.depth / 5 := by
  have h1 := E.smoothRamp_le_max_zero (-logNorm a); have h2 := (E.cutoff_profile.smoothRamp_nonneg_and_le_max (-logNorm b)).1; have := E.depth_pos
  have : max (-logNorm a) 0 ≤ (2300 / 3) * g.depth / 1000 := max_le (by linarith) (by positivity)
  linarith
lemma smoothRamp_sub_div_four_le_of_one_le_norm {a b : ℂ} (ha : 1 ≤ ‖a‖) : (smoothRampFromFour (-logNorm a) - smoothRampFromFour (-logNorm b)) / 4 ≤ (logNorm b + 5) / 4 := by
  rw [E.smoothRamp_neg_logNorm_eq_zero_of_one_le_norm ha]; have := E.sub_five_le_smoothRamp (-logNorm b); linarith
lemma mul_exp_mul_depth_lt_tubeRadius {C α : ℝ} (hC : C ≤ 16) (hα : α ≤ -1 / 100) : C * Real.exp (α * g.depth) < tubeRadius g.params := by
  have hL := E.cutoff_profile.depth_ge; have hd := E.exp_neg_depth_div_lt_tubeRadius
  have h1 : Real.exp (α * g.depth) ≤ Real.exp (-g.depth / 1000) * Real.exp (-(9 * g.depth / 1000)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have h2 : 1 + 9 * g.depth / 1000 ≤ Real.exp (9 * g.depth / 1000) := by
    have := Real.add_one_le_exp (9 * g.depth / 1000); linarith
  have h3 : Real.exp (-(9 * g.depth / 1000)) ≤ 1 / 901 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  have h4 := Real.exp_pos (-g.depth / 1000)
  have h5 := Real.exp_pos (α * g.depth)
  by_cases hC0 : C ≤ 0
  · nlinarith [E.tubeRadius_pos]
  · push Not at hC0
    calc C * Real.exp (α * g.depth) ≤ 16 * (Real.exp (-g.depth / 1000) * Real.exp (-(9 * g.depth / 1000))) := by
          apply mul_le_mul hC h1 h5.le (by norm_num)
      _ ≤ 16 * (Real.exp (-g.depth / 1000) * (1 / 901)) := by gcongr
      _ < Real.exp (-g.depth / 1000) := by nlinarith
      _ < tubeRadius g.params := hd

lemma sqrt_exp_eq_exp_half (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [show Real.exp x = Real.exp (x / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
  exact Real.sqrt_sq (Real.exp_pos _).le

lemma mem_verticalTubeDomain_of_profile_bounds {N f : ℂ} {r : ℝ} (hN : N ≠ 0) (hN' : g.scaledLogNorm N < 50) (hf0 : f ≠ 0) (hf1 : f ≠ 1)
    (hA : g.params.cutoffRadius ≤ ‖f - 1‖ → -r ≤ g.depth / 5)
    (hB : ‖f - 1‖ < g.params.cutoffRadius → -r ≤ (logNorm (localCoordAtOne f) + 5) / 4)
    (hx : -(2300 / 3) * g.depth / 1000 < logNorm (localCoordAtOne f)) :
    (N * ((Real.exp (-g.depth / 2 - r) : ℝ) : ℂ), f) ∈ verticalTubeDomain g.params := by
  have hL := E.cutoff_profile.depth_ge; have hc := E.cutoffRadius_pos; have hc' := E.cutoffRadius_lt
  have hn := E.norm_lt_exp_of_scaledLogNorm_lt hN hN'
  have hne : N * ((Real.exp (-g.depth / 2 - r) : ℝ) : ℂ) ≠ 0 := mul_ne_zero hN (ofReal_exp_ne_zero _)
  refine ⟨hne, ?_, hf0, hf1⟩
  simp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hlt : ‖N‖ * Real.exp (-g.depth / 2 - r) < Real.exp (50 * g.depth / 1000 + (-g.depth / 2 - r)) := by
    rw [Real.exp_add]; exact mul_lt_mul_of_pos_right hn (Real.exp_pos _)
  by_cases h : g.params.cutoffRadius ≤ ‖f - 1‖
  · have hr := hA h
    have hL2 := E.basic_cutoff.half_cutoffRadius_le_interpolatedNorm g.params f hc (by linarith) h
    have hs2 : g.params.cutoffRadius ≤ Real.sqrt (g.params.interpolatedNorm f) := by
      rw [Real.le_sqrt hc.le (by linarith)]; nlinarith
    calc ‖N‖ * Real.exp (-g.depth / 2 - r) < Real.exp (50 * g.depth / 1000 + (-g.depth / 2 - r)) := hlt
      _ ≤ Real.exp (-g.depth / 5) := by apply Real.exp_le_exp.mpr; linarith
      _ < tubeRadius g.params * g.params.cutoffRadius := E.exp_neg_depth_div_five_lt_tubeRadius_mul_cutoffRadius
      _ ≤ tubeRadius g.params * Real.sqrt (g.params.interpolatedNorm f) := by gcongr; exact E.tubeRadius_pos.le
  · push Not at h
    have hr := hB h
    rw [E.interpolatedNorm_eq_norm_localCoordAtOne h.le]
    have hX0 : localCoordAtOne f ≠ 0 := E.localCoordAtOne_ne_zero_of_norm_sub_one_lt hf1 (by linarith)
    have hXp : 0 < ‖localCoordAtOne f‖ := norm_pos_iff.mpr hX0
    have he : ‖localCoordAtOne f‖ = Real.exp (logNorm (localCoordAtOne f)) := (Real.exp_log hXp).symm
    rw [he, E.sqrt_exp_eq_exp_half]
    calc ‖N‖ * Real.exp (-g.depth / 2 - r) < Real.exp (50 * g.depth / 1000 + (-g.depth / 2 - r)) := hlt
      _ ≤ Real.exp (-g.depth / 1000 + logNorm (localCoordAtOne f) / 2) := by apply Real.exp_le_exp.mpr; linarith
      _ = Real.exp (-g.depth / 1000) * Real.exp (logNorm (localCoordAtOne f) / 2) := Real.exp_add _ _
      _ < tubeRadius g.params * Real.exp (logNorm (localCoordAtOne f) / 2) :=
          mul_lt_mul_of_pos_right E.exp_neg_depth_div_lt_tubeRadius (Real.exp_pos _)
end StandingAssumptions
end MonopoleEquations.NeighborTubeCompatibility
