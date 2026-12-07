import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WeightedScaleCompleteness
open WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem one_le_slowWeight [Fact ScaleFunctionsProperties] (z : ℂ) : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1

theorem slowWeight_pos [Fact ScaleFunctionsProperties] (z : ℂ) : 0 < slowWeight z := lt_of_lt_of_le one_pos (one_le_slowWeight z)

theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → W) (z : ℂ) : 0 ≤ scaledJetNormSq k f z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem scaledJetNormSq_mono (f : ℂ → W) (z : ℂ) {k N : ℕ} (h : k ≤ N) : scaledJetNormSq k f z ≤ scaledJetNormSq N f z := by
  unfold scaledJetNormSq
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ => sq_nonneg _

theorem scaledJetNormSq_zero_eq_norm_sq (f : ℂ → W) (z : ℂ) : scaledJetNormSq 0 f z = ‖f z‖ ^ 2 := by
  simp [scaledJetNormSq, norm_iteratedFDeriv_zero]

theorem scaledJetNormSq_congr {f g : ℂ → W} {z : ℂ} (h : f =ᶠ[𝓝 z] g) (k : ℕ) : scaledJetNormSq k f z = scaledJetNormSq k g z := by
  unfold scaledJetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h j).eq_of_nhds]

theorem weighted_scaledJetNormSq_le_of_le [Fact ScaleFunctionsProperties] {k N : ℕ} {q : ℝ} (hk : k ≤ N) (hq : q ≤ N + 4) (f : ℂ → W) (z : ℂ) :
    slowWeight z ^ (2 * q) * scaledJetNormSq k f z ≤ slowWeight z ^ (2 * ((N : ℝ) + 4)) * scaledJetNormSq N f z :=
  mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_slowWeight z) (by linarith)) (scaledJetNormSq_mono f z hk)
    (scaledJetNormSq_nonneg k f z) (Real.rpow_pos_of_pos (slowWeight_pos z) _).le

theorem scaledJetNormSq_le_weighted [Fact ScaleFunctionsProperties] (N : ℕ) (f : ℂ → W) (z : ℂ) :
    scaledJetNormSq N f z ≤ slowWeight z ^ (2 * ((N : ℝ) + 4)) * scaledJetNormSq N f z :=
  le_mul_of_one_le_left (scaledJetNormSq_nonneg N f z) (Real.one_le_rpow (one_le_slowWeight z) (by positivity))

theorem scaledJetNormSq_sub_comm {f g : ℂ → W} (hf : ContDiffOn ℝ ∞ f originComplement) (hg : ContDiffOn ℝ ∞ g originComplement) (k : ℕ)
    {z : ℂ} (hz : z ∈ originComplement) : scaledJetNormSq k (f - g) z = scaledJetNormSq k (g - f) z := by
  have e : f - g = (-1 : ℝ) • (g - f) := by ext w; simp
  rw [e, scaledJetNormSq_smul (show ContDiffOn ℝ ∞ (g - f) originComplement from hg.sub hf) (-1) k hz]
  ring

theorem scaledJetNormSq_sub_le_two_mul_add {f g h : ℂ → W} (hf : ContDiffOn ℝ ∞ f originComplement) (hg : ContDiffOn ℝ ∞ g originComplement)
    (hh : ContDiffOn ℝ ∞ h originComplement) (k : ℕ) {z : ℂ} (hz : z ∈ originComplement) :
    scaledJetNormSq k (f - g) z ≤ 2 * scaledJetNormSq k (f - h) z + 2 * scaledJetNormSq k (h - g) z := by
  have e : f - g = (f - h) + (h - g) := by abel
  rw [e]
  exact scaledJetNormSq_add_le (show ContDiffOn ℝ ∞ (f - h) originComplement from hf.sub hh)
    (show ContDiffOn ℝ ∞ (h - g) originComplement from hh.sub hg) k hz

theorem weightedNormIntegrand_nonneg [Fact ScaleFunctionsProperties] (p : ℝ) (k : ℕ) (f : ℂ → W) (z : ℂ) : 0 ≤ weightedNormIntegrand p k f z := by
  unfold weightedNormIntegrand
  have := (Real.rpow_pos_of_pos (slowWeight_pos z) (2 * p)).le
  have := scaledJetNormSq_nonneg k f z
  positivity

theorem weighted_scaledJetNormSq_le_rpow_neg_four_mul [Fact ScaleFunctionsProperties] (k : ℕ) (f : ℂ → W) (z : ℂ) :
    slowWeight z ^ (2 * (k : ℝ)) * scaledJetNormSq k f z ≤ slowWeight z ^ (-4 : ℝ) * (slowWeight z ^ (2 * ((k : ℝ) + 4)) * scaledJetNormSq k f z) := by
  have e : slowWeight z ^ (2 * (k : ℝ)) = slowWeight z ^ (-4 : ℝ) * slowWeight z ^ (2 * ((k : ℝ) + 2)) := by
    rw [← Real.rpow_add (slowWeight_pos z)]; ring_nf
  rw [e, mul_assoc]
  exact mul_le_mul_of_nonneg_left (weighted_scaledJetNormSq_le_of_le le_rfl (by linarith) f z)
    (Real.rpow_pos_of_pos (slowWeight_pos z) _).le

end WeightedScaleCompleteness
end MonopoleEquations
