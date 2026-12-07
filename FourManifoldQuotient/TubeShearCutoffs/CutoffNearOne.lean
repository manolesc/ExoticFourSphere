import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open Set Complex Filter
open scoped ContDiff Topology

noncomputable section
namespace FourManifoldQuotient
namespace CutoffNearOne

lemma eventually_isSmall (a : ℝ) (ha : 0 < a) : ∀ᶠ k in smallRadiusThenLargeLength, k.IsSmall a := by
  unfold smallRadiusThenLargeLength
  rw [Filter.eventually_bind]
  have h1 : ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c ∧ c < a := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ha] with c hc hc' using ⟨hc, hc'.2⟩
  filter_upwards [h1] with c hc
  rw [Filter.eventually_map]
  have hpos : 0 < a * c ^ 4 := by have := hc.1; positivity
  filter_upwards [Filter.eventually_gt_atTop (max 0 (tubeRadialLength - Real.log (a * c ^ 4)))] with T hT
  have h0 := le_max_left 0 (tubeRadialLength - Real.log (a * c ^ 4))
  have h2 := le_max_right 0 (tubeRadialLength - Real.log (a * c ^ 4))
  refine ⟨hc.1, hc.2, by simp only; linarith, ?_⟩
  have : tubeRadialLength - T < Real.log (a * c ^ 4) := by linarith
  calc Real.exp (tubeRadialLength - T) < Real.exp (Real.log (a * c ^ 4)) := Real.exp_lt_exp.2 this
    _ = a * c ^ 4 := Real.exp_log hpos

lemma contDiff_smoothCutoff : ContDiff ℝ ∞ smoothCutoff := by
  unfold smoothCutoff
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma smoothCutoff_mem_Icc (t : ℝ) : 0 ≤ smoothCutoff t ∧ smoothCutoff t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma smoothCutoff_eq_one_of_le_one (t : ℝ) (h : t ≤ 1) : smoothCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma smoothCutoff_eq_zero_of_two_le (t : ℝ) (h : 2 ≤ t) : smoothCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma periodSqrt_sq (k : Parameters) (hc : 0 < k.cutoffRadius) : k.periodSqrt ^ 2 = k.period := by
  unfold Parameters.periodSqrt Parameters.period Parameters.gluingParam
  rw [mul_pow, Real.sq_sqrt hc.le, sq, ← Real.exp_add]
  have : -k.neckLength + -k.neckLength = -2 * k.neckLength := by ring
  rw [this]

lemma cutoffNearOne_eq_smoothCutoff (k : Parameters) (w : ℂ) : k.cutoffNearOne w = smoothCutoff (‖w - 1‖ ^ 2 / k.cutoffRadius ^ 2) := by
  simp only [Parameters.cutoffNearOne, Complex.normSq_eq_norm_sq]

lemma contDiff_cutoffNearOne (k : Parameters) : ContDiff ℝ ∞ k.cutoffNearOne := by
  have : k.cutoffNearOne = fun w => smoothCutoff (‖w - 1‖ ^ 2 / k.cutoffRadius ^ 2) := funext (cutoffNearOne_eq_smoothCutoff k)
  rw [this]
  exact contDiff_smoothCutoff.comp (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const _)

lemma cutoffNearOne_mem_Icc (k : Parameters) (w : ℂ) : 0 ≤ k.cutoffNearOne w ∧ k.cutoffNearOne w ≤ 1 := smoothCutoff_mem_Icc _

lemma cutoffNearOne_eq_one_of_norm_sub_one_le (k : Parameters) (w : ℂ) (hc : 0 < k.cutoffRadius) (h : ‖w - 1‖ ≤ k.cutoffRadius) : k.cutoffNearOne w = 1 := by
  rw [cutoffNearOne_eq_smoothCutoff]; apply smoothCutoff_eq_one_of_le_one
  rw [div_le_one (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma cutoffNearOne_eq_zero_of_le_norm_sub_one (k : Parameters) (w : ℂ) (hc : 0 < k.cutoffRadius) (h : 3 / 2 * k.cutoffRadius ≤ ‖w - 1‖) : k.cutoffNearOne w = 0 := by
  rw [cutoffNearOne_eq_smoothCutoff]; apply smoothCutoff_eq_zero_of_two_le
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma norm_sub_one_lt_of_cutoffNearOne_ne_zero (k : Parameters) (w : ℂ) (hc : 0 < k.cutoffRadius) (h : k.cutoffNearOne w ≠ 0) : ‖w - 1‖ < 3 / 2 * k.cutoffRadius := by
  by_contra h'; exact h (cutoffNearOne_eq_zero_of_le_norm_sub_one k w hc (not_lt.1 h'))

lemma cutoffRadius_lt_norm_sub_one_of_cutoffNearOne_ne_one (k : Parameters) (w : ℂ) (hc : 0 < k.cutoffRadius) (h : k.cutoffNearOne w ≠ 1) : k.cutoffRadius < ‖w - 1‖ := by
  by_contra h'; exact h (cutoffNearOne_eq_one_of_norm_sub_one_le k w hc (not_lt.1 h'))

def modelCutoff (z : ℂ) : ℝ := smoothCutoff (‖z‖ ^ 2)

lemma hasCompactSupport_modelCutoff : HasCompactSupport modelCutoff := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2)
  intro z hz
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  unfold modelCutoff; apply smoothCutoff_eq_zero_of_two_le; nlinarith

lemma contDiff_modelCutoff : ContDiff ℝ ∞ modelCutoff := contDiff_smoothCutoff.comp (contDiff_norm_sq ℝ)

lemma cutoffNearOne_eq_modelCutoff (k : Parameters) (hc : 0 < k.cutoffRadius) (w : ℂ) : k.cutoffNearOne w = modelCutoff ((w - 1) / (k.cutoffRadius : ℂ)) := by
  rw [cutoffNearOne_eq_smoothCutoff, modelCutoff, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, div_pow]

lemma exists_abs_sub_cutoffNearOne_le_mul_dist : ∃ C : ℝ, 0 < C ∧ ∀ (k : Parameters), 0 < k.cutoffRadius → ∀ w w',
    |k.cutoffNearOne w - k.cutoffNearOne w'| ≤ C / k.cutoffRadius * ‖w - w'‖ := by
  obtain ⟨K, hK⟩ := contDiff_modelCutoff.lipschitzWith_of_hasCompactSupport hasCompactSupport_modelCutoff (by simp)
  refine ⟨K + 1, by positivity, fun k hc w w' => ?_⟩
  rw [cutoffNearOne_eq_modelCutoff k hc, cutoffNearOne_eq_modelCutoff k hc, ← Real.dist_eq]
  have := hK.dist_le_mul ((w - 1) / (k.cutoffRadius : ℂ)) ((w' - 1) / (k.cutoffRadius : ℂ))
  rw [Complex.dist_eq, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le] at this
  have e : w - 1 - (w' - 1) = w - w' := by ring
  rw [e] at this
  refine this.trans ?_
  rw [mul_div_assoc', div_mul_eq_mul_div]
  gcongr
  linarith

end CutoffNearOne
end FourManifoldQuotient
