import MonopoleEquations.ControlledCharts.TubeChartFaceChartComparison
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HolomorphicTubeCharts
open MonopoleEquations.BubbleGluing

lemma norm_ofReal_le_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ‖(r : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1

lemma norm_localCoordAtOne_le_one {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 1000) {w : ℂ} (hw : ‖w - 1‖ < 2 * k.cutoffRadius) :
    ‖localCoordAtOne w‖ ≤ 1 := by
  have hp : 1 ≤ ‖w + 1‖ := by
    have := norm_sub_le (w + 1) (w - 1)
    rw [show (w + 1) - (w - 1) = (2 : ℂ) by ring] at this; norm_num at this; linarith
  unfold localCoordAtOne; rw [norm_div, norm_mul, div_le_one (by linarith)]; simp; nlinarith

lemma interpolatedNorm_le_one {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 1000) {w : ℂ} (h : k.cutoffNearOne w ≠ 0) :
    k.interpolatedNorm w ≤ 1 := by
  have hX := norm_localCoordAtOne_le_one hc0 hc1 (norm_sub_one_lt_of_cutoffNearOne_ne_zero hc0 h)
  obtain ⟨a0, a1⟩ := cutoffNearOne_mem_Icc k w
  unfold Parameters.interpolatedNorm; nlinarith

lemma four_mul_add_cutoffNearOne_mul_ne_zero {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 1000) (hdel : tubeRadius k ≤ 1 / 1000) {p : ComplexTwoSpace}
    (hp : p ∈ verticalTubeDomain k) : 4 * p.2 + (k.cutoffNearOne p.2 : ℂ) * p.1 * (1 + p.2) ≠ 0 := by
  by_cases hχ : k.cutoffNearOne p.2 = 0
  · simp only [hχ, Complex.ofReal_zero, zero_mul, add_zero]
    exact mul_ne_zero (by norm_num) hp.2.2.1
  · have hw := norm_sub_one_lt_of_cutoffNearOne_ne_zero hc0 hχ
    have hL := interpolatedNorm_le_one hc0 hc1 hχ
    have hs : Real.sqrt (k.interpolatedNorm p.2) ≤ 1 := Real.sqrt_le_one.mpr hL
    have hν : ‖p.1‖ < 1 / 1000 := by
      have := hp.2.1
      have hd0 : 0 ≤ tubeRadius k := (Real.exp_pos _).le
      nlinarith [Real.sqrt_nonneg (k.interpolatedNorm p.2)]
    obtain ⟨t1, t2⟩ := sub_one_le_norm_sub_one_and_one_sub_le p.2
    obtain ⟨a0, a1⟩ := cutoffNearOne_mem_Icc k p.2
    intro h
    have e : 4 * p.2 = -((k.cutoffNearOne p.2 : ℂ) * p.1 * (1 + p.2)) := by linear_combination h
    have n1 : ‖4 * p.2‖ = 4 * ‖p.2‖ := by rw [norm_mul]; norm_num
    have n2 : ‖(k.cutoffNearOne p.2 : ℂ) * p.1 * (1 + p.2)‖ ≤ 1 * ‖p.1‖ * (1 + ‖p.2‖) := by
      rw [norm_mul, norm_mul]
      have := norm_add_le (1 : ℂ) p.2; rw [norm_one] at this
      gcongr
      exact norm_ofReal_le_one a0 a1
    rw [e, norm_neg] at n1
    nlinarith [norm_nonneg p.1]

lemma norm_cutoffOneSub_le (w : ℂ) : ‖cutoffOneSub w‖ ≤ 1 + ‖w‖ := by
  rw [cutoffOneSub_eq]
  have c1 := Real.smoothTransition.nonneg (2 - 16 / Complex.normSq w)
  have c2 := Real.smoothTransition.le_one (2 - 16 / Complex.normSq w)
  have c3 := Real.smoothTransition.nonneg (2 - 16 * Complex.normSq w)
  have c4 := Real.smoothTransition.le_one (2 - 16 * Complex.normSq w)
  have n1 : ‖((1 - smoothCutoff (16 / Complex.normSq w) : ℝ) : ℂ)‖ ≤ 1 :=
    norm_ofReal_le_one (by unfold smoothCutoff; linarith) (by unfold smoothCutoff; linarith)
  have n2 : ‖((1 - smoothCutoff (16 * Complex.normSq w) : ℝ) : ℂ)‖ ≤ 1 :=
    norm_ofReal_le_one (by unfold smoothCutoff; linarith) (by unfold smoothCutoff; linarith)
  calc _ ≤ ‖((1 - smoothCutoff (16 / Complex.normSq w) : ℝ) : ℂ)‖ +
        ‖((1 - smoothCutoff (16 * Complex.normSq w) : ℝ) : ℂ)‖ * ‖w‖ := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
    _ ≤ 1 + 1 * ‖w‖ := by gcongr
    _ = 1 + ‖w‖ := by ring

lemma norm_horizontalCoefficient_le (k : Parameters) (w : ℂ) : ‖horizontalCoefficient k w‖ ≤ 2 + 3 * ‖w‖ := by
  rw [horizontalCoefficient_eq]
  obtain ⟨a0, a1⟩ := cutoffNearOne_mem_Icc k w
  have n1 : ‖(1 : ℂ) - (k.cutoffNearOne w : ℂ)‖ ≤ 1 := by
    rw [show (1 : ℂ) - (k.cutoffNearOne w : ℂ) = ((1 - k.cutoffNearOne w : ℝ) : ℂ) by push_cast; ring]
    exact norm_ofReal_le_one (by linarith) (by linarith)
  have n2 : ‖(k.cutoffNearOne w : ℂ)‖ ≤ 1 := norm_ofReal_le_one a0 a1
  have n3 : ‖(1 : ℂ) - 2 * w‖ ≤ 1 + 2 * ‖w‖ := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_mul]; norm_num
  have n4 := norm_cutoffOneSub_le w
  calc _ ≤ ‖(1 : ℂ) - (k.cutoffNearOne w : ℂ)‖ * ‖cutoffOneSub w‖ + ‖(k.cutoffNearOne w : ℂ)‖ * ‖(1 : ℂ) - 2 * w‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ 1 * (1 + ‖w‖) + 1 * (1 + 2 * ‖w‖) := by gcongr
    _ = 2 + 3 * ‖w‖ := by ring

lemma two_sub_ne_zero_of_mem_horizontalTubeDomain {k : Parameters} (hdel : tubeRadius k ≤ 1 / 1000) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) :
    2 - p.1 * horizontalCoefficient k p.2 ≠ 0 ∧ 2 - horizontalZCoord k p ≠ 0 := by
  have hm := hp.2.1
  have m1 : 1 ≤ max 1 ‖p.2‖ := le_max_left _ _
  have m2 : ‖p.2‖ ≤ max 1 ‖p.2‖ := le_max_right _ _
  have a0 := norm_nonneg p.1
  have a1 : ‖p.1‖ ≤ 1 / 1000 := by nlinarith
  have a2 : ‖p.1‖ * ‖p.2‖ ≤ 1 / 1000 := by nlinarith
  have hB : ‖p.1 * horizontalCoefficient k p.2‖ ≤ 5 / 1000 := by
    rw [norm_mul]; have := norm_horizontalCoefficient_le k p.2; nlinarith
  have hd : 1 ≤ ‖2 - p.1 * horizontalCoefficient k p.2‖ := by
    have hB' : ‖p.1‖ * ‖horizontalCoefficient k p.2‖ ≤ 5 / 1000 := by rw [← norm_mul]; exact hB
    have := norm_sub_norm_le (2 : ℂ) (p.1 * horizontalCoefficient k p.2); norm_num at this; linarith
  have hd0 : 2 - p.1 * horizontalCoefficient k p.2 ≠ 0 := by
    intro h; rw [h, norm_zero] at hd; linarith
  refine ⟨hd0, ?_⟩
  have hz : ‖horizontalZCoord k p‖ ≤ 4 / 1000 := by
    show ‖4 * p.2 * p.1 / (2 - p.1 * horizontalCoefficient k p.2)‖ ≤ _
    rw [norm_div, div_le_iff₀ (by linarith), norm_mul, norm_mul]; norm_num; nlinarith
  intro h
  have := norm_sub_norm_le (2 : ℂ) (horizontalZCoord k p); rw [h, norm_zero] at this; norm_num at this; linarith

end MonopoleEquations.HolomorphicTubeCharts
