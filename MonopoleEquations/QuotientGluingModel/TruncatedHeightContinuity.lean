import MonopoleEquations.QuotientGluingModel.TruncatedHeightVerticalBounds
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient Filter
noncomputable section
namespace MonopoleEquations.TruncatedHeightFunction
open MonopoleEquations.BubbleGluing

lemma continuousAt_scaledLogNorm_comp (g : GluingData) (F : ℂ → ℂ) (w : ℂ) (hF : ContinuousAt F w) (hw : F w ≠ 0) :
    ContinuousAt (fun z => g.scaledLogNorm (F z)) w := by
  have h : ContinuousAt (fun z => Real.log ‖F z‖) w := (hF.norm).log (norm_ne_zero_iff.2 hw)
  exact h.div_const _

lemma continuousAt_max_zero_sub_scaledLogNorm_comp (g : GluingData) (F : ℂ → ℂ) (c : ℝ) (w : ℂ) (hF : ContinuousAt F w) (hw : F w ≠ 0) :
    ContinuousAt (fun z => max 0 (-500 - (g.scaledLogNorm (F z) + c))) w :=
  continuousAt_const.max (continuousAt_const.sub ((continuousAt_scaledLogNorm_comp g F w hF hw).add continuousAt_const))

lemma continuousAt_max_zero_sub_scaledLogNorm_comp_of_eventually (g : GluingData) (hP : g.CutoffProfileProperties) (F : ℂ → ℂ) (c : ℝ) (hc : -500 < c) (w : ℂ)
    (hev : ∀ᶠ z in 𝓝 w, F z = 0 ∨ 1 ≤ ‖F z‖) :
    ContinuousAt (fun z => max 0 (-500 - (g.scaledLogNorm (F z) + c))) w := by
  have hr := heightUnit_pos g hP
  refine (continuousAt_const (y := (0 : ℝ))).congr ?_
  filter_upwards [hev] with z hz
  have : 0 ≤ g.scaledLogNorm (F z) := by
    unfold GluingData.scaledLogNorm logNorm
    rcases hz with h | h
    · rw [h]; simp
    · exact div_nonneg (Real.log_nonneg h) hr.le
  exact (max_eq_left (by linarith)).symm

lemma continuousAt_max_zero_sub_of_eq_scaledLogNorm_comp_add (g : GluingData) (hP : g.CutoffProfileProperties) (F : ℂ → ℂ) (c : ℝ) (hc : -500 < c) (a : ℂ)
    (hF : ∀ w, w ≠ a → ContinuousAt F w) (hne : ∀ w, w ≠ 0 → w ≠ 1 → w ≠ a → F w ≠ 0)
    (hev : ∀ᶠ z in 𝓝 a, F z = 0 ∨ 1 ≤ ‖F z‖) (f : ℂ → ℝ) (hf : ∀ z, f z = g.scaledLogNorm (F z) + c)
    (w : ℂ) (h0 : w ≠ 0) (h1 : w ≠ 1) : ContinuousAt (fun z => max 0 (-500 - f z)) w := by
  have e : (fun z => max 0 (-500 - f z)) = fun z => max 0 (-500 - (g.scaledLogNorm (F z) + c)) := by
    funext z; rw [hf]
  rw [e]
  by_cases ha : w = a
  · subst ha; exact continuousAt_max_zero_sub_scaledLogNorm_comp_of_eventually g hP F c hc w hev
  · exact continuousAt_max_zero_sub_scaledLogNorm_comp g F c w (hF w ha) (hne w h0 h1 ha)

lemma continuousAt_transitionAtZero (w : ℂ) (h : w ≠ 2) : ContinuousAt transitionAtZero w := by
  unfold transitionAtZero
  exact (continuousAt_const.mul continuousAt_id).div (continuousAt_const.sub continuousAt_id)
    (sub_ne_zero.2 (Ne.symm h))

lemma transitionAtZero_ne_zero (w : ℂ) (h0 : w ≠ 0) (h : w ≠ 2) : transitionAtZero w ≠ 0 := by
  unfold transitionAtZero; exact div_ne_zero (mul_ne_zero two_ne_zero h0) (sub_ne_zero.2 (Ne.symm h))

lemma eventually_transitionAtZero_eq_zero_or_one_le_norm : ∀ᶠ z in 𝓝 (2 : ℂ), transitionAtZero z = 0 ∨ 1 ≤ ‖transitionAtZero z‖ := by
  filter_upwards [Metric.ball_mem_nhds (2 : ℂ) one_pos] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  by_cases h : z = 2
  · left; subst h; simp [transitionAtZero]
  · right
    unfold transitionAtZero
    have hd : 0 < ‖(2 : ℂ) - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h))
    have hd1 : ‖(2 : ℂ) - z‖ < 1 := by rw [norm_sub_rev]; exact hz
    have hz1 : 1 ≤ ‖z‖ := by
      have := norm_sub_norm_le (2 : ℂ) (2 - z); simp at this; linarith
    rw [norm_div, le_div_iff₀ hd, norm_mul]; simp only [Complex.norm_ofNat]; linarith

lemma continuousAt_transitionAtInfinity (w : ℂ) (h : w ≠ 1 / 2) : ContinuousAt transitionAtInfinity w := by
  unfold transitionAtInfinity
  refine continuousAt_const.div ((continuousAt_const.mul continuousAt_id).sub continuousAt_const) ?_
  intro h'; apply h; linear_combination h' / 2

lemma transitionAtInfinity_ne_zero (w : ℂ) (h : w ≠ 1 / 2) : transitionAtInfinity w ≠ 0 := by
  unfold transitionAtInfinity; refine div_ne_zero two_ne_zero ?_
  intro h'; apply h; linear_combination h' / 2

lemma eventually_transitionAtInfinity_eq_zero_or_one_le_norm : ∀ᶠ z in 𝓝 (1 / 2 : ℂ), transitionAtInfinity z = 0 ∨ 1 ≤ ‖transitionAtInfinity z‖ := by
  filter_upwards [Metric.ball_mem_nhds (1 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  by_cases h : 2 * z - 1 = 0
  · left; simp [transitionAtInfinity, h]
  · right
    unfold transitionAtInfinity
    have hd : 0 < ‖2 * z - 1‖ := norm_pos_iff.2 h
    have hd1 : ‖2 * z - 1‖ < 1 := by
      have : 2 * z - 1 = 2 * (z - 1 / 2) := by ring
      rw [this, norm_mul]; simp only [Complex.norm_ofNat]; linarith
    rw [norm_div, le_div_iff₀ hd]; simp only [Complex.norm_ofNat]; linarith

lemma continuousAt_localCoordAtOne (w : ℂ) (h : w ≠ -1) : ContinuousAt localCoordAtOne w := by
  unfold localCoordAtOne
  refine (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
    (continuousAt_id.add continuousAt_const) ?_
  intro h'; apply h; linear_combination h'

lemma localCoordAtOne_ne_zero (w : ℂ) (h1 : w ≠ 1) (h : w ≠ -1) : localCoordAtOne w ≠ 0 := by
  intro h'; exact h (eq_neg_one_of_localCoordAtOne_eq_zero w h1 h')

lemma eventually_localCoordAtOne_eq_zero_or_one_le_norm : ∀ᶠ z in 𝓝 (-1 : ℂ), localCoordAtOne z = 0 ∨ 1 ≤ ‖localCoordAtOne z‖ := by
  filter_upwards [Metric.ball_mem_nhds (-1 : ℂ) one_pos] with z hz
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hz
  by_cases h : z + 1 = 0
  · left; simp [localCoordAtOne, h]
  · right
    unfold localCoordAtOne
    have hd : 0 < ‖z + 1‖ := norm_pos_iff.2 h
    have hz1 : 1 ≤ ‖z - 1‖ := by
      have : z - 1 = (z + 1) - 2 := by ring
      rw [this]; have := norm_sub_norm_le (2 : ℂ) (z + 1)
      rw [norm_sub_rev (z + 1)]; simp at this; linarith
    rw [norm_div, le_div_iff₀ hd, norm_mul]; simp only [Complex.norm_ofNat]; linarith

lemma continuousAt_max_zero_sub_of_eq_scaledLogNorm_add (g : GluingData) (c : ℝ) (f : ℂ → ℝ) (hf : ∀ z, f z = g.scaledLogNorm z + c)
    (w : ℂ) (h0 : w ≠ 0) (_h1 : w ≠ 1) : ContinuousAt (fun z => max 0 (-500 - f z)) w := by
  have e : (fun z => max 0 (-500 - f z)) = fun z => max 0 (-500 - (g.scaledLogNorm (id z) + c)) := by
    funext z; rw [hf]; rfl
  rw [e]; exact continuousAt_max_zero_sub_scaledLogNorm_comp g id c w continuousAt_id h0

lemma continuousAt_max_zero_sub_of_eq_sub_scaledLogNorm (g : GluingData) (c : ℝ) (f : ℂ → ℝ) (hf : ∀ z, f z = c - g.scaledLogNorm z)
    (w : ℂ) (h0 : w ≠ 0) (_h1 : w ≠ 1) : ContinuousAt (fun z => max 0 (-500 - f z)) w := by
  have e : (fun z => max 0 (-500 - f z)) = fun z => max 0 (-500 - (c - g.scaledLogNorm (id z))) := by
    funext z; rw [hf]; rfl
  rw [e]
  exact continuousAt_const.max (continuousAt_const.sub (continuousAt_const.sub
    (continuousAt_scaledLogNorm_comp g id w continuousAt_id h0)))

lemma continuousAt_max_zero_sub_neighborOffset (g : GluingData) (hP : g.CutoffProfileProperties) (D : TubeFace) (j : Fin 3) (w : ℂ) (h0 : w ≠ 0) (h1 : w ≠ 1) :
    ContinuousAt (fun z => max 0 (-500 - g.neighborOffset D j z)) w := by
  have S0 := fun c hc => continuousAt_max_zero_sub_of_eq_scaledLogNorm_comp_add g hP transitionAtZero c hc 2 continuousAt_transitionAtZero (fun w a _ b => transitionAtZero_ne_zero w a b) eventually_transitionAtZero_eq_zero_or_one_le_norm (g.neighborOffset D j)
  have Si := fun c hc => continuousAt_max_zero_sub_of_eq_scaledLogNorm_comp_add g hP transitionAtInfinity c hc (1 / 2) continuousAt_transitionAtInfinity (fun w _ _ b => transitionAtInfinity_ne_zero w b) eventually_transitionAtInfinity_eq_zero_or_one_le_norm (g.neighborOffset D j)
  have SX := fun c hc => continuousAt_max_zero_sub_of_eq_scaledLogNorm_comp_add g hP localCoordAtOne c hc (-1) continuousAt_localCoordAtOne (fun w _ a b => localCoordAtOne_ne_zero w a b) eventually_localCoordAtOne_eq_zero_or_one_le_norm (g.neighborOffset D j)
  have SI := fun c => continuousAt_max_zero_sub_of_eq_scaledLogNorm_add g c (g.neighborOffset D j)
  have SN := fun c => continuousAt_max_zero_sub_of_eq_sub_scaledLogNorm g c (g.neighborOffset D j)
  fin_cases j <;> cases D <;> first
    | (refine S0 (2000 / 3) (by norm_num) ?_ w h0 h1; intro z; simp [GluingData.neighborOffset]; done)
    | (refine Si (2000 / 3) (by norm_num) ?_ w h0 h1; intro z; simp [GluingData.neighborOffset]; done)
    | (refine Si 3000 (by norm_num) ?_ w h0 h1; intro z; simp [GluingData.neighborOffset]; done)
    | (refine Si 1000 (by norm_num) ?_ w h0 h1; intro z; simp [GluingData.neighborOffset]; done)
    | (refine S0 3000 (by norm_num) ?_ w h0 h1; intro z; simp [GluingData.neighborOffset]; done)
    | (refine SX (2000 / 3) (by norm_num) ?_ w h0 h1; intro z; simp [GluingData.neighborOffset]; done)
    | (refine SX 2000 (by norm_num) ?_ w h0 h1; intro z; simp [GluingData.neighborOffset]; done)
    | (refine SX 1000 (by norm_num) ?_ w h0 h1; intro z; simp [GluingData.neighborOffset]; done)
    | (refine SI 500 ?_ w h0 h1; intro z; simp [GluingData.neighborOffset]; done)
    | (refine SI (1000 / 3) ?_ w h0 h1; intro z; simp [GluingData.neighborOffset]; done)
    | (refine SN (1000 / 3) ?_ w h0 h1; intro z; simp [GluingData.neighborOffset]; done)
    | (refine SN 500 ?_ w h0 h1; intro z; simp [GluingData.neighborOffset]; done)

lemma continuousOn_truncatedHeight (g : GluingData) (hP : g.CutoffProfileProperties) (D : TubeFace) :
    ContinuousOn (g.truncatedHeight D) {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hp
  apply ContinuousAt.continuousWithinAt
  have hl : ContinuousAt (fun p : ComplexTwoSpace => g.scaledLogNorm p.1) p :=
    ContinuousAt.comp (g := fun z => g.scaledLogNorm z) (continuousAt_scaledLogNorm_comp g id p.1 continuousAt_id h1) continuousAt_fst
  have ht : ∀ j, ContinuousAt (fun p : ComplexTwoSpace => endSlope D j * max 0 (-500 - g.neighborOffset D j p.2)) p := fun j =>
    continuousAt_const.mul (ContinuousAt.comp (g := fun z => max 0 (-500 - g.neighborOffset D j z))
      (continuousAt_max_zero_sub_neighborOffset g hP D j p.2 h2 h3) continuousAt_snd)
  have e : g.truncatedHeight D = fun p : ComplexTwoSpace => g.scaledLogNorm p.1 + (endSlope D 0 * max 0 (-500 - g.neighborOffset D 0 p.2) +
      endSlope D 1 * max 0 (-500 - g.neighborOffset D 1 p.2) + endSlope D 2 * max 0 (-500 - g.neighborOffset D 2 p.2)) := by
    funext q; simp only [GluingData.truncatedHeight, Fin.sum_univ_three]
  rw [e]
  exact hl.add (((ht 0).add (ht 1)).add (ht 2))

end MonopoleEquations.TruncatedHeightFunction
