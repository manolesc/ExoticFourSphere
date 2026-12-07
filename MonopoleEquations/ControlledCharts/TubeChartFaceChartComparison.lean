import MonopoleEquations.ControlledCharts.TubeCoordChangeSmoothness
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HolomorphicTubeCharts
open MonopoleEquations.BubbleGluing

lemma tubeChart_eq_faceSymmetry_comp (k : Parameters) (D : TubeFace) : tubeChart k D = MonopoleEquations.BubbleGluing.faceSymmetry D ∘ (if isVertical D then verticalTubeChart k else horizontalTubeChart k) := by
  cases D <;> rfl

lemma tubeDomain_eq_ite (k : Parameters) (D : TubeFace) : tubeDomain k D = if isVertical D then verticalTubeDomain k else horizontalTubeDomain k := by
  cases D <;> rfl

lemma rawFaceChart_of_isVertical {D : TubeFace} (hD : isVertical D = true) : rawFaceChart D = fun p => (p.1, (p.2 - 1) / (p.1 * p.2)) := by
  funext p; simp only [rawFaceChart, hD, ↓reduceIte]

lemma rawFaceChart_of_not_isVertical {D : TubeFace} (hD : isVertical D = false) : rawFaceChart D = fun p => (p.2, (1 - p.1 * p.2)⁻¹) := by
  funext p; simp only [rawFaceChart, hD, Bool.false_eq_true, ↓reduceIte]

lemma complexDerivDet_eq_of_hasDerivAt (Φ : ComplexTwoSpace → ComplexTwoSpace) (z : ComplexTwoSpace) (hΦ : DifferentiableAt ℂ Φ z) {a b c d : ℂ}
    (h1 : HasDerivAt (fun t => Φ (t, z.2)) (a, b) z.1)
    (h2 : HasDerivAt (fun t => Φ (z.1, t)) (c, d) z.2) : complexDerivDet Φ z = a * d - c * b := by
  have l1 : HasDerivAt (fun t : ℂ => (t, z.2)) ((1 : ℂ), (0 : ℂ)) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
  have l2 : HasDerivAt (fun t : ℂ => (z.1, t)) ((0 : ℂ), (1 : ℂ)) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
  have e1 := (hΦ.hasFDerivAt.comp_hasDerivAt z.1 l1).unique h1
  have e2 := (hΦ.hasFDerivAt.comp_hasDerivAt z.2 l2).unique h2
  unfold complexDerivDet; rw [e1, e2]

lemma isHolomorphicWithSignAt_rawFaceChart_of_isVertical {D : TubeFace} (hD : isVertical D = true) {z : ComplexTwoSpace} (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) : IsHolomorphicWithSignAt (rawFaceChart D) 1 z := by
  rw [rawFaceChart_of_isVertical hD]
  have an : AnalyticAt ℂ (fun p : ComplexTwoSpace => (p.1, (p.2 - 1) / (p.1 * p.2))) z :=
    analyticAt_fst.prod ((analyticAt_snd.sub analyticAt_const).div (analyticAt_fst.mul analyticAt_snd)
      (mul_ne_zero h1 h2))
  refine Or.inl ⟨rfl, an, ?_⟩
  have hb : HasDerivAt (fun t : ℂ => (z.2 - 1) / (t * z.2)) _ z.1 :=
    (hasDerivAt_const z.1 (z.2 - 1)).div ((hasDerivAt_id' z.1).mul_const z.2) (mul_ne_zero h1 h2)
  have hd : HasDerivAt (fun t : ℂ => (t - 1) / (z.1 * t)) _ z.2 :=
    ((hasDerivAt_id' z.2).sub_const 1).div ((hasDerivAt_id' z.2).const_mul z.1) (mul_ne_zero h1 h2)
  rw [complexDerivDet_eq_of_hasDerivAt _ z an.differentiableAt ((hasDerivAt_id' z.1).prodMk hb)
    ((hasDerivAt_const z.2 z.1).prodMk hd)]
  have hn : (1 * (z.1 * z.2) - (z.2 - 1) * (z.1 * 1)) = z.1 := by ring
  rw [hn]
  simp only [one_mul, zero_mul, sub_zero]
  exact div_ne_zero h1 (pow_ne_zero _ (mul_ne_zero h1 h2))

lemma isHolomorphicWithSignAt_rawFaceChart_of_not_isVertical {D : TubeFace} (hD : isVertical D = false) {z : ComplexTwoSpace} (h2 : z.2 ≠ 0) (h3 : 1 - z.1 * z.2 ≠ 0) :
    IsHolomorphicWithSignAt (rawFaceChart D) 1 z := by
  rw [rawFaceChart_of_not_isVertical hD]
  have an : AnalyticAt ℂ (fun p : ComplexTwoSpace => (p.2, (1 - p.1 * p.2)⁻¹)) z :=
    analyticAt_snd.prod ((analyticAt_const.sub (analyticAt_fst.mul analyticAt_snd)).inv h3)
  refine Or.inl ⟨rfl, an, ?_⟩
  have hb : HasDerivAt (fun t : ℂ => (1 - t * z.2)⁻¹) _ z.1 :=
    ((hasDerivAt_const z.1 (1 : ℂ)).sub ((hasDerivAt_id' z.1).mul_const z.2)).inv h3
  have hd : HasDerivAt (fun t : ℂ => (1 - z.1 * t)⁻¹) _ z.2 :=
    ((hasDerivAt_const z.2 (1 : ℂ)).sub ((hasDerivAt_id' z.2).const_mul z.1)).inv h3
  rw [complexDerivDet_eq_of_hasDerivAt _ z an.differentiableAt ((hasDerivAt_const z.1 z.2).prodMk hb)
    ((hasDerivAt_id' z.2).prodMk hd)]
  simp only [zero_mul, zero_sub, one_mul, neg_neg, neg_ne_zero]
  exact div_ne_zero h2 (pow_ne_zero _ h3)

lemma mk_sub_one_div_mem_genericLocus {a f : ℂ} (ha : a ≠ 0) (hf : f ≠ 0) (h1 : f * (1 - a) ≠ 1) (h2 : f - 1 - a ≠ 0) :
    ((a, (f - 1) / (a * f)) : ComplexTwoSpace) ∈ genericLocus := by
  refine ⟨ha, ?_, ?_, ?_⟩ <;> intro h <;> simp only at h
  · rw [div_eq_one_iff_eq (mul_ne_zero ha hf)] at h
    exact h1 (by linear_combination h)
  · rw [mul_div_assoc', div_eq_one_iff_eq (mul_ne_zero ha hf)] at h
    exact ha (by linear_combination -h)
  · rw [mul_div_assoc', div_eq_one_iff_eq (mul_ne_zero ha hf)] at h
    exact h2 (by linear_combination h)

lemma mk_inv_one_sub_mem_genericLocus {a w : ℂ} (ha : a ≠ 0) (hw : w ≠ 0) (h1 : 1 - a * w ≠ 0) (h2 : w * (1 + a) ≠ 1)
    (h3 : 1 + a ≠ 0) : ((w, (1 - a * w)⁻¹) : ComplexTwoSpace) ∈ genericLocus := by
  refine ⟨hw, ?_, ?_, ?_⟩ <;> intro h <;> simp only at h
  · have := inv_eq_one.mp h
    exact mul_ne_zero ha hw (by linear_combination -this)
  · rw [← div_eq_mul_inv, div_eq_one_iff_eq h1] at h
    exact h2 (by linear_combination h)
  · rw [← div_eq_mul_inv, div_eq_one_iff_eq h1] at h
    exact mul_ne_zero hw h3 (by linear_combination h)

lemma verticalTubeChart_eq_rawFaceChart_tubeCoordChange (k : Parameters) {D : TubeFace} (hD : isVertical D = true) {p : ComplexTwoSpace} (h1 : p.1 ≠ 0) (he : 4 - cutoffNumerator k p ≠ 0) :
    verticalTubeChart k p = rawFaceChart D (tubeCoordChange k D p) := by
  rw [rawFaceChart_of_isVertical hD]
  simp only [tubeCoordChange, tubeCoordChangeFactor_of_isVertical k hD, tubeCoordChangeSnd_of_isVertical k hD, mul_one]
  show ((p.1, -2 * (2 * (1 - p.2) - cutoffNumerator k p) / (p.1 * (4 * p.2 + cutoffNumerator k p))) : ComplexTwoSpace) = _
  refine Prod.ext rfl ?_
  simp only
  field_simp
  ring

lemma inv_one_sub_mul_eq_two_div {a w d1 d2 : ℂ} (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h3 : 2 - 4 * w * a / d1 ≠ 0) :
    (1 - a * (2 / (d1 * d2)) * (w * d2))⁻¹ = 2 / (2 - 4 * w * a / d1) := by
  have hA : 1 - 2 * w * a / d1 ≠ 0 := by
    intro h; apply h3; linear_combination 2 * h
  have e : a * (2 / (d1 * d2)) * (w * d2) = 2 * w * a / d1 := by field_simp
  rw [e, inv_eq_one_div, div_eq_div_iff hA h3]; ring

lemma horizontalTubeChart_eq_rawFaceChart_tubeCoordChange (k : Parameters) {D : TubeFace} (hD : isVertical D = false) {p : ComplexTwoSpace} (h1 : horizontalDenominator k p ≠ 0) (h2 : cutoffDenominator k p ≠ 0)
    (h3 : 2 - horizontalZCoord k p ≠ 0) : horizontalTubeChart k p = rawFaceChart D (tubeCoordChange k D p) := by
  rw [rawFaceChart_of_not_isVertical hD]
  simp only [tubeCoordChange, tubeCoordChangeFactor_of_not_isVertical k hD, tubeCoordChangeSnd_of_not_isVertical k hD]
  refine Prod.ext rfl ?_
  show 2 / (2 - horizontalZCoord k p) = (1 - p.1 * (2 / (horizontalDenominator k p * cutoffDenominator k p)) * (p.2 * cutoffDenominator k p))⁻¹
  have hz : horizontalZCoord k p = 4 * p.2 * p.1 / horizontalDenominator k p := rfl
  rw [hz] at h3 ⊢
  exact (inv_one_sub_mul_eq_two_div h1 h2 h3).symm

lemma min_norm_localCoordAtOne_le_interpolatedNorm (k : Parameters) (hc : 0 < k.cutoffRadius) (w : ℂ) : min ‖localCoordAtOne w‖ k.cutoffRadius ≤ k.interpolatedNorm w := by
  unfold Parameters.interpolatedNorm
  obtain ⟨h0, h1⟩ := cutoffNearOne_mem_Icc k w
  have := min_le_left ‖localCoordAtOne w‖ k.cutoffRadius; have := min_le_right ‖localCoordAtOne w‖ k.cutoffRadius
  nlinarith

lemma exists_pos_eventually_le_interpolatedNorm (k : Parameters) (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 1000) {w : ℂ} (h1 : w ≠ 1) :
    ∃ m > 0, ∀ᶠ y in 𝓝 w, m ≤ k.interpolatedNorm y := by
  by_cases hw : w + 1 = 0
  · refine ⟨k.cutoffRadius, hc, ?_⟩
    have hw' : w = -1 := by linear_combination hw
    have h2 : 2 * k.cutoffRadius < ‖w - 1‖ := by
      rw [hw', show (-1 : ℂ) - 1 = -2 by ring, norm_neg]; norm_num; linarith
    have : ∀ᶠ y in 𝓝 w, 2 * k.cutoffRadius < ‖y - 1‖ := (isOpen_lt continuous_const (by fun_prop)).mem_nhds h2
    filter_upwards [this] with y hy
    rw [Parameters.interpolatedNorm, cutoffNearOne_eq_zero_of_le_norm_sub_one hc hy.le]; simp
  · have hX : localCoordAtOne w ≠ 0 := by
      unfold localCoordAtOne; exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 h1)) hw
    have hXc : ContinuousAt localCoordAtOne w := by
      show ContinuousAt (fun y : ℂ => 2 * (y - 1) / (y + 1)) w
      exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
        (continuousAt_id.add continuousAt_const) hw
    have hpos : 0 < ‖localCoordAtOne w‖ := norm_pos_iff.2 hX
    refine ⟨min (‖localCoordAtOne w‖ / 2) k.cutoffRadius, lt_min (by linarith) hc, ?_⟩
    have : ∀ᶠ y in 𝓝 w, ‖localCoordAtOne w‖ / 2 < ‖localCoordAtOne y‖ :=
      hXc.norm.eventually (lt_mem_nhds (by linarith))
    filter_upwards [this] with y hy
    exact le_trans (min_le_min hy.le le_rfl) (min_norm_localCoordAtOne_le_interpolatedNorm k hc y)

lemma eventually_mem_verticalTubeDomain (k : Parameters) (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 1000) (hdel : 0 < tubeRadius k) {w : ℂ}
    (h0 : w ≠ 0) (h1 : w ≠ 1) : ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.1 ≠ 0 → p ∈ verticalTubeDomain k := by
  obtain ⟨m, hm, hev⟩ := exists_pos_eventually_le_interpolatedNorm k hc hc1 h1
  have e1 : ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), m ≤ k.interpolatedNorm p.2 :=
    (continuousAt_snd (p := ((0, w) : ComplexTwoSpace))).eventually hev
  have e2 : ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), ‖p.1‖ < tubeRadius k * Real.sqrt m :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using mul_pos hdel (Real.sqrt_pos.2 hm))
  have e3 : ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.2 ≠ 0 := continuousAt_snd.eventually_ne h0
  have e4 : ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.2 ≠ 1 := continuousAt_snd.eventually_ne h1
  filter_upwards [e1, e2, e3, e4] with p q1 q2 q3 q4 hp
  exact ⟨hp, lt_of_lt_of_le q2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt q1) hdel.le), q3, q4⟩

lemma eventually_mem_horizontalTubeDomain (k : Parameters) (hdel : 0 < tubeRadius k) {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.1 ≠ 0 → p ∈ horizontalTubeDomain k := by
  have e2 : ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), ‖p.1‖ * max 1 ‖p.2‖ < tubeRadius k :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hdel)
  have e3 : ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.2 ≠ 0 := continuousAt_snd.eventually_ne h0
  have e4 : ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.2 ≠ 1 := continuousAt_snd.eventually_ne h1
  filter_upwards [e2, e3, e4] with p q2 q3 q4 hp
  exact ⟨hp, q2, q3, q4⟩

end MonopoleEquations.HolomorphicTubeCharts
