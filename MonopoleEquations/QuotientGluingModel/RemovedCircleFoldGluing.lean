import MonopoleEquations.QuotientGluingModel.RemovedCircles
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TorusEndBoxes
open MonopoleEquations.BubbleGluing
variable {g : GluingData}

lemma localCoordAtOne_inv_conj {w : ℂ} (h0 : w ≠ 0) : localCoordAtOne (conj w)⁻¹ = -conj (localCoordAtOne w) := by
  by_cases hw : w = -1
  · subst hw; simp [localCoordAtOne]
  have hv : conj w ≠ 0 := by simpa using h0
  have hv1 : conj w + 1 ≠ 0 := by
    intro e; apply hw
    have : conj w = -1 := by linear_combination e
    simpa using congrArg conj this
  unfold localCoordAtOne
  simp only [map_div₀, map_mul, map_sub, map_add, map_one, map_ofNat]
  set v := conj w
  have e1 : v⁻¹ - 1 = (1 - v) / v := by field_simp
  have e2 : v⁻¹ + 1 = (1 + v) / v := by field_simp
  have hv3 : 1 + v ≠ 0 := by rw [add_comm]; exact hv1
  rw [e1, e2, mul_div_assoc, div_div_div_cancel_right₀ hv]
  rw [show v + 1 = 1 + v by ring, neg_div', ← mul_div_assoc]
  congr 1
  ring

lemma neighborOffset_verticalDeck_one_sub_conj (w : ℂ) : g.neighborOffset .verticalDeck 1 (1 - conj w) = g.neighborOffset .verticalDeck 1 w := by
  have : ‖transitionAtInfinity (1 - conj w)‖ = ‖transitionAtInfinity w‖ := by
    unfold transitionAtInfinity
    have e : (2 : ℂ) * (1 - conj w) - 1 = -conj (2 * w - 1) := by
      simp only [map_sub, map_mul, map_one, map_ofNat]; ring
    rw [e, norm_div, norm_div, norm_neg, Complex.norm_conj]
  simp [GluingData.neighborOffset, GluingData.scaledLogNorm, logNorm, this]

lemma neighborOffset_horizontalDeck_two (w : ℂ) : g.neighborOffset .horizontalDeck 2 w = g.scaledLogNorm (localCoordAtOne w) + 1000 := by simp [GluingData.neighborOffset]

lemma neighborOffset_horizontalDeck_inv_conj {w : ℂ} (hw : w ≠ 0) : g.neighborOffset .horizontalDeck 2 (conj w)⁻¹ = g.neighborOffset .horizontalDeck 2 w := by
  rw [neighborOffset_horizontalDeck_two, neighborOffset_horizontalDeck_two]; unfold GluingData.scaledLogNorm logNorm
  rw [localCoordAtOne_inv_conj hw, norm_neg, Complex.norm_conj]

lemma exp_neg_two_hundred_lt : Real.exp (-200) < 1 / 10 := by
  have h1 := Real.exp_pos (-200)
  have h2 : Real.exp (-200) * Real.exp 200 = 1 := by rw [← Real.exp_add]; norm_num
  have h3 := Real.add_one_le_exp (200 : ℝ)
  nlinarith

lemma norm_sub_one_lt_of_neighborOffset_eq_zero (hP : g.CutoffProfileProperties) {w : ℂ} (h : g.neighborOffset .horizontalDeck 2 w = 0) : ‖w - 1‖ < 1 / 4 := by
  have hL := hP.depth_ge
  have hr0 : 0 < g.heightUnit := by unfold GluingData.heightUnit; linarith
  rw [neighborOffset_horizontalDeck_two] at h
  have h' : g.scaledLogNorm (localCoordAtOne w) = -1000 := by linarith
  unfold GluingData.scaledLogNorm at h'
  rw [div_eq_iff hr0.ne'] at h'
  have hz : logNorm (localCoordAtOne w) < -200 := by rw [h']; unfold GluingData.heightUnit; linarith
  have hz0 : localCoordAtOne w ≠ 0 := by
    intro h0; rw [h0] at hz; norm_num [logNorm] at hz
  have hzn : ‖localCoordAtOne w‖ < 1 / 10 := by
    unfold logNorm at hz
    have := (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz0)).mp hz
    linarith [exp_neg_two_hundred_lt]
  have hw1 : w + 1 ≠ 0 := by
    intro h1; apply hz0; unfold localCoordAtOne; rw [h1, div_zero]
  have e : w - 1 = localCoordAtOne w * (w + 1) / 2 := by unfold localCoordAtOne; field_simp
  have n1 : ‖w - 1‖ = ‖localCoordAtOne w‖ * ‖w + 1‖ / 2 := by
    rw [e, norm_div, norm_mul]; norm_num
  have n2 : ‖w + 1‖ ≤ ‖w - 1‖ + 2 := by
    calc ‖w + 1‖ = ‖(w - 1) + 2‖ := by ring_nf
      _ ≤ ‖w - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = ‖w - 1‖ + 2 := by norm_num
  have p1 := norm_nonneg (localCoordAtOne w)
  have p2 := norm_nonneg (w + 1)
  have p3 := norm_nonneg (w - 1)
  nlinarith

lemma exists_foldGluing_of_mem_removedCircles (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) (hM : g.MiddleDomainProperties) (hV : g.IsStripGluingMap .verticalDeck .verticalDeck verticalFoldingMap)
    (h23 : BubbleGluing.HorizontalDeckFoldRelProperties) (i : Bool) (hsub : g.torusEndNeighborhood (boxFace i) (boxIndex i) ⊆ g.tubeStrip (boxFace i) 1) {p : ComplexTwoSpace}
    (hp : p ∈ removedCircles g i) :
    ∃ p' ∈ removedCircles g i, g.FoldGluing ((.middle, false), g.normalizedTubeChart (boxFace i) p) ((.middle, true), g.normalizedTubeChart (boxFace i) p') := by
  have hps : p ∈ g.tubeStrip (boxFace i) 1 := hsub hp.1
  have hMt : g.normalizedTubeChart (boxFace i) p ∈ g.middleDomain := (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hps).2
  cases i
  · have hps' : p ∈ g.tubeStrip .verticalDeck 1 := hps
    have hf : verticalFoldingMap p ∈ g.tubeStrip .verticalDeck 1 := hV.1.mapsTo hps'
    have hl : g.scaledLogNorm (verticalFoldingMap p).1 = 0 := by rw [(hV.2 p hps').1, hp.2.1]; norm_num
    have he : g.neighborOffset .verticalDeck 1 (verticalFoldingMap p).2 = 0 := by
      rw [show (verticalFoldingMap p).2 = 1 - conj p.2 from rfl, neighborOffset_verticalDeck_one_sub_conj]; exact hp.2.2
    exact ⟨verticalFoldingMap p, mem_removedCircles false (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hf).1 hl he,
      Or.inl (tubeGluing_of_mem_tubeStrip (W := fun p p' => p' = verticalFoldingMap p) hM rfl hMt hps' rfl hf rfl)⟩
  · have hps' : p ∈ g.tubeStrip .horizontalDeck 1 := hps
    obtain ⟨p', hp', hf⟩ := (h23 g hg).2.1 p hps'
    have hpe := (h23 g hg).2.2.2.2 p hps' p' hp' hf (norm_sub_one_lt_of_neighborOffset_eq_zero hP hp.2.2)
    have hl : g.scaledLogNorm p'.1 = 0 := by rw [((h23 g hg).1 p p' hps'.1 hf).2.1, hp.2.1]; norm_num
    have he : g.neighborOffset .horizontalDeck 2 p'.2 = 0 := by
      have := hp.2.2
      change g.neighborOffset .horizontalDeck 2 p.2 = 0 at this
      rw [hpe, show (horizontalNegFoldingMap p).2 = (conj p.2)⁻¹ from rfl, neighborOffset_horizontalDeck_inv_conj hps'.2.1]; exact this
    exact ⟨p', mem_removedCircles true (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hp').1 hl he,
      Or.inr (Or.inr (Or.inr (tubeGluing_of_mem_tubeStrip (W := g.HorizontalDeckFoldRel) hM rfl hMt hps' rfl hp' hf)))⟩

end MonopoleEquations.TorusEndBoxes
