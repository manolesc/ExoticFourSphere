import MonopoleEquations.QuotientGluingModel.GluingClassificationMiddleStrip
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace GluingClassification
variable {g : GluingData}

lemma horizontalMinLogRadius_eq_one_or_verticalMinLogRadius_eq_one (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) :
    g.horizontalMinLogRadius u = 1 ∨ g.verticalMinLogRadius u = 1 := by
  by_contra hc
  push Not at hc
  have h1 : g.horizontalMinLogRadius u < 1 := lt_of_le_of_ne ((min_le_left _ _).trans (truncLogRadius_le_one _ _)) hc.1
  have h2 : g.verticalMinLogRadius u < 1 := lt_of_le_of_ne ((min_le_left _ _).trans (truncLogRadius_le_one _ _)) hc.2
  unfold GluingData.horizontalMinLogRadius at h1; unfold GluingData.verticalMinLogRadius at h2
  rcases min_lt_iff.mp h1 with a | a <;> rcases min_lt_iff.mp h2 with b | b <;>
    exact false_of_inMiddleDomainStrip_of_ne hM hN (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide)
      (inMiddleDomainStrip_of_truncLogRadius_lt_one hS hM hu a) (inMiddleDomainStrip_of_truncLogRadius_lt_one hS hM hu b)

lemma abs_horizontalMinLogRadius_eq_of_pairGluing (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hW1 : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap)
    (hW2 : g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap) {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluing a b) : |g.horizontalMinLogRadius a.2| = |g.horizontalMinLogRadius b.2| := by
  rcases h with h | h
  · obtain ⟨-, -, -, haM, hbM, p, hp, p', hp', e1, e2, hl, rfl⟩ := h
    have hs := mem_tubeStrip_of_mem_middleDomain hM hp (by rw [e1]; exact haM) hl
    have hlg := (hW1.2 p hs).1
    have hq := hW1.1.mapsTo hs
    have l0 := neg_one_lt_scaledLogNorm_of_mem_tubeStrip hs
    have sa : InMiddleDomainStrip g .horizontal a.2 := ⟨haM, p, hp, e1, hl⟩
    have sb' : InMiddleDomainStrip g .horizontalNegDeck b.2 := ⟨hbM, horizontalGluingMap p, hp', e2, scaledLogNorm_lt_one_of_mem_tubeStrip hq⟩
    have r1 : g.horizontalMinLogRadius a.2 = g.scaledLogNorm p.1 := by
      unfold GluingData.horizontalMinLogRadius
      rw [truncLogRadius_eq_one_of_inMiddleDomainStrip hS hM hN (D' := .horizontalNegDeck) (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) sa, ← e1,
        hS.truncLogRadius_normalizedTubeChart _ _ p hp, min_eq_left hl.le, min_eq_left hl.le]
    have r2 : g.horizontalMinLogRadius b.2 = -g.scaledLogNorm p.1 := by
      unfold GluingData.horizontalMinLogRadius
      rw [truncLogRadius_eq_one_of_inMiddleDomainStrip hS hM hN (D' := .horizontal) (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) sb', ← e2,
        hS.truncLogRadius_normalizedTubeChart _ _ _ hp', hlg, min_eq_left (show -g.scaledLogNorm p.1 ≤ 1 by linarith),
        min_eq_right (show -g.scaledLogNorm p.1 ≤ 1 by linarith)]
    rw [r1, r2, abs_neg]
  · obtain ⟨-, -, -, haM, hbM, p, hp, p', hp', e1, e2, hl, rfl⟩ := h
    have sa : InMiddleDomainStrip g .verticalInvDeck a.2 := ⟨haM, p, hp, e1, hl⟩
    have hs := mem_tubeStrip_of_mem_middleDomain hM hp (by rw [e1]; exact haM) hl
    have hlg : g.scaledLogNorm (verticalGluingMap p).1 = -g.scaledLogNorm p.1 := (hW2.2 p hs).1
    have sb' : InMiddleDomainStrip g .vertical b.2 := ⟨hbM, verticalGluingMap p, hp', e2, by linarith [neg_one_lt_scaledLogNorm_of_mem_tubeStrip hs]⟩
    have ra : g.horizontalMinLogRadius a.2 = 1 := by
      unfold GluingData.horizontalMinLogRadius
      rw [truncLogRadius_eq_one_of_inMiddleDomainStrip hS hM hN (D' := .horizontal) (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) sa,
        truncLogRadius_eq_one_of_inMiddleDomainStrip hS hM hN (D' := .horizontalNegDeck) (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) sa, min_self]
    have rb : g.horizontalMinLogRadius b.2 = 1 := by
      unfold GluingData.horizontalMinLogRadius
      rw [truncLogRadius_eq_one_of_inMiddleDomainStrip hS hM hN (D' := .horizontal) (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) sb',
        truncLogRadius_eq_one_of_inMiddleDomainStrip hS hM hN (D' := .horizontalNegDeck) (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) sb', min_self]
    rw [ra, rb]

lemma abs_horizontalMinLogRadius_eq_of_pairGluingSymm (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hW1 : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap)
    (hW2 : g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap) {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : |g.horizontalMinLogRadius a.2| = |g.horizontalMinLogRadius b.2| := by
  rcases h with h | h
  · exact abs_horizontalMinLogRadius_eq_of_pairGluing hS hM hN hW1 hW2 h
  · exact (abs_horizontalMinLogRadius_eq_of_pairGluing hS hM hN hW1 hW2 h).symm

lemma norm_transitionAtInfinity_one_sub_conj (w : ℂ) : ‖transitionAtInfinity (1 - conj w)‖ = ‖transitionAtInfinity w‖ := by
  unfold transitionAtInfinity
  rw [norm_div, norm_div]
  congr 1
  rw [show (2 : ℂ) * (1 - conj w) - 1 = -conj (2 * w - 1) by simp [map_sub, map_ofNat]; ring,
    norm_neg, Complex.norm_conj]

lemma neighborOffset_verticalDeck_one_sub_conj (w : ℂ) : g.neighborOffset .verticalDeck 1 (1 - conj w) = g.neighborOffset .verticalDeck 1 w := by
  simp [GluingData.neighborOffset, GluingData.scaledLogNorm, logNorm, norm_transitionAtInfinity_one_sub_conj]

lemma neighborOffset_verticalInv_one_sub_conj (w : ℂ) : g.neighborOffset .verticalInv 1 (1 - conj w) = g.neighborOffset .verticalInv 1 w := by
  simp [GluingData.neighborOffset, GluingData.scaledLogNorm, logNorm, norm_transitionAtInfinity_one_sub_conj]

lemma norm_localCoordAtOne_inv_conj {w : ℂ} (hw : w ≠ 0) : ‖localCoordAtOne (conj w)⁻¹‖ = ‖localCoordAtOne w‖ := by
  have hc : conj w ≠ 0 := (map_ne_zero _).mpr hw
  by_cases h1 : w + 1 = 0
  · have : w = -1 := by linear_combination h1
    subst this; norm_num [localCoordAtOne]
  have h1c : conj w + 1 ≠ 0 := by
    intro h; apply h1
    have := congrArg conj h; simpa using this
  have e : localCoordAtOne (conj w)⁻¹ = 2 * (1 - conj w) / (1 + conj w) := by
    unfold localCoordAtOne
    field_simp
  rw [e, norm_div, norm_mul, localCoordAtOne, norm_div, norm_mul,
    show (1 : ℂ) - conj w = -conj (w - 1) by simp [map_sub], norm_neg, Complex.norm_conj,
    show (1 : ℂ) + conj w = conj (w + 1) by simp [map_add, add_comm], Complex.norm_conj]

lemma neighborOffset_horizontalNeg_inv_conj {w : ℂ} (hw : w ≠ 0) : g.neighborOffset .horizontalNeg 2 (conj w)⁻¹ = g.neighborOffset .horizontalNeg 2 w := by
  simp [GluingData.neighborOffset, GluingData.scaledLogNorm, logNorm, norm_localCoordAtOne_inv_conj hw]

lemma neg_four_le_logNorm_localCoordAtOne {w : ℂ} (hw : ¬ ‖w - 1‖ < 1 / 4) : -4 ≤ logNorm (localCoordAtOne w) := by
  push Not at hw
  unfold logNorm localCoordAtOne
  by_cases h1 : w + 1 = 0
  · rw [h1, div_zero]; simp
  have hb : 0 < ‖w + 1‖ := norm_pos_iff.mpr h1
  have hle : ‖w + 1‖ ≤ ‖w - 1‖ + 2 := by
    calc ‖w + 1‖ = ‖(w - 1) + 2‖ := by ring_nf
      _ ≤ ‖w - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = ‖w - 1‖ + 2 := by norm_num
  have hx : 2 / 9 ≤ ‖2 * (w - 1) / (w + 1)‖ := by
    rw [norm_div, norm_mul, le_div_iff₀ hb]
    norm_num
    linarith
  have : Real.log (2 / 9) ≥ -4 := by
    have := Real.add_one_le_exp (4 : ℝ)
    rw [ge_iff_le, Real.le_log_iff_exp_le (by norm_num), Real.exp_neg]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  linarith [Real.log_le_log (by norm_num) hx]

lemma one_le_neighborOffset_horizontalDeck (hP : g.CutoffProfileProperties) {w : ℂ} (hw : ¬ ‖w - 1‖ < 1 / 4) : 1 ≤ g.neighborOffset .horizontalDeck 2 w := by
  have h := neg_four_le_logNorm_localCoordAtOne hw
  have hL := hP.depth_ge
  simp only [GluingData.neighborOffset, GluingData.scaledLogNorm, GluingData.heightUnit]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hr : 0 < g.depth / 1000 := by linarith
  have : -1 ≤ logNorm (localCoordAtOne w) / (g.depth / 1000) := by
    rw [le_div_iff₀ hr]; linarith
  linarith

end GluingClassification
end MonopoleEquations.BubbleGluing
