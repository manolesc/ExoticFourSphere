import MonopoleEquations.QuotientGluingModel.TorusEndTubeStrip
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TorusEndBoxes
open MonopoleEquations.BubbleGluing
variable {g : GluingData}

lemma localCoordAtOne_conj (w : ℂ) : localCoordAtOne (conj w) = conj (localCoordAtOne w) := by
  simp [localCoordAtOne, map_div₀, map_ofNat]

lemma neighborOffset_horizontalNegDeck_zero_conj (w : ℂ) : g.neighborOffset .horizontalNegDeck 0 (conj w) = g.neighborOffset .horizontal 0 w := by
  simp [GluingData.neighborOffset, GluingData.scaledLogNorm, logNorm]

lemma neighborOffset_horizontalNegDeck_two_conj (w : ℂ) : g.neighborOffset .horizontalNegDeck 2 (conj w) = g.neighborOffset .horizontal 2 w := by
  simp [GluingData.neighborOffset, GluingData.scaledLogNorm, logNorm, localCoordAtOne_conj]

lemma foldCutoff_eq_of_tubeGluing_horizontalGluingMap (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hW : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap)
    {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing .horizontal .horizontalNegDeck true (fun p p' => p' = horizontalGluingMap p) a b) : g.foldCutoff a = g.foldCutoff b := by
  obtain ⟨ha1, hb1, -, haM, hbM, p, hp, p', hp', e1, e2, hl, rfl⟩ := h
  have hs := mem_tubeStrip_of_scaledLogNorm_lt_one hM hp (by rw [e1]; exact haM) hl
  have hq := hW.1.mapsTo hs
  have hlg := (hW.2 p hs).1
  have hd' := (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hq).1
  have l1 := scaledLogNorm_lt_one_of_mem_tubeStrip hs
  have l0 := neg_one_lt_scaledLogNorm_of_mem_tubeStrip hs
  obtain ⟨k1, k2⟩ := neighborLogRadius_bounds_of_mem_tubeStrip hs 1 (X := 3 * g.neighborOffset .horizontal 1 p.2 / 4 + g.scaledLogNorm p.1 / 4)
    (a := -g.neighborOffset .horizontal 1 p.2) (b := g.scaledLogNorm p.1 - g.neighborOffset .horizontal 1 p.2) (by simp [neighborLogRadius]) (by simp [logCellCoords])
  have e : 5 / 3 ≤ g.neighborOffset .horizontal 1 p.2 := by
    by_contra hc; rw [not_le] at hc
    rcases k2 with k | k | k | k <;> linarith
  rw [foldCutoff_of_middle ha1, foldCutoff_of_middle hb1, ← e1, ← e2]
  rw [truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 0) (D' := .verticalDeck) rfl hp (X := g.neighborOffset .horizontal 0 p.2) (by simp [neighborLogRadius])
      (fun h => by linarith),
    truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 1) (D' := .verticalInv) rfl hp (X := 3 * g.neighborOffset .horizontal 1 p.2 / 4 + g.scaledLogNorm p.1 / 4)
      (by simp [neighborLogRadius]) (fun h => by linarith),
    truncLogRadius_eq_one_of_not_neighbor hS hN (D' := .horizontalNeg) (by decide) (by decide) hp,
    truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 2) (D' := .horizontalDeck) rfl hp (X := g.neighborOffset .horizontal 2 p.2 + g.scaledLogNorm p.1)
      (by simp [neighborLogRadius]) (fun h => by linarith),
    truncLogRadius_eq_one_of_not_neighbor hS hN (D' := .verticalDeck) (by decide) (by decide) hd',
    truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 0) (D' := .verticalInv) rfl hd' (X := g.neighborOffset .horizontalNegDeck 0 (horizontalGluingMap p).2) (by simp [neighborLogRadius])
      (fun h => by linarith),
    truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 2) (D' := .horizontalNeg) rfl hd' (X := g.neighborOffset .horizontalNegDeck 2 (horizontalGluingMap p).2 - g.scaledLogNorm (horizontalGluingMap p).1)
      (by simp [neighborLogRadius]) (fun h => by linarith [scaledLogNorm_lt_one_of_mem_tubeStrip hq]),
    truncLogRadius_eq_one_of_not_neighbor hS hN (D' := .horizontalDeck) (by decide) (by decide) hd']
  rw [show (horizontalGluingMap p).2 = conj p.2 from rfl, neighborOffset_horizontalNegDeck_zero_conj, neighborOffset_horizontalNegDeck_two_conj, hlg, sub_neg_eq_add]
  rw [min_eq_right (show (1:ℝ) ≤ 3 * g.neighborOffset .horizontal 1 p.2 / 4 + g.scaledLogNorm p.1 / 4 by linarith)]
  ac_rfl

def IsTubeFold (g : GluingData) (D : TubeFace) (W : ComplexTwoSpace → ComplexTwoSpace → Prop) : Prop :=
  (D = .verticalDeck ∧ W = fun p p' => p' = verticalFoldingMap p) ∨ (D = .verticalInv ∧ W = fun p p' => p' = verticalFoldingMap p) ∨
  (D = .horizontalNeg ∧ W = fun p p' => p' = horizontalNegFoldingMap p) ∨ (D = .horizontalDeck ∧ W = g.HorizontalDeckFoldRel)

lemma foldGluing_iff {a b : LabeledPiece × ComplexTwoSpace} : g.FoldGluing a b ↔ ∃ D W, IsTubeFold g D W ∧ g.TubeGluing D D true W a b := by
  constructor
  · rintro (h | h | h | h)
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨_, _, Or.inr (Or.inl ⟨rfl, rfl⟩), h⟩
    · exact ⟨_, _, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), h⟩
    · exact ⟨_, _, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), h⟩
  · rintro ⟨D, W, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

lemma isFoldGluingFace_of_isTubeFold {D : TubeFace} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} (h : IsTubeFold g D W) : IsFoldGluingFace D := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [IsFoldGluingFace]

structure IsInvolutiveStripFold (g : GluingData) (D : TubeFace) (W : ComplexTwoSpace → ComplexTwoSpace → Prop) : Prop where
  exists_mem_tubeStrip_rel : ∀ p ∈ g.tubeStrip D 1, ∃ p' ∈ g.tubeStrip D 1, W p p'
  scaledLogNorm_eq_neg : ∀ p ∈ g.tubeStrip D 1, ∀ p', W p p' → g.scaledLogNorm p'.1 = -g.scaledLogNorm p.1
  rel_symm : ∀ p ∈ g.tubeStrip D 1, ∀ p' ∈ g.tubeStrip D 1, W p p' → W p' p
  exists_smoothLocalDiffeomorph_of_rel : ∀ p ∈ g.tubeStrip D 1, ∀ p' ∈ g.tubeStrip D 1, W p p' →
    ∃ ψ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt ψ p ∧ ψ p = p' ∧ ∀ᶠ u in 𝓝 p, W u (ψ u) ∧ ψ u ∈ g.tubeStrip D 1

lemma isInvolutiveStripFold_of_isStripGluingMap (hS : g.NormalizedTubeChartProperties) {D : TubeFace} {f : ComplexTwoSpace → ComplexTwoSpace} (hG : g.IsStripGluingMap D D f)
    (hinv : ∀ p, f (f p) = p) : IsInvolutiveStripFold g D (fun p p' => p' = f p) where
  exists_mem_tubeStrip_rel p hp := ⟨f p, hG.1.mapsTo hp, rfl⟩
  scaledLogNorm_eq_neg := by rintro p hp _ rfl; exact (hG.2 p hp).1
  rel_symm := by rintro p hp _ _ rfl; exact (hinv p).symm
  exists_smoothLocalDiffeomorph_of_rel := by
    rintro p hp _ _ rfl
    refine ⟨f, (hG.2 p hp).2, rfl, ?_⟩
    filter_upwards [(hS.isOpen_tubeStrip D 1).mem_nhds hp] with u hu
    exact ⟨rfl, hG.1.mapsTo hu⟩

lemma isInvolutiveStripFold_horizontalDeck (hS : g.NormalizedTubeChartProperties) (hg : g.IsAdmissible) (h23 : BubbleGluing.HorizontalDeckFoldRelProperties) : IsInvolutiveStripFold g .horizontalDeck g.HorizontalDeckFoldRel where
  exists_mem_tubeStrip_rel := (h23 g hg).2.1
  scaledLogNorm_eq_neg p hp p' h := ((h23 g hg).1 p p' hp.1 h).2.1
  rel_symm p hp p' _ h := ((h23 g hg).1 p p' hp.1 h).1
  exists_smoothLocalDiffeomorph_of_rel p hp p' hp' h := by
    obtain ⟨ψ, hψ, hψp, hev⟩ := (h23 g hg).2.2.2.1 p p' hp.1 h
    refine ⟨ψ, hψ, hψp, ?_⟩
    have hm := (continuousAt_of_isSmoothLocalDiffeomorphAt hψ).eventually_mem ((hS.isOpen_tubeStrip _ 1).mem_nhds (hψp ▸ hp'))
    filter_upwards [hev, hm] with u h1 h2
    exact ⟨h1, h2⟩

lemma isInvolutiveStripFold_of_isTubeFold (hS : g.NormalizedTubeChartProperties) (hg : g.IsAdmissible) (hF : BubbleGluing.FoldingMapsAreInvolutions) (h23 : BubbleGluing.HorizontalDeckFoldRelProperties) {D : TubeFace}
    {W : ComplexTwoSpace → ComplexTwoSpace → Prop} (h : IsTubeFold g D W) : IsInvolutiveStripFold g D W := by
  obtain ⟨f1, f2, f3, i1, i2, -⟩ := hF g hg
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact isInvolutiveStripFold_of_isStripGluingMap hS f1 i1
  · exact isInvolutiveStripFold_of_isStripGluingMap hS f2 i1
  · exact isInvolutiveStripFold_of_isStripGluingMap hS f3 i2
  · exact isInvolutiveStripFold_horizontalDeck hS hg h23

lemma exists_mem_tubeStrip_of_tubeGluing (hM : g.MiddleDomainProperties) {D : TubeFace} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} (hG : IsInvolutiveStripFold g D W) {fl : Bool}
    {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing D D fl W a b) :
    ∃ p ∈ g.tubeStrip D 1, ∃ p' ∈ g.tubeStrip D 1, g.normalizedTubeChart D p = a.2 ∧ g.normalizedTubeChart D p' = b.2 ∧ W p p' := by
  obtain ⟨-, -, -, haM, hbM, p, hp, p', hp', hpa, hpb, hl, hW⟩ := h
  have hpS : p ∈ g.tubeStrip D 1 := mem_tubeStrip_of_scaledLogNorm_lt_one hM hp (by rw [hpa]; exact haM) hl
  have hl' : g.scaledLogNorm p'.1 = -g.scaledLogNorm p.1 := hG.scaledLogNorm_eq_neg p hpS p' hW
  have hl1 : g.scaledLogNorm p'.1 < 1 := by rw [hl']; linarith [neg_one_lt_scaledLogNorm_of_mem_tubeStrip hpS]
  exact ⟨p, hpS, p', mem_tubeStrip_of_scaledLogNorm_lt_one hM hp' (by rw [hpb]; exact hbM) hl1, hpa, hpb, hW⟩

lemma tubeGluing_of_mem_tubeStrip (hM : g.MiddleDomainProperties) {D : TubeFace} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} {a : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 = .middle)
    (haM : a.2 ∈ g.middleDomain) {p p' : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) (hpa : g.normalizedTubeChart D p = a.2)
    (hp' : p' ∈ g.tubeStrip D 1) (hW : W p p') :
    g.TubeGluing D D true W a ((.middle, !a.1.2), g.normalizedTubeChart D p') :=
  ⟨ha, rfl, by simp, haM, (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hp').2, p, (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hp).1, p', (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hp').1,
    hpa, rfl, scaledLogNorm_lt_one_of_mem_tubeStrip hp, hW⟩

lemma false_of_foldStrip_meets_horizontal_and_negDeck (hN : g.TubeNeighborProperties) {D : TubeFace} (hD : IsFoldGluingFace D) {x y q q' : ComplexTwoSpace} (hx : x ∈ g.normalizedTubeDomain D)
    (hl : g.scaledLogNorm x.1 < 1) (hq : q ∈ g.tubeStrip .horizontal 1) (hqd : q ∈ g.normalizedTubeDomain .horizontal)
    (he : g.normalizedTubeChart D x = g.normalizedTubeChart .horizontal q) (hy : y ∈ g.normalizedTubeDomain D) (hq' : q' ∈ g.normalizedTubeDomain .horizontalNegDeck)
    (he' : g.normalizedTubeChart D y = g.normalizedTubeChart .horizontalNegDeck q') : False := by
  rcases hD with rfl | rfl | rfl | rfl
  · exact false_of_normalizedTubeChart_eq_of_not_neighbor hN (D := .horizontalNegDeck) (D' := .verticalDeck) (by decide) (by decide) hq' hy he'.symm
  · obtain ⟨j, hj, hlj, -⟩ := hN.neighbor_of_normalizedTubeChart_eq .horizontal .verticalInv (by decide) q hqd x hx he.symm
    have : j = 1 := neighbor_injective .horizontal j 1 (hj.symm.trans rfl)
    subst this
    obtain ⟨k1, k2⟩ := neighborLogRadius_bounds_of_mem_tubeStrip hq 1 (X := 3 * g.neighborOffset .horizontal 1 q.2 / 4 + g.scaledLogNorm q.1 / 4)
      (a := -g.neighborOffset .horizontal 1 q.2) (b := g.scaledLogNorm q.1 - g.neighborOffset .horizontal 1 q.2) (by simp [neighborLogRadius]) (by simp [logCellCoords])
    have l0 := neg_one_lt_scaledLogNorm_of_mem_tubeStrip hq
    have l1 := scaledLogNorm_lt_one_of_mem_tubeStrip hq
    have e : 5 / 3 ≤ g.neighborOffset .horizontal 1 q.2 := by
      by_contra hc; rw [not_le] at hc
      rcases k2 with k | k | k | k <;> linarith
    rw [show neighborLogRadius .horizontal 1 (g.scaledLogNorm q.1) (g.neighborOffset .horizontal 1 q.2) = 3 * g.neighborOffset .horizontal 1 q.2 / 4 + g.scaledLogNorm q.1 / 4 by
      simp [neighborLogRadius]] at hlj
    linarith
  · exact false_of_normalizedTubeChart_eq_of_not_neighbor hN (D := .horizontal) (D' := .horizontalNeg) (by decide) (by decide) hqd hx he.symm
  · exact false_of_normalizedTubeChart_eq_of_not_neighbor hN (D := .horizontalNegDeck) (D' := .horizontalDeck) (by decide) (by decide) hq' hy he'.symm

end MonopoleEquations.TorusEndBoxes
