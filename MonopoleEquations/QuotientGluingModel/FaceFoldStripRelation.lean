import MonopoleEquations.QuotientGluingModel.FaceFoldCutoffConjugation
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace FaceFold
variable {g : GluingData}

def IsFaceFold (g : GluingData) (D : TubeFace) (W : ComplexTwoSpace → ComplexTwoSpace → Prop) : Prop :=
  (D = .verticalDeck ∧ W = fun p p' => p' = verticalFoldingMap p) ∨ (D = .verticalInv ∧ W = fun p p' => p' = verticalFoldingMap p) ∨
  (D = .horizontalNeg ∧ W = fun p p' => p' = horizontalNegFoldingMap p) ∨ (D = .horizontalDeck ∧ W = g.HorizontalDeckFoldRel)

lemma foldGluing_iff {a b : LabeledPiece × ComplexTwoSpace} : g.FoldGluing a b ↔ ∃ D W, IsFaceFold g D W ∧ g.TubeGluing D D true W a b := by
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

lemma isSecondFoldFace_of_isFaceFold {D : TubeFace} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} (h : IsFaceFold g D W) : IsSecondFoldFace D := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [IsSecondFoldFace]

structure IsStripFoldRel (g : GluingData) (D : TubeFace) (W : ComplexTwoSpace → ComplexTwoSpace → Prop) : Prop where
  exists_rel_of_mem_strip : ∀ p ∈ g.tubeStrip D 1, ∃ p' ∈ g.tubeStrip D 1, W p p'
  scaledLogNorm_fst_eq_neg_of_rel : ∀ p ∈ g.tubeStrip D 1, ∀ p', W p p' → g.scaledLogNorm p'.1 = -g.scaledLogNorm p.1
  symm : ∀ p ∈ g.tubeStrip D 1, ∀ p' ∈ g.tubeStrip D 1, W p p' → W p' p
  exists_smoothLocalDiffeomorph_of_rel : ∀ p ∈ g.tubeStrip D 1, ∀ p' ∈ g.tubeStrip D 1, W p p' →
    ∃ ψ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt ψ p ∧ ψ p = p' ∧ ∀ᶠ u in 𝓝 p, W u (ψ u) ∧ ψ u ∈ g.tubeStrip D 1

lemma isStripFoldRel_graph_of_involutive (hS : g.NormalizedTubeChartProperties) {D : TubeFace} {f : ComplexTwoSpace → ComplexTwoSpace} (hG : g.IsStripGluingMap D D f)
    (hinv : ∀ p, f (f p) = p) : IsStripFoldRel g D (fun p p' => p' = f p) where
  exists_rel_of_mem_strip p hp := ⟨f p, hG.1.mapsTo hp, rfl⟩
  scaledLogNorm_fst_eq_neg_of_rel := by rintro p hp _ rfl; exact (hG.2 p hp).1
  symm := by rintro p hp _ _ rfl; exact (hinv p).symm
  exists_smoothLocalDiffeomorph_of_rel := by
    rintro p hp _ _ rfl
    refine ⟨f, (hG.2 p hp).2, rfl, ?_⟩
    filter_upwards [(hS.isOpen_tubeStrip D 1).mem_nhds hp] with u hu
    exact ⟨rfl, hG.1.mapsTo hu⟩

lemma isStripFoldRel_horizontalDeck (hS : g.NormalizedTubeChartProperties) (hg : g.IsAdmissible) (h23 : HorizontalDeckFoldRelProperties) : IsStripFoldRel g .horizontalDeck g.HorizontalDeckFoldRel where
  exists_rel_of_mem_strip := (h23 g hg).2.1
  scaledLogNorm_fst_eq_neg_of_rel p hp p' h := ((h23 g hg).1 p p' hp.1 h).2.1
  symm p hp p' _ h := ((h23 g hg).1 p p' hp.1 h).1
  exists_smoothLocalDiffeomorph_of_rel p hp p' hp' h := by
    obtain ⟨ψ, hψ, hψp, hev⟩ := (h23 g hg).2.2.2.1 p p' hp.1 h
    refine ⟨ψ, hψ, hψp, ?_⟩
    have hm := (continuousAt_of_isSmoothLocalDiffeomorphAt hψ).eventually_mem ((hS.isOpen_tubeStrip _ 1).mem_nhds (hψp ▸ hp'))
    filter_upwards [hev, hm] with u h1 h2
    exact ⟨h1, h2⟩

lemma isStripFoldRel_of_isFaceFold (hS : g.NormalizedTubeChartProperties) (hg : g.IsAdmissible) (hF : FoldingMapsAreInvolutions) (h23 : HorizontalDeckFoldRelProperties) {D : TubeFace}
    {W : ComplexTwoSpace → ComplexTwoSpace → Prop} (h : IsFaceFold g D W) : IsStripFoldRel g D W := by
  obtain ⟨f1, f2, f3, i1, i2, -⟩ := hF g hg
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact isStripFoldRel_graph_of_involutive hS f1 i1
  · exact isStripFoldRel_graph_of_involutive hS f2 i1
  · exact isStripFoldRel_graph_of_involutive hS f3 i2
  · exact isStripFoldRel_horizontalDeck hS hg h23

lemma bool_ne_xor_true {x : Bool} (h : x = xor x true) : False := by cases x <;> simp at h
lemma false_of_eq_xor_true_of_eq_xor_false {x y : Bool} (h1 : y = xor x true) (h2 : y = xor x false) : False := by
  revert h1 h2; cases x <;> cases y <;> decide
lemma false_of_eq_xor_true_of_eq_xor_false_symm {x y : Bool} (h1 : y = xor x true) (h2 : x = xor y false) : False := by
  revert h1 h2; cases x <;> cases y <;> decide
lemma bool_eq_xor_true_symm {x y : Bool} (h : y = xor x true) : x = xor y true := by
  revert h; cases x <;> cases y <;> decide

lemma exists_mem_tubeStrip_of_tubeGluing (hM : g.MiddleDomainProperties) {D : TubeFace} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} (hG : IsStripFoldRel g D W) {fl : Bool}
    {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing D D fl W a b) :
    ∃ p ∈ g.tubeStrip D 1, ∃ p' ∈ g.tubeStrip D 1, g.normalizedTubeChart D p = a.2 ∧ g.normalizedTubeChart D p' = b.2 ∧ W p p' := by
  obtain ⟨-, -, -, haM, hbM, p, hp, p', hp', hpa, hpb, hl, hW⟩ := h
  have hpS : p ∈ g.tubeStrip D 1 := mem_tubeStrip_one_of_mem_middleDomain hM hp (by rw [hpa]; exact haM) hl
  have hl' : g.scaledLogNorm p'.1 = -g.scaledLogNorm p.1 := hG.scaledLogNorm_fst_eq_neg_of_rel p hpS p' hW
  have hl1 : g.scaledLogNorm p'.1 < 1 := by rw [hl']; linarith [neg_one_lt_scaledLogNorm_of_mem_tubeStrip hpS]
  exact ⟨p, hpS, p', mem_tubeStrip_one_of_mem_middleDomain hM hp' (by rw [hpb]; exact hbM) hl1, hpa, hpb, hW⟩

lemma tubeGluing_of_mem_tubeStrip (hM : g.MiddleDomainProperties) {D : TubeFace} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} {a : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 = .middle)
    (haM : a.2 ∈ g.middleDomain) {p p' : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) (hpa : g.normalizedTubeChart D p = a.2)
    (hp' : p' ∈ g.tubeStrip D 1) (hW : W p p') :
    g.TubeGluing D D true W a ((.middle, !a.1.2), g.normalizedTubeChart D p') :=
  ⟨ha, rfl, by simp, haM, (mem_middleDomain_of_mem_tubeStrip hM hp').2, p, (mem_middleDomain_of_mem_tubeStrip hM hp).1, p', (mem_middleDomain_of_mem_tubeStrip hM hp').1,
    hpa, rfl, scaledLogNorm_lt_one_of_mem_tubeStrip hp, hW⟩

lemma exists_localDiffeomorph_of_tubeGluing (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) {D : TubeFace} {W : ComplexTwoSpace → ComplexTwoSpace → Prop}
    (hG : IsStripFoldRel g D W) {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing D D true W a b) :
    ∃ φ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt φ a.2 ∧ φ a.2 = b.2 ∧
      ∀ᶠ u in 𝓝 a.2, g.TubeGluing D D true W (a.1, u) (b.1, φ u) := by
  obtain ⟨p, hp, p', hp', hpa, hpb, hW⟩ := exists_mem_tubeStrip_of_tubeGluing hM hG h
  obtain ⟨ha1, hb1, hlab, -, -, -⟩ := h
  obtain ⟨ψ, hψ, hψp, hev⟩ := hG.exists_smoothLocalDiffeomorph_of_rel p hp p' hp' hW
  obtain ⟨L, dL, eL, cL, rL⟩ := exists_local_inverse (hS.isSmoothLocalDiffeomorphAt_normalizedTubeChart D p (mem_middleDomain_of_mem_tubeStrip hM hp).1)
  rw [hpa] at dL eL cL rL
  have tL : Tendsto L (𝓝 a.2) (𝓝 p) := by have := cL.tendsto; rwa [eL] at this
  refine ⟨g.normalizedTubeChart D ∘ ψ ∘ L, ?_, ?_, ?_⟩
  · have d1 : IsSmoothLocalDiffeomorphAt (ψ ∘ L) a.2 := isSmoothLocalDiffeomorphAt_comp dL (by rw [eL]; exact hψ)
    exact isSmoothLocalDiffeomorphAt_comp d1 (by simp only [Function.comp_apply, eL, hψp]; exact hS.isSmoothLocalDiffeomorphAt_normalizedTubeChart D _ (mem_middleDomain_of_mem_tubeStrip hM hp').1)
  · simp only [Function.comp_apply, eL, hψp, hpb]
  · have hq : ∀ᶠ q in 𝓝 p, q ∈ g.tubeStrip D 1 ∧ (W q (ψ q) ∧ ψ q ∈ g.tubeStrip D 1) :=
      Filter.Eventually.and ((hS.isOpen_tubeStrip D 1).mem_nhds hp) hev
    filter_upwards [rL, tL.eventually hq] with u hu ⟨hq1, hW1, hq2⟩
    exact ⟨ha1, hb1, hlab, by rw [← hu]; exact (mem_middleDomain_of_mem_tubeStrip hM hq1).2, (mem_middleDomain_of_mem_tubeStrip hM hq2).2, L u,
      (mem_middleDomain_of_mem_tubeStrip hM hq1).1, ψ (L u), (mem_middleDomain_of_mem_tubeStrip hM hq2).1, hu, rfl, scaledLogNorm_lt_one_of_mem_tubeStrip hq1, hW1⟩

lemma not_meets_horizontal_and_horizontalNegDeck (hN : g.TubeNeighborProperties) {D : TubeFace} (hD : IsSecondFoldFace D) {x y q q' : ComplexTwoSpace} (hx : x ∈ g.normalizedTubeDomain D)
    (hl : g.scaledLogNorm x.1 < 1) (hq : q ∈ g.tubeStrip .horizontal 1) (hqd : q ∈ g.normalizedTubeDomain .horizontal)
    (he : g.normalizedTubeChart D x = g.normalizedTubeChart .horizontal q) (hy : y ∈ g.normalizedTubeDomain D) (hq' : q' ∈ g.normalizedTubeDomain .horizontalNegDeck)
    (he' : g.normalizedTubeChart D y = g.normalizedTubeChart .horizontalNegDeck q') : False := by
  rcases hD with rfl | rfl | rfl | rfl
  · exact normalizedTubeChart_ne_of_ne_neighbor hN (D := .horizontalNegDeck) (D' := .verticalDeck) (by decide) (by decide) hq' hy he'.symm
  · obtain ⟨j, hj, hlj, -⟩ := hN.neighbor_of_normalizedTubeChart_eq .horizontal .verticalInv (by decide) q hqd x hx he.symm
    have : j = 1 := neighbor_injective .horizontal j 1 (hj.symm.trans rfl)
    subst this
    obtain ⟨k1, k2⟩ := neg_one_lt_neighborLogRadius_and_logCellCoords_gt hq 1 (X := 3 * g.neighborOffset .horizontal 1 q.2 / 4 + g.scaledLogNorm q.1 / 4)
      (a := -g.neighborOffset .horizontal 1 q.2) (b := g.scaledLogNorm q.1 - g.neighborOffset .horizontal 1 q.2) (by simp [neighborLogRadius]) (by simp [logCellCoords])
    have l0 := neg_one_lt_scaledLogNorm_of_mem_tubeStrip hq
    have l1 := scaledLogNorm_lt_one_of_mem_tubeStrip hq
    have e : 5 / 3 ≤ g.neighborOffset .horizontal 1 q.2 := by
      by_contra hc; rw [not_le] at hc
      rcases k2 with k | k | k | k <;> linarith
    rw [show neighborLogRadius .horizontal 1 (g.scaledLogNorm q.1) (g.neighborOffset .horizontal 1 q.2) = 3 * g.neighborOffset .horizontal 1 q.2 / 4 + g.scaledLogNorm q.1 / 4 by
      simp [neighborLogRadius]] at hlj
    linarith
  · exact normalizedTubeChart_ne_of_ne_neighbor hN (D := .horizontal) (D' := .horizontalNeg) (by decide) (by decide) hqd hx he.symm
  · exact normalizedTubeChart_ne_of_ne_neighbor hN (D := .horizontalNegDeck) (D' := .horizontalDeck) (by decide) (by decide) hq' hy he'.symm

end FaceFold
end MonopoleEquations.BubbleGluing
