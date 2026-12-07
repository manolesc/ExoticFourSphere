import MonopoleEquations.QuotientGluingModel.GluedPairRelation
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.GluedPairEquivalence

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def HasFoldPartner (M : QuotientModel g C X) (β : Bool) (u : ComplexTwoSpace) : Prop :=
  ∃ u0 ∈ g.middlePieceAwayFromCorners, g.FoldGluing ((.middle, β), u) ((.middle, !β), u0) ∧ (GluedPairRel M u u0 ∨ (u0 ∈ M.offFixedPieceAwayFromCorners → GluedPairRel M u0 u))

lemma mem_middlePieceAwayFromCorners_iff_cutLevel_le (hMem : TubeCoordMembership) (hg : g.IsAdmissible) {D : TubeFace} {q : ComplexTwoSpace} (h0 : q.1 ≠ 0) (h2 : q.2 ≠ 0)
    (h3 : q.2 ≠ 1) (h1 : ‖q.1‖ = 1) :
    q ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D q ∈ g.middlePieceAwayFromCorners ↔ ∀ j, cutLevel D j ≤ g.neighborOffset D j q.2 :=
  (hMem g hg D q h0 h2 h3).2.1 h1

lemma scaledLogNorm_neg_conj (z : ℂ) : g.scaledLogNorm (-conj z) = g.scaledLogNorm z := by simp [GluingData.scaledLogNorm, logNorm]

lemma transitionAtZero_one_sub_conj (w : ℂ) : transitionAtZero (1 - conj w) = -conj (localCoordAtOne w) := by
  simp only [transitionAtZero, localCoordAtOne, map_div₀, map_mul, map_sub, map_add, map_one, map_ofNat]
  rw [show (2 : ℂ) - (1 - conj w) = conj w + 1 by ring, neg_div', show -(2 * (conj w - 1)) = 2 * (1 - conj w) by ring]

lemma transitionAtInfinity_one_sub_conj (w : ℂ) : transitionAtInfinity (1 - conj w) = -conj (transitionAtInfinity w) := by
  simp only [transitionAtInfinity, map_div₀, map_mul, map_sub, map_one, map_ofNat]
  rw [show 2 * (1 - conj w) - 1 = -(2 * conj w - 1) by ring, div_neg]

lemma localCoordAtOne_one_sub_conj (w : ℂ) : localCoordAtOne (1 - conj w) = -conj (transitionAtZero w) := by
  simp only [transitionAtZero, localCoordAtOne, map_div₀, map_mul, map_sub, map_one, map_ofNat]
  rw [neg_div', show 1 - conj w - 1 = -conj w by ring, show 1 - conj w + 1 = 2 - conj w by ring]
  ring

lemma neighborOffset_vertical {D : TubeFace} (hD : D = .verticalDeck ∨ D = .verticalInv) (w : ℂ) : g.neighborOffset D 0 w = g.scaledLogNorm (transitionAtZero w) + 2000 / 3 ∧
    g.neighborOffset D 1 w = g.scaledLogNorm (transitionAtInfinity w) + 1000 ∧ g.neighborOffset D 2 w = g.scaledLogNorm (localCoordAtOne w) + 2000 / 3 := by
  rcases hD with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

lemma neighborOffset_vertical_one_sub_conj {D : TubeFace} (hD : D = .verticalDeck ∨ D = .verticalInv) (w : ℂ) : g.neighborOffset D 0 (1 - conj w) = g.neighborOffset D 2 w ∧
    g.neighborOffset D 1 (1 - conj w) = g.neighborOffset D 1 w ∧ g.neighborOffset D 2 (1 - conj w) = g.neighborOffset D 0 w := by
  obtain ⟨a0, a1, a2⟩ := neighborOffset_vertical (g := g) hD (1 - conj w)
  obtain ⟨b0, b1, b2⟩ := neighborOffset_vertical (g := g) hD w
  rw [a0, a1, a2, b0, b1, b2, transitionAtZero_one_sub_conj, transitionAtInfinity_one_sub_conj, localCoordAtOne_one_sub_conj, scaledLogNorm_neg_conj, scaledLogNorm_neg_conj, scaledLogNorm_neg_conj]
  exact ⟨rfl, rfl, rfl⟩

lemma cutLevel_vertical_zero_eq_two {D : TubeFace} (hD : D = .verticalDeck ∨ D = .verticalInv) : cutLevel D 0 = cutLevel D 2 := by
  rcases hD with rfl | rfl <;> rfl

lemma not_eq_xor_true (β : Bool) : (!β) = xor β true := by cases β <;> rfl

lemma normalizedTubeChart_mem_of_eq {D : TubeFace} {q : ComplexTwoSpace} {u : ComplexTwoSpace} (he : g.normalizedTubeChart D q = u) (hu : u ∈ g.middlePieceAwayFromCorners) : g.normalizedTubeChart D q ∈ g.middlePieceAwayFromCorners := by
  rw [he]; exact hu

lemma verticalFoldingMap_mem_middlePieceAwayFromCorners (hg : g.IsAdmissible) (hMem : TubeCoordMembership) {D : TubeFace} (hD : D = .verticalDeck ∨ D = .verticalInv) {q : ComplexTwoSpace}
    (hq : q ∈ g.normalizedTubeDomain D) (hPc : g.normalizedTubeChart D q ∈ g.middlePieceAwayFromCorners) (h1 : ‖q.1‖ = 1) (hne : q.1 ≠ 0) :
    verticalFoldingMap q ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D (verticalFoldingMap q) ∈ g.middlePieceAwayFromCorners ∧ ‖(verticalFoldingMap q).1‖ = 1 := by
  have hw0 : q.2 ≠ 0 := hq.1
  have hw1 : q.2 ≠ 1 := hq.2.1
  have hn : ‖(verticalFoldingMap q).1‖ = 1 := by simp [verticalFoldingMap, norm_inv, h1]
  have H := (mem_middlePieceAwayFromCorners_iff_cutLevel_le hMem hg hne hw0 hw1 h1).mp ⟨hq, hPc⟩
  have a0 : (verticalFoldingMap q).1 ≠ 0 := by simp [verticalFoldingMap, hne]
  have a2 : (verticalFoldingMap q).2 ≠ 0 := by
    show 1 - conj q.2 ≠ 0
    intro h; apply hw1
    rw [← Complex.conj_conj q.2, show conj q.2 = 1 by linear_combination -h]; simp
  have a3 : (verticalFoldingMap q).2 ≠ 1 := by
    show 1 - conj q.2 ≠ 1
    intro h; apply hw0
    exact (map_eq_zero _).mp (show conj q.2 = 0 by linear_combination -h)
  obtain ⟨e0, e1, e2⟩ := neighborOffset_vertical_one_sub_conj (g := g) hD q.2
  have hlo := cutLevel_vertical_zero_eq_two hD
  have H' := (mem_middlePieceAwayFromCorners_iff_cutLevel_le hMem hg a0 a2 a3 hn).mpr (by
    intro j; fin_cases j
    · show cutLevel D 0 ≤ g.neighborOffset D 0 (1 - conj q.2); rw [e0, hlo]; exact H 2
    · show cutLevel D 1 ≤ g.neighborOffset D 1 (1 - conj q.2); rw [e1]; exact H 1
    · show cutLevel D 2 ≤ g.neighborOffset D 2 (1 - conj q.2); rw [e2, ← hlo]; exact H 0)
  exact ⟨H'.1, H'.2, hn⟩

lemma hasFoldPartner_verticalDeck (M : QuotientModel g C X) (hg : g.IsAdmissible) (hMem : TubeCoordMembership) (hPcMt : g.middlePieceAwayFromCorners ⊆ g.middleDomain)
    {u : ComplexTwoSpace} (hu : u ∈ M.offFixedPieceAwayFromCorners) {q : ComplexTwoSpace} (hq : q ∈ g.normalizedTubeDomain .verticalDeck) (he : g.normalizedTubeChart .verticalDeck q = u)
    (h1 : ‖q.1‖ = 1) (hne : q.1 ≠ 0) (β : Bool) : HasFoldPartner M β u := by
  obtain ⟨hq0, hPc0, -⟩ := verticalFoldingMap_mem_middlePieceAwayFromCorners hg hMem (Or.inl rfl) hq (normalizedTubeChart_mem_of_eq he hu.1) h1 hne
  refine ⟨_, hPc0, Or.inl ⟨rfl, rfl, not_eq_xor_true β, hPcMt hu.1, hPcMt hPc0, q, hq, _, hq0, he, rfl,
    by rw [scaledLogNorm_eq_zero_of_norm_eq_one h1]; norm_num, rfl⟩,
    Or.inl ⟨π, Or.inr (Or.inr (Or.inl ⟨⟨q, hq, h1, hu, he.symm, rfl⟩, rfl⟩))⟩⟩

lemma hasFoldPartner_verticalInv (M : QuotientModel g C X) (hg : g.IsAdmissible) (hMem : TubeCoordMembership) (hPcMt : g.middlePieceAwayFromCorners ⊆ g.middleDomain)
    {u : ComplexTwoSpace} (hu : u ∈ M.offFixedPieceAwayFromCorners) {q : ComplexTwoSpace} (hq : q ∈ g.normalizedTubeDomain .verticalInv) (he : g.normalizedTubeChart .verticalInv q = u)
    (h1 : ‖q.1‖ = 1) (hne : q.1 ≠ 0) (β : Bool) : HasFoldPartner M β u := by
  obtain ⟨hq0, hPc0, -⟩ := verticalFoldingMap_mem_middlePieceAwayFromCorners hg hMem (Or.inr rfl) hq (normalizedTubeChart_mem_of_eq he hu.1) h1 hne
  refine ⟨_, hPc0, Or.inr (Or.inl ⟨rfl, rfl, not_eq_xor_true β, hPcMt hu.1, hPcMt hPc0, q, hq, _, hq0, he, rfl,
    by rw [scaledLogNorm_eq_zero_of_norm_eq_one h1]; norm_num, rfl⟩),
    Or.inl ⟨π, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨q, hq, h1, hu, he.symm, rfl⟩, rfl⟩)))⟩⟩

lemma localCoordAtOne_inv_conj {w : ℂ} (hw : w ≠ 0) : localCoordAtOne (conj w)⁻¹ = -conj (localCoordAtOne w) := by
  have hz : conj w ≠ 0 := (map_ne_zero _).mpr hw
  simp only [localCoordAtOne, map_div₀, map_mul, map_sub, map_add, map_one, map_ofNat]
  rw [show (conj w)⁻¹ - 1 = (1 - conj w) / conj w by field_simp,
    show (conj w)⁻¹ + 1 = (1 + conj w) / conj w by field_simp,
    mul_div_assoc', div_div_div_cancel_right₀ hz, neg_div', show -(2 * (conj w - 1)) = 2 * (1 - conj w) by ring,
    add_comm (conj w) 1]

lemma scaledLogNorm_inv_conj (w : ℂ) : g.scaledLogNorm (conj w)⁻¹ = -g.scaledLogNorm w := scaledLogNorm_eq_neg_of_norm_eq_inv (by simp [norm_inv])

lemma inv_conj_ne_one {w : ℂ} (hw : w ≠ 1) : (conj w)⁻¹ ≠ 1 := by
  intro h; apply hw
  rw [← Complex.conj_conj w, inv_eq_one.mp h]; simp

lemma horizontalNegFoldingMap_horizontalNegFoldingMap (p : ComplexTwoSpace) : horizontalNegFoldingMap (horizontalNegFoldingMap p) = p := by simp [horizontalNegFoldingMap]

lemma hasFoldPartner_horizontalNeg (M : QuotientModel g C X) (hg : g.IsAdmissible) (hMem : TubeCoordMembership) (hPcMt : g.middlePieceAwayFromCorners ⊆ g.middleDomain)
    (hOff : ∀ p ∈ g.normalizedTubeDomain .horizontalNeg, ‖p.1‖ = 1 → g.normalizedTubeChart .horizontalNeg p ∈ g.middlePieceAwayFromCorners → (g.normalizedTubeChart .horizontalNeg p ∈ M.offFixedPiece ↔ ‖p.2‖ ≠ 1))
    {u : ComplexTwoSpace} (hu : u ∈ M.offFixedPieceAwayFromCorners) {q : ComplexTwoSpace} (hq : q ∈ g.normalizedTubeDomain .horizontalNeg) (he : g.normalizedTubeChart .horizontalNeg q = u)
    (h1 : ‖q.1‖ = 1) (hne : q.1 ≠ 0) (β : Bool) : HasFoldPartner M β u := by
  have hw0 : q.2 ≠ 0 := hq.1
  have hw1 : q.2 ≠ 1 := hq.2.1
  have H := (mem_middlePieceAwayFromCorners_iff_cutLevel_le hMem hg hne hw0 hw1 h1).mp ⟨hq, normalizedTubeChart_mem_of_eq he hu.1⟩
  have hn0 : ‖(horizontalNegFoldingMap q).1‖ = 1 := by simp [horizontalNegFoldingMap, norm_inv, h1]
  have a0 : (horizontalNegFoldingMap q).1 ≠ 0 := by simp [horizontalNegFoldingMap, hne]
  have a2 : (horizontalNegFoldingMap q).2 ≠ 0 := by simp [horizontalNegFoldingMap, hw0]
  have a3 : (horizontalNegFoldingMap q).2 ≠ 1 := inv_conj_ne_one hw1
  have hx : localCoordAtOne (conj q.2)⁻¹ = -conj (localCoordAtOne q.2) := localCoordAtOne_inv_conj hw0
  have H' := (mem_middlePieceAwayFromCorners_iff_cutLevel_le (D := .horizontalNeg) hMem hg a0 a2 a3 hn0).mpr (by
    intro j; fin_cases j
    · show (35 : ℝ) ≤ g.scaledLogNorm (conj q.2)⁻¹ + 1000 / 3
      have := H 1; change (35 : ℝ) ≤ 1000 / 3 - g.scaledLogNorm q.2 at this
      rw [scaledLogNorm_inv_conj]; linarith
    · show (35 : ℝ) ≤ 1000 / 3 - g.scaledLogNorm (conj q.2)⁻¹
      have := H 0; change (35 : ℝ) ≤ g.scaledLogNorm q.2 + 1000 / 3 at this
      rw [scaledLogNorm_inv_conj]; linarith
    · show (0 : ℝ) ≤ g.scaledLogNorm (localCoordAtOne (conj q.2)⁻¹) + 1000
      have := H 2; change (0 : ℝ) ≤ g.scaledLogNorm (localCoordAtOne q.2) + 1000 at this
      rw [hx, scaledLogNorm_neg_conj]; exact this)
  obtain ⟨hq0, hPc0⟩ := H'
  have hY : u ∈ M.offFixedPiece := ⟨middlePieceAwayFromCorners_subset_setOfLogRadiusGe hu.1, hu.2⟩
  have hne1 : ‖q.2‖ ≠ 1 := (hOff q hq h1 (normalizedTubeChart_mem_of_eq he hu.1)).mp (by rw [he]; exact hY)
  refine ⟨_, hPc0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, not_eq_xor_true β, hPcMt hu.1, hPcMt hPc0, q, hq, _, hq0,
    he, rfl, by rw [scaledLogNorm_eq_zero_of_norm_eq_one h1]; norm_num, rfl⟩)), ?_⟩
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · refine Or.inr fun hY0 => ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨horizontalNegFoldingMap q, hq0, hn0, ?_, hY0, rfl,
      by rw [horizontalNegFoldingMap_horizontalNegFoldingMap, he], rfl⟩))))⟩
    show 1 < ‖(conj q.2)⁻¹‖
    rw [norm_inv, Complex.norm_conj]
    exact one_lt_inv₀ (norm_pos_iff.mpr hw0) |>.mpr hlt
  · exact Or.inl ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, h1, hgt, hu, he.symm, rfl, rfl⟩))))⟩

end MonopoleEquations.GluedPairEquivalence
