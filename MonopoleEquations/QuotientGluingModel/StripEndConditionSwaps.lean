import MonopoleEquations.QuotientGluingModel.TransitionMapConjugationIdentities
open scoped ComplexConjugate
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GluingMapSymmetries
open MonopoleEquations.BubbleGluing

theorem stripEndCondition_horizontalNegDeck_neg_of_horizontal (j : Fin 3) (ρ e : ℝ) (hρ : |ρ| < 1) (h : StripEndCondition .horizontal j ρ e) : StripEndCondition .horizontalNegDeck j (-ρ) e := by
  obtain ⟨hρ1, hρ2⟩ := abs_lt.mp hρ
  fin_cases j <;>
  · obtain ⟨h1, h2⟩ := h
    simp [StripEndCondition, neighborLogRadius, logCellCoords] at h1 h2 ⊢
    first
    | linarith
    | exact ⟨by linarith, by norm_num⟩
    | (refine ⟨?_, ?_⟩ <;>
        rcases h2 with h | h <;> rcases lt_abs.mp h with h | h <;>
        first | linarith | (left; rw [lt_abs]; first | (left; linarith) | (right; linarith)) |
          (right; rw [lt_abs]; first | (left; linarith) | (right; linarith)))

theorem stripEndCondition_horizontal_neg_of_horizontalNegDeck (j : Fin 3) (ρ e : ℝ) (hρ : |ρ| < 1) (h : StripEndCondition .horizontalNegDeck j ρ e) : StripEndCondition .horizontal j (-ρ) e := by
  obtain ⟨hρ1, hρ2⟩ := abs_lt.mp hρ
  fin_cases j <;>
  · obtain ⟨h1, h2⟩ := h
    simp [StripEndCondition, neighborLogRadius, logCellCoords] at h1 h2 ⊢
    first
    | linarith
    | exact ⟨by linarith, by norm_num⟩
    | (refine ⟨?_, ?_⟩ <;>
        rcases h2 with h | h <;> rcases lt_abs.mp h with h | h <;>
        first | linarith | (left; rw [lt_abs]; first | (left; linarith) | (right; linarith)) |
          (right; rw [lt_abs]; first | (left; linarith) | (right; linarith)))

theorem stripEndCondition_vertical_neg_of_verticalInvDeck (j : Fin 3) (ρ e : ℝ) (hρ : |ρ| < 1) (h : StripEndCondition .verticalInvDeck j ρ e) : StripEndCondition .vertical (![1, 2, 0] j) (-ρ) e := by
  obtain ⟨hρ1, hρ2⟩ := abs_lt.mp hρ
  fin_cases j <;>
  · obtain ⟨h1, h2⟩ := h
    simp [StripEndCondition, neighborLogRadius, logCellCoords] at h1 h2 ⊢
    first
    | linarith
    | exact ⟨by linarith, by norm_num⟩
    | (refine ⟨?_, ?_⟩ <;>
        rcases h2 with h | h <;> rcases lt_abs.mp h with h | h <;>
        first | linarith | (left; rw [lt_abs]; first | (left; linarith) | (right; linarith)) |
          (right; rw [lt_abs]; first | (left; linarith) | (right; linarith)))

theorem stripEndCondition_verticalInvDeck_neg_of_vertical (j : Fin 3) (ρ e : ℝ) (hρ : |ρ| < 1) (h : StripEndCondition .vertical j ρ e) : StripEndCondition .verticalInvDeck (![2, 0, 1] j) (-ρ) e := by
  obtain ⟨hρ1, hρ2⟩ := abs_lt.mp hρ
  fin_cases j <;>
  · obtain ⟨h1, h2⟩ := h
    simp [StripEndCondition, neighborLogRadius, logCellCoords] at h1 h2 ⊢
    first
    | linarith
    | exact ⟨by linarith, by norm_num⟩
    | (refine ⟨?_, ?_⟩ <;>
        rcases h2 with h | h <;> rcases lt_abs.mp h with h | h <;>
        first | linarith | (left; rw [lt_abs]; first | (left; linarith) | (right; linarith)) |
          (right; rw [lt_abs]; first | (left; linarith) | (right; linarith)))

theorem stripEndCondition_verticalDeck_neg_swap (j : Fin 3) (ρ e : ℝ) (hρ : |ρ| < 1) (h : StripEndCondition .verticalDeck j ρ e) : StripEndCondition .verticalDeck (![2, 1, 0] j) (-ρ) e := by
  obtain ⟨hρ1, hρ2⟩ := abs_lt.mp hρ
  fin_cases j <;>
  · obtain ⟨h1, h2⟩ := h
    simp [StripEndCondition, neighborLogRadius, logCellCoords] at h1 h2 ⊢
    first
    | linarith
    | exact ⟨by linarith, by norm_num⟩
    | (refine ⟨?_, ?_⟩ <;>
        rcases h2 with h | h <;> rcases lt_abs.mp h with h | h <;>
        first | linarith | (left; rw [lt_abs]; first | (left; linarith) | (right; linarith)) |
          (right; rw [lt_abs]; first | (left; linarith) | (right; linarith)))

theorem stripEndCondition_verticalInv_neg_swap (j : Fin 3) (ρ e : ℝ) (hρ : |ρ| < 1) (h : StripEndCondition .verticalInv j ρ e) : StripEndCondition .verticalInv (![2, 1, 0] j) (-ρ) e := by
  obtain ⟨hρ1, hρ2⟩ := abs_lt.mp hρ
  fin_cases j <;>
  · obtain ⟨h1, h2⟩ := h
    simp [StripEndCondition, neighborLogRadius, logCellCoords] at h1 h2 ⊢
    first
    | linarith
    | exact ⟨by linarith, by norm_num⟩
    | (refine ⟨?_, ?_⟩ <;>
        rcases h2 with h | h <;> rcases lt_abs.mp h with h | h <;>
        first | linarith | (left; rw [lt_abs]; first | (left; linarith) | (right; linarith)) |
          (right; rw [lt_abs]; first | (left; linarith) | (right; linarith)))

theorem stripEndCondition_horizontalNeg_neg_swap (j : Fin 3) (ρ e : ℝ) (hρ : |ρ| < 1) (h : StripEndCondition .horizontalNeg j ρ e) : StripEndCondition .horizontalNeg (![1, 0, 2] j) (-ρ) e := by
  obtain ⟨hρ1, hρ2⟩ := abs_lt.mp hρ
  fin_cases j <;>
  · obtain ⟨h1, h2⟩ := h
    simp [StripEndCondition, neighborLogRadius, logCellCoords] at h1 h2 ⊢
    first
    | linarith
    | exact ⟨by linarith, by norm_num⟩
    | (refine ⟨?_, ?_⟩ <;>
        rcases h2 with h | h <;> rcases lt_abs.mp h with h | h <;>
        first | linarith | (left; rw [lt_abs]; first | (left; linarith) | (right; linarith)) |
          (right; rw [lt_abs]; first | (left; linarith) | (right; linarith)))

variable (g : GluingData)

theorem neighborOffset_horizontalNegDeck_conj (j : Fin 3) (w : ℂ) : g.neighborOffset .horizontalNegDeck j (conj w) = g.neighborOffset .horizontal j w := by
  fin_cases j <;> simp [GluingData.neighborOffset, scaledLogNorm_conj, localCoordAtOne_conj]

theorem neighborOffset_horizontal_conj (j : Fin 3) (w : ℂ) : g.neighborOffset .horizontal j (conj w) = g.neighborOffset .horizontalNegDeck j w := by
  fin_cases j <;> simp [GluingData.neighborOffset, scaledLogNorm_conj, localCoordAtOne_conj]

theorem neighborOffset_vertical_one_sub_inv {w : ℂ} (h0 : w ≠ 0) : g.neighborOffset .vertical 1 (1 - w⁻¹) = g.neighborOffset .verticalInvDeck 0 w ∧
    g.neighborOffset .vertical 2 (1 - w⁻¹) = g.neighborOffset .verticalInvDeck 1 w ∧ g.neighborOffset .vertical 0 (1 - w⁻¹) = g.neighborOffset .verticalInvDeck 2 w := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [GluingData.neighborOffset] <;> simp [transitionAtZero_one_sub_inv h0, transitionAtInfinity_one_sub_inv h0, localCoordAtOne_one_sub_inv h0, scaledLogNorm_neg]

theorem neighborOffset_verticalDeck_verticalInv_one_sub_conj (f : ℂ) : (g.neighborOffset .verticalDeck 0 (1 - conj f) = g.neighborOffset .verticalDeck 2 f ∧ g.neighborOffset .verticalDeck 1 (1 - conj f) = g.neighborOffset .verticalDeck 1 f ∧
    g.neighborOffset .verticalDeck 2 (1 - conj f) = g.neighborOffset .verticalDeck 0 f) ∧ (g.neighborOffset .verticalInv 0 (1 - conj f) = g.neighborOffset .verticalInv 2 f ∧
    g.neighborOffset .verticalInv 1 (1 - conj f) = g.neighborOffset .verticalInv 1 f ∧ g.neighborOffset .verticalInv 2 (1 - conj f) = g.neighborOffset .verticalInv 0 f) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [GluingData.neighborOffset] <;>
    simp [transitionAtZero_one_sub, transitionAtInfinity_one_sub, localCoordAtOne_one_sub, scaledLogNorm_neg, scaledLogNorm_conj, transitionAtZero_conj, transitionAtInfinity_conj, localCoordAtOne_conj]

theorem neighborOffset_horizontalNeg_inv_conj {w : ℂ} (h0 : w ≠ 0) : g.neighborOffset .horizontalNeg 0 (conj w)⁻¹ = g.neighborOffset .horizontalNeg 1 w ∧
    g.neighborOffset .horizontalNeg 1 (conj w)⁻¹ = g.neighborOffset .horizontalNeg 0 w ∧ g.neighborOffset .horizontalNeg 2 (conj w)⁻¹ = g.neighborOffset .horizontalNeg 2 w := by
  have hc : conj w ≠ 0 := by simpa using h0
  refine ⟨?_, ?_, ?_⟩ <;> simp only [GluingData.neighborOffset] <;>
    simp [localCoordAtOne_inv _ hc, scaledLogNorm_neg, scaledLogNorm_conj, scaledLogNorm_inv, localCoordAtOne_conj] <;> ring

end MonopoleEquations.GluingMapSymmetries
