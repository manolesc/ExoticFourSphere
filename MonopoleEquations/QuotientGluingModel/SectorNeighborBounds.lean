import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SectorMembership
open MonopoleEquations.BubbleGluing

theorem neighbor_injective (D : TubeFace) (j j' : Fin 3) (h : neighbor D j = neighbor D j') : j = j' := by
  cases D <;> fin_cases j <;> fin_cases j' <;> simp_all [neighbor]

theorem neighbor_ne_self (D : TubeFace) (j : Fin 3) : neighbor D j ≠ D := by
  cases D <;> fin_cases j <;> simp [neighbor]

theorem chartFace_sectors_ne_adjacentFace (g : GluingData) (i : Fin 6) : (g.sectors i).chartFace ≠ (g.sectors i).adjacentFace := by
  fin_cases i <;> simp [GluingData.sectors]

def SectorJoinsNeighbor (g : GluingData) (D : TubeFace) (j : Fin 3) (i : Fin 6) : Prop :=
  ((g.sectors i).chartFace = D ∧ (g.sectors i).adjacentFace = neighbor D j) ∨ ((g.sectors i).adjacentFace = D ∧ (g.sectors i).chartFace = neighbor D j)

theorem cutLevel_ne_zero_of_sectorJoinsNeighbor (g : GluingData) (D : TubeFace) (j : Fin 3) (i : Fin 6) (h : SectorJoinsNeighbor g D j i) : cutLevel D j ≠ 0 := by
  unfold SectorJoinsNeighbor at h
  cases D <;> fin_cases j <;> fin_cases i <;> simp [GluingData.sectors, neighbor, cutLevel] at h ⊢

theorem exists_sectorJoinsNeighbor_of_cutLevel_ne_zero (g : GluingData) (D : TubeFace) (j : Fin 3) (h : cutLevel D j ≠ 0) : ∃ i, SectorJoinsNeighbor g D j i := by
  unfold SectorJoinsNeighbor
  cases D <;> fin_cases j <;> simp [cutLevel] at h <;>
    first
    | (refine ⟨0, ?_⟩; simp [GluingData.sectors, neighbor]; done) | (refine ⟨1, ?_⟩; simp [GluingData.sectors, neighbor]; done)
    | (refine ⟨2, ?_⟩; simp [GluingData.sectors, neighbor]; done) | (refine ⟨3, ?_⟩; simp [GluingData.sectors, neighbor]; done)
    | (refine ⟨4, ?_⟩; simp [GluingData.sectors, neighbor]; done) | (refine ⟨5, ?_⟩; simp [GluingData.sectors, neighbor]; done)

theorem cutLevel_nonneg (D : TubeFace) (j : Fin 3) : 0 ≤ cutLevel D j := by
  cases D <;> fin_cases j <;> simp [cutLevel]

theorem cutLevel_le_seventy (D : TubeFace) (j : Fin 3) : cutLevel D j ≤ 70 := by
  cases D <;> fin_cases j <;> simp [cutLevel] <;> norm_num

theorem neg_hundred_lt_of_neighborLogRadius_nonneg (D : TubeFace) (j : Fin 3) {ρ e : ℝ} (a0 : 0 ≤ ρ) (a1 : ρ < 50)
    (h : 0 ≤ neighborLogRadius D j ρ e) : -100 < e := by
  cases D <;> fin_cases j <;> simp [neighborLogRadius] at h ⊢ <;> linarith

theorem neighborLogRadius_nonneg_of_hundred_le (D : TubeFace) (j : Fin 3) {ρ e : ℝ} (a0 : 0 ≤ ρ) (a1 : ρ < 50)
    (h : 100 ≤ e) : 0 ≤ neighborLogRadius D j ρ e := by
  cases D <;> fin_cases j <;> simp [neighborLogRadius] <;> linarith

theorem neighborLogRadius_zero_nonneg (D : TubeFace) (j : Fin 3) {e : ℝ} (h : 0 ≤ e) : 0 ≤ neighborLogRadius D j 0 e := by
  cases D <;> fin_cases j <;> simp [neighborLogRadius] <;> linarith

theorem nonneg_of_neighborLogRadius_zero_nonneg (D : TubeFace) (j : Fin 3) {e : ℝ} (h : 0 ≤ neighborLogRadius D j 0 e) : 0 ≤ e := by
  cases D <;> fin_cases j <;> simp [neighborLogRadius] at h <;> linarith

theorem norm_prod_eq_max_abs (a b : ℝ) : ‖((a, b) : ℝ × ℝ)‖ = max |a| |b| := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]

theorem coord_le_or_le_of_thirtyFive_le_norm (p : ℝ × ℝ) (h : 35 ≤ ‖p‖) : 35 ≤ p.1 ∨ p.1 ≤ -35 ∨ 35 ≤ p.2 ∨ p.2 ≤ -35 := by
  obtain ⟨a, b⟩ := p
  rw [norm_prod_eq_max_abs, le_max_iff, le_abs, le_abs] at h
  rcases h with (h | h) | (h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl (by simp only at h ⊢; linarith))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (by simp only at h ⊢; linarith)))

theorem thirtyFive_le_norm_of_fst_le_neg {a b : ℝ} (h : a ≤ -35) : 35 ≤ ‖((a, b) : ℝ × ℝ)‖ := by
  rw [norm_prod_eq_max_abs]; exact le_max_of_le_left (le_trans (by linarith) (neg_le_abs a))
theorem thirtyFive_le_norm_of_thirtyFive_le_snd {a b : ℝ} (h : 35 ≤ b) : 35 ≤ ‖((a, b) : ℝ × ℝ)‖ := by
  rw [norm_prod_eq_max_abs]; exact le_max_of_le_right (le_trans h (le_abs_self b))
theorem thirtyFive_le_norm_of_snd_le_neg {a b : ℝ} (h : b ≤ -35) : 35 ≤ ‖((a, b) : ℝ × ℝ)‖ := by
  rw [norm_prod_eq_max_abs]; exact le_max_of_le_right (le_trans (by linarith) (neg_le_abs b))

theorem thirtyFive_le_norm_logCellCoords_zero_iff (D : TubeFace) (j : Fin 3) {e : ℝ} (he : 0 ≤ e) (h : cutLevel D j ≠ 0) :
    35 ≤ ‖logCellCoords D j 0 e‖ ↔ cutLevel D j ≤ e := by
  have nb1 : ∀ {a b : ℝ}, 35 ≤ a → 35 ≤ ‖((a, b) : ℝ × ℝ)‖ := by
    intro a b h
    rw [norm_prod_eq_max_abs]; exact le_max_of_le_left (le_trans h (le_abs_self a))
  constructor
  · intro H
    have H2 := coord_le_or_le_of_thirtyFive_le_norm _ H
    cases D <;> fin_cases j <;> simp [cutLevel] at h ⊢ <;>
      rcases H2 with H2 | H2 | H2 | H2 <;> norm_num [logCellCoords] at H2 <;> linarith
  · intro H
    cases D <;> fin_cases j <;> simp [cutLevel] at h H <;>
      first
      | (apply nb1; norm_num; linarith) | (apply thirtyFive_le_norm_of_fst_le_neg; norm_num; linarith)
      | (apply thirtyFive_le_norm_of_thirtyFive_le_snd; norm_num; linarith) | (apply thirtyFive_le_norm_of_snd_le_neg; norm_num; linarith)

theorem thirtyFive_le_norm_logCellCoords_of_le_one (D : TubeFace) (j : Fin 3) {ρ e : ℝ} (a0 : 0 ≤ ρ) (a1 : ρ ≤ 1) (he : 80 ≤ e)
    (h : cutLevel D j ≠ 0) : 35 ≤ ‖logCellCoords D j ρ e‖ := by
  have nb1 : ∀ {a b : ℝ}, 35 ≤ a → 35 ≤ ‖((a, b) : ℝ × ℝ)‖ := by
    intro a b h
    rw [norm_prod_eq_max_abs]; exact le_max_of_le_left (le_trans h (le_abs_self a))
  cases D <;> fin_cases j <;> simp [cutLevel] at h <;>
    first
    | (apply nb1; norm_num; linarith) | (apply thirtyFive_le_norm_of_fst_le_neg; norm_num; linarith)
    | (apply thirtyFive_le_norm_of_thirtyFive_le_snd; norm_num; linarith) | (apply thirtyFive_le_norm_of_snd_le_neg; norm_num; linarith)

end MonopoleEquations.SectorMembership
