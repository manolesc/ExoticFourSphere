import MonopoleEquations.QuotientGluingModel.GluingClassificationMiddleStrip
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace GluingClassification
variable {g : GluingData}

lemma lt_norm_of_lt_coord (m : ℝ × ℝ) (h : 35 < m.1 ∨ 35 < -m.1 ∨ 35 < m.2 ∨ 35 < -m.2) : 35 < ‖m‖ := by
  rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases h with h | h | h | h
  · left; exact lt_abs.2 (Or.inl h)
  · left; exact lt_abs.2 (Or.inr h)
  · right; exact lt_abs.2 (Or.inl h)
  · right; exact lt_abs.2 (Or.inr h)

lemma lt_norm_logCellCoords_of_not_isTorusEnd (D : TubeFace) (j : Fin 3) (hj : isTorusEnd D j = false) {ρ e : ℝ} (h0 : -1 < ρ) (h1 : ρ < 1)
    (he : 100 ≤ e) : 35 < ‖logCellCoords D j ρ e‖ := by
  revert hj
  cases D <;> fin_cases j <;> intro hj <;> simp [isTorusEnd] at hj <;> apply lt_norm_of_lt_coord <;> simp [logCellCoords] <;> first | (left; linarith) | (right; left; linarith) | (right; right; left; linarith) | (right; right; right; linarith)

def IsSectorFacePair (D D' : TubeFace) : Prop :=
  (D = .verticalInv ∧ D' = .verticalInvDeck) ∨ (D = .vertical ∧ D' = .horizontalNegDeck) ∨ (D = .verticalInv ∧ D' = .horizontal) ∨
  (D = .vertical ∧ D' = .verticalDeck) ∨ (D = .verticalDeck ∧ D' = .horizontalNeg) ∨ (D = .verticalInvDeck ∧ D' = .horizontalNeg)

lemma isSectorFacePair_sectors (i : Fin 6) : IsSectorFacePair (g.sectors i).chartFace (g.sectors i).adjacentFace := by
  fin_cases i <;> simp [GluingData.sectors, IsSectorFacePair]

lemma ne_of_isSectorFacePair {D D' : TubeFace} (h : IsSectorFacePair D D') : D ≠ D' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

lemma isTorusEnd_eq_false_of_neighbor_eq_adjacent {D D' : TubeFace} (h : IsSectorFacePair D D') (j : Fin 3) (hj : neighbor D j = D') : isTorusEnd D j = false := by
  revert hj
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases j <;> decide

lemma isTorusEnd_adjacent_eq_false_of_neighbor_eq {D D' : TubeFace} (h : IsSectorFacePair D D') (j : Fin 3) (hj : neighbor D' j = D) : isTorusEnd D' j = false := by
  revert hj
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases j <;> decide

lemma exists_sector_of_not_isTorusEnd (D : TubeFace) (j : Fin 3) (h : isTorusEnd D j = false) : ∃ i : Fin 6,
    ((g.sectors i).chartFace = D ∧ (g.sectors i).adjacentFace = neighbor D j) ∨ ((g.sectors i).adjacentFace = D ∧ (g.sectors i).chartFace = neighbor D j) := by
  revert h
  cases D <;> fin_cases j <;> intro h <;> simp [isTorusEnd] at h <;>
    first | (refine ⟨0, ?_⟩; simp [GluingData.sectors, neighbor]; done) | (refine ⟨1, ?_⟩; simp [GluingData.sectors, neighbor]; done) | (refine ⟨2, ?_⟩; simp [GluingData.sectors, neighbor]; done) | (refine ⟨3, ?_⟩; simp [GluingData.sectors, neighbor]; done) | (refine ⟨4, ?_⟩; simp [GluingData.sectors, neighbor]; done) | (refine ⟨5, ?_⟩; simp [GluingData.sectors, neighbor]; done)

end GluingClassification
end MonopoleEquations.BubbleGluing
