import MonopoleEquations.QuotientGluingModel.RadialRegionFiniteHomology

open Set

noncomputable section
namespace MonopoleEquations
namespace RadialRegionHomology
open FourManifoldQuotient MonopoleEquations.BubbleGluing

theorem exists_neighborLogRadius_eq_linear (D : TubeFace) (j : Fin 3) : ∃ a b : ℝ, ∀ ρ e, neighborLogRadius D j ρ e = a * ρ + b * e := by
  cases D <;> fin_cases j
  all_goals first
    | (refine ⟨1, 3 / 4, fun ρ e => ?_⟩; simp [neighborLogRadius] <;> ring1)
    | (refine ⟨0, 1, fun ρ e => ?_⟩; simp [neighborLogRadius] <;> ring1)
    | (refine ⟨1 / 2, 3 / 8, fun ρ e => ?_⟩; simp [neighborLogRadius] <;> ring1)
    | (refine ⟨1 / 4, 3 / 4, fun ρ e => ?_⟩; simp [neighborLogRadius] <;> ring1)
    | (refine ⟨1, 1, fun ρ e => ?_⟩; simp [neighborLogRadius] <;> ring1)
    | (refine ⟨-1, 1, fun ρ e => ?_⟩; simp [neighborLogRadius] <;> ring1)

theorem continuous_neighborLogRadius (D : TubeFace) (j : Fin 3) : Continuous fun z : ℝ × ℝ => neighborLogRadius D j z.1 z.2 := by
  obtain ⟨a, b, h⟩ := exists_neighborLogRadius_eq_linear D j
  simp only [h]; fun_prop

theorem neighborLogRadius_pos (D : TubeFace) (j : Fin 3) {ρ e : ℝ} (hρ : |ρ| < 1) (he : 80 ≤ e) : 0 < neighborLogRadius D j ρ e := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hρ
  cases D <;> fin_cases j <;> simp [neighborLogRadius] <;> linarith

theorem logCellCoords_of_isTorusEnd (D : TubeFace) (j : Fin 3) (hJ : isTorusEnd D j = true) (ρ e : ℝ) : logCellCoords D j ρ e = (31, 0) := by
  cases D <;> fin_cases j <;> simp_all [logCellCoords, isTorusEnd]

theorem lt_norm_logCellCoords (D : TubeFace) (j : Fin 3) (hJ : isTorusEnd D j = false) {ρ e : ℝ} (hρ : |ρ| < 1) (he : 80 ≤ e) :
    35 < ‖logCellCoords D j ρ e‖ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hρ
  cases D <;> fin_cases j <;> simp_all [logCellCoords, isTorusEnd, Prod.norm_def, lt_abs]
  all_goals first
    | (left; left; linarith) | (left; right; linarith) | (right; left; linarith) | (right; right; linarith)
    | linarith

theorem continuous_logCellCoords (D : TubeFace) (j : Fin 3) : Continuous fun z : ℝ × ℝ => logCellCoords D j z.1 z.2 := by
  cases D <;> fin_cases j <;> simp [logCellCoords] <;> exact ⟨by fun_prop, by fun_prop⟩

theorem isOpen_neckConditions (D : TubeFace) (j : Fin 3) : IsOpen (neckConditions D j) := by
  by_cases h : isTorusEnd D j = false
  · have : neckConditions D j = {z : ℝ × ℝ | 0 < neighborLogRadius D j z.1 z.2} ∩ {z | -100 < z.2} ∩
        {z | 35 < ‖logCellCoords D j z.1 z.2‖} := by
      ext z; simp only [neckConditions, mem_ofPred_eq, mem_inter_iff]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c h⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, fun _ => c⟩⟩
    rw [this]
    exact ((isOpen_lt continuous_const (continuous_neighborLogRadius D j)).inter (isOpen_lt continuous_const continuous_snd)).inter
      (isOpen_lt continuous_const (continuous_logCellCoords D j).norm)
  · have : neckConditions D j = {z : ℝ × ℝ | 0 < neighborLogRadius D j z.1 z.2} ∩ {z | -100 < z.2} := by
      ext z; simp only [neckConditions, mem_ofPred_eq, mem_inter_iff]
      exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, fun h' => absurd h' h⟩⟩
    rw [this]
    exact (isOpen_lt continuous_const (continuous_neighborLogRadius D j)).inter (isOpen_lt continuous_const continuous_snd)

theorem mem_neckConditions_of_le (D : TubeFace) (j : Fin 3) {ρ : ℝ} (hρ : |ρ| < 1) (r : ℝ) (hr : 80 ≤ r) : (ρ, r) ∈ neckConditions D j :=
  ⟨neighborLogRadius_pos D j hρ hr, by linarith, fun hJ => lt_norm_logCellCoords D j hJ hρ hr⟩

theorem exists_linear_cellCondition_iff_of_pos (D : TubeFace) (j : Fin 3) : ∃ c a b : ℝ, ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ e, 0 < neighborLogRadius D j ρ e →
    ((isTorusEnd D j = false → 35 < ‖logCellCoords D j ρ e‖) ↔ c < a * ρ + b * e) := by
  cases D <;> fin_cases j
  all_goals first
    | (refine ⟨-1, 0, 0, fun ρ hρ e hn => ?_⟩; simp [logCellCoords, neighborLogRadius, isTorusEnd, Prod.norm_def] at hn ⊢; done)
    | (refine ⟨70, 4, 1, ?_⟩; intro ρ hρ e hn; obtain ⟨h1, h2⟩ := hρ
       simp [logCellCoords, neighborLogRadius, isTorusEnd, Prod.norm_def, lt_abs] at hn ⊢
       constructor
       · rintro ((h | h) | (h | h)) <;> linarith
       · intro h
         first | (left; left; linarith) | (left; right; linarith) | (right; left; linarith) | (right; right; linarith))
    | (refine ⟨35, 0, 1, ?_⟩; intro ρ hρ e hn; obtain ⟨h1, h2⟩ := hρ
       simp [logCellCoords, neighborLogRadius, isTorusEnd, Prod.norm_def, lt_abs] at hn ⊢
       constructor
       · rintro ((h | h) | (h | h)) <;> linarith
       · intro h
         first | (left; left; linarith) | (left; right; linarith) | (right; left; linarith) | (right; right; linarith))
    | (refine ⟨70, -4, 1, ?_⟩; intro ρ hρ e hn; obtain ⟨h1, h2⟩ := hρ
       simp [logCellCoords, neighborLogRadius, isTorusEnd, Prod.norm_def, lt_abs] at hn ⊢
       constructor
       · rintro ((h | h) | (h | h)) <;> linarith
       · intro h
         first | (left; left; linarith) | (left; right; linarith) | (right; left; linarith) | (right; right; linarith))
    | (refine ⟨35, 1, 1, ?_⟩; intro ρ hρ e hn; obtain ⟨h1, h2⟩ := hρ
       simp [logCellCoords, neighborLogRadius, isTorusEnd, Prod.norm_def, lt_abs] at hn ⊢
       constructor
       · rintro ((h | h) | (h | h)) <;> linarith
       · intro h
         first | (left; left; linarith) | (left; right; linarith) | (right; left; linarith) | (right; right; linarith))

theorem exists_linear_cellCondition_iff_of_neg (D : TubeFace) (j : Fin 3) : ∃ c a b : ℝ, ∀ ρ ∈ Ioo (-1 : ℝ) 0, ∀ e, 0 < neighborLogRadius D j ρ e →
    ((isTorusEnd D j = false → 35 < ‖logCellCoords D j ρ e‖) ↔ c < a * ρ + b * e) := by
  cases D <;> fin_cases j
  all_goals first
    | (refine ⟨-1, 0, 0, fun ρ hρ e hn => ?_⟩; simp [logCellCoords, neighborLogRadius, isTorusEnd, Prod.norm_def] at hn ⊢; done)
    | (refine ⟨70, 4, 1, ?_⟩; intro ρ hρ e hn; obtain ⟨h1, h2⟩ := hρ
       simp [logCellCoords, neighborLogRadius, isTorusEnd, Prod.norm_def, lt_abs] at hn ⊢
       constructor
       · rintro ((h | h) | (h | h)) <;> linarith
       · intro h
         first | (left; left; linarith) | (left; right; linarith) | (right; left; linarith) | (right; right; linarith))
    | (refine ⟨35, 0, 1, ?_⟩; intro ρ hρ e hn; obtain ⟨h1, h2⟩ := hρ
       simp [logCellCoords, neighborLogRadius, isTorusEnd, Prod.norm_def, lt_abs] at hn ⊢
       constructor
       · rintro ((h | h) | (h | h)) <;> linarith
       · intro h
         first | (left; left; linarith) | (left; right; linarith) | (right; left; linarith) | (right; right; linarith))
    | (refine ⟨70, -4, 1, ?_⟩; intro ρ hρ e hn; obtain ⟨h1, h2⟩ := hρ
       simp [logCellCoords, neighborLogRadius, isTorusEnd, Prod.norm_def, lt_abs] at hn ⊢
       constructor
       · rintro ((h | h) | (h | h)) <;> linarith
       · intro h
         first | (left; left; linarith) | (left; right; linarith) | (right; left; linarith) | (right; right; linarith))
    | (refine ⟨35, -1, 1, ?_⟩; intro ρ hρ e hn; obtain ⟨h1, h2⟩ := hρ
       simp [logCellCoords, neighborLogRadius, isTorusEnd, Prod.norm_def, lt_abs] at hn ⊢
       constructor
       · rintro ((h | h) | (h | h)) <;> linarith
       · intro h
         first | (left; left; linarith) | (left; right; linarith) | (right; left; linarith) | (right; right; linarith))

end RadialRegionHomology
end MonopoleEquations
