import MonopoleEquations.QuotientGluingModel.ScaledLogNormContinuity
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations.TubeChartOpenDomains

lemma thirty_lt_norm_of_thirty_lt_abs {x y : ℝ} (h : 30 < |x| ∨ 30 < |y|) : 30 < ‖((x, y) : ℝ × ℝ)‖ := by
  rw [Prod.norm_def]
  simp only [Real.norm_eq_abs]
  rcases h with h | h
  · exact lt_of_lt_of_le h (le_max_left _ _)
  · exact lt_of_lt_of_le h (le_max_right _ _)

lemma thirty_lt_norm_logCellCoords (D : TubeFace) (j : Fin 3) {ρ e : ℝ} (h1 : 40 ≤ ρ) (h2 : 40 ≤ neighborLogRadius D j ρ e) :
    30 < ‖logCellCoords D j ρ e‖ := by
  cases D <;> fin_cases j <;> simp only [logCellCoords, neighborLogRadius] at h2 ⊢ <;>
    try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2 ⊢
  all_goals
    (apply thirty_lt_norm_of_thirty_lt_abs; by_contra hc; push Not at hc; obtain ⟨c1, c2⟩ := hc; rw [abs_le] at c1 c2
     first | linarith [c1.1, c1.2, c2.1, c2.2] | norm_num at c1 c2)

end MonopoleEquations.TubeChartOpenDomains
