import MonopoleEquations.QuotientGluingModel.TruncatedHeightHypothesis
open Set FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FibrePushMonotone
open MonopoleEquations.BubbleGluing

theorem neighbor_injective (D : TubeFace) (i i' : Fin 3) (h : neighbor D i = neighbor D i') : i = i' := by
  cases D <;> fin_cases i <;> fin_cases i' <;> simp_all [neighbor]

theorem neighbor_ne_self (D : TubeFace) (i : Fin 3) : neighbor D i ≠ D := by
  cases D <;> fin_cases i <;> simp [neighbor]

theorem endSlope_nonneg (D : TubeFace) (j : Fin 3) : 0 ≤ endSlope D j := by
  cases D <;> fin_cases j <;> norm_num [endSlope]

theorem neighborLogRadius_add_endSlope_le_of_le (D : TubeFace) (j i : Fin 3) (hi : neighbor (neighbor D j) i = D) (ρ1 ρ2 e e1 e2 : ℝ) (hρ : ρ1 ≤ ρ2)
    (h1 : ρ1 = neighborLogRadius (neighbor D j) i (neighborLogRadius D j ρ1 e) e1) (h2 : ρ2 = neighborLogRadius (neighbor D j) i (neighborLogRadius D j ρ2 e) e2) :
    neighborLogRadius D j ρ1 e + endSlope (neighbor D j) i * max 0 (-500 - e1) -
      (if D = .horizontalNegDeck ∧ neighbor D j = .horizontalNeg then ρ2 - ρ1 else 0) ≤
      neighborLogRadius D j ρ2 e + endSlope (neighbor D j) i * max 0 (-500 - e2) := by
  cases D <;> fin_cases j <;> fin_cases i <;> simp [neighbor, neighborLogRadius, endSlope] at hi h1 h2 ⊢ <;>
    ((try simp only [max_def]) <;> (try split_ifs) <;> linarith)

theorem neighborLogRadius_add_endSlope_lt_neg_hundred (D : TubeFace) (j i : Fin 3) (hi : neighbor (neighbor D j) i = D) (ρ e e' : ℝ) (hsl : 0 < endSlope D j)
    (he : e < -500) (hρ : ρ ≤ 1) (h : ρ = neighborLogRadius (neighbor D j) i (neighborLogRadius D j ρ e) e') :
    neighborLogRadius D j ρ e + endSlope (neighbor D j) i * max 0 (-500 - e') < -100 := by
  cases D <;> fin_cases j <;> fin_cases i <;> simp [neighbor, neighborLogRadius, endSlope] at hi h hsl ⊢ <;>
    ((try simp only [max_def]) <;> (try split_ifs) <;> linarith)

theorem scaledLogNorm_mul_exp (g : GluingData) (hL : 0 < g.depth) (z : ℂ) (hz : z ≠ 0) (y : ℝ) :
    g.scaledLogNorm (z * ((Real.exp (g.heightUnit * y) : ℝ) : ℂ)) = g.scaledLogNorm z + y := by
  have hr : g.heightUnit ≠ 0 := by unfold GluingData.heightUnit; positivity
  unfold GluingData.scaledLogNorm logNorm
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (norm_ne_zero_iff.mpr hz) (Real.exp_pos _).ne', Real.log_exp, add_div,
    mul_div_cancel_left₀ _ hr]

end MonopoleEquations.FibrePushMonotone
