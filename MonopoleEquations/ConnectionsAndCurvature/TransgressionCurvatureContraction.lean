import MonopoleEquations.ConnectionsAndCurvature.AlternatingFourIndexContraction
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TransgressionLocalFormula
open InfinitesimalGaugeAlgebra

variable {r s : ℕ} (f : GaugeFactor r s)

theorem bracket_bracket_add_cyclic_eq_zero (a b c : InfinitesimalGaugeAlgebra r s) : bracket (bracket a b) c + bracket (bracket b c) a + bracket (bracket c a) b = 0 := by
  rw [bracket_anticomm (bracket a b) c, bracket_anticomm (bracket b c) a, bracket_anticomm (bracket c a) b]
  calc -bracket c (bracket a b) + -bracket a (bracket b c) + -bracket b (bracket c a)
      = -(bracket a (bracket b c) + bracket b (bracket c a) + bracket c (bracket a b)) := by abel
    _ = 0 := by rw [bracket_bracket_cyclic_sum_eq_zero, neg_zero]

theorem half_sub_alternatingContraction_curvature_eq (α : Fin 4 → InfinitesimalGaugeAlgebra r s) (D F : Fin 4 → Fin 4 → InfinitesimalGaugeAlgebra r s)
    (DF DDa : Fin 4 → Fin 4 → Fin 4 → InfinitesimalGaugeAlgebra r s) (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hDF : ∀ i j k, DF i j k + DF j k i + DF k i j = 0)
    (hDD : ∀ i j l, DDa i j l - DDa j i l = bracket (F i j) (α l) - ∑ m, R i j l m • α m)
    (hR : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) :
    (alternatingContraction (fun i j k l => factorInner f (F i j + (D i j - D j i) + bracket (α i) (α j))
        (F k l + (D k l - D l k) + bracket (α k) (α l))) -
      alternatingContraction (fun i j k l => factorInner f (F i j) (F k l))) / 2 =
    alternatingContraction (fun i j k l => factorInner f (D i j) ((2:ℝ) • F k l + (D k l - D l k) + (2/3:ℝ) • bracket (α k) (α l)) +
      factorInner f (α j) ((2:ℝ) • DF i k l + (DDa i k l - DDa i l k) +
        (2/3:ℝ) • (bracket (D i k) (α l) + bracket (α k) (D i l)))) := by
  have eL : ∀ i j k l, factorInner f (F i j + (D i j - D j i) + bracket (α i) (α j))
      (F k l + (D k l - D l k) + bracket (α k) (α l)) =
      factorInner f (F i j) (F k l) + factorInner f (F i j) (D k l) - factorInner f (F i j) (D l k) +
        factorInner f (F i j) (bracket (α k) (α l)) +
      factorInner f (D i j) (F k l) + factorInner f (D i j) (D k l) - factorInner f (D i j) (D l k) +
        factorInner f (D i j) (bracket (α k) (α l)) -
      factorInner f (D j i) (F k l) - factorInner f (D j i) (D k l) + factorInner f (D j i) (D l k) -
        factorInner f (D j i) (bracket (α k) (α l)) +
      factorInner f (bracket (α i) (α j)) (F k l) + factorInner f (bracket (α i) (α j)) (D k l) -
        factorInner f (bracket (α i) (α j)) (D l k) + factorInner f (bracket (α i) (α j)) (bracket (α k) (α l)) := by
    intro i j k l
    simp only [factorInner_add_left, factorInner_add_right, factorInner_sub_left, factorInner_sub_right]; ring
  have eR : ∀ i j k l, factorInner f (D i j) ((2:ℝ) • F k l + (D k l - D l k) + (2/3:ℝ) • bracket (α k) (α l)) +
      factorInner f (α j) ((2:ℝ) • DF i k l + (DDa i k l - DDa i l k) +
        (2/3:ℝ) • (bracket (D i k) (α l) + bracket (α k) (D i l))) =
      2 * factorInner f (D i j) (F k l) + factorInner f (D i j) (D k l) - factorInner f (D i j) (D l k) +
        2/3 * factorInner f (D i j) (bracket (α k) (α l)) + 2 * factorInner f (α j) (DF i k l) +
        factorInner f (α j) (DDa i k l) - factorInner f (α j) (DDa i l k) +
        2/3 * factorInner f (α j) (bracket (D i k) (α l)) + 2/3 * factorInner f (α j) (bracket (α k) (D i l)) := by
    intro i j k l
    simp only [factorInner_add_right, factorInner_sub_right, factorInner_smul_right]; ring
  rw [alternatingContraction_congr eL, alternatingContraction_congr eR]
  simp only [alternatingContraction_add, alternatingContraction_sub, alternatingContraction_const_mul]
  have L1 : alternatingContraction (fun i j k l => factorInner f (F i j) (D k l)) = alternatingContraction (fun i j k l => factorInner f (D i j) (F k l)) := by
    rw [← alternatingContraction_swap_pairs (fun i j k l => factorInner f (D i j) (F k l))]; exact alternatingContraction_congr fun i j k l => factorInner_comm _ _
  have L2 := alternatingContraction_swap_third_fourth (fun i j k l => factorInner f (F i j) (D k l))
  have L3 := alternatingContraction_swap_third_fourth (fun i j k l => factorInner f (D i j) (D k l))
  have L4 := alternatingContraction_swap_first_second (fun i j k l => factorInner f (D i j) (F k l))
  have L5 := alternatingContraction_swap_first_second (fun i j k l => factorInner f (D i j) (D k l))
  have L6 := alternatingContraction_swap_first_second (fun i j k l => factorInner f (D i j) (D l k))
  have L7 := alternatingContraction_swap_first_second (fun i j k l => factorInner f (D i j) (bracket (α k) (α l)))
  have L8 : alternatingContraction (fun i j k l => factorInner f (bracket (α i) (α j)) (F k l)) =
      alternatingContraction (fun i j k l => factorInner f (F i j) (bracket (α k) (α l))) := by
    rw [← alternatingContraction_swap_pairs (fun i j k l => factorInner f (F i j) (bracket (α k) (α l)))]
    exact alternatingContraction_congr fun i j k l => factorInner_comm _ _
  have L9 : alternatingContraction (fun i j k l => factorInner f (bracket (α i) (α j)) (D k l)) =
      alternatingContraction (fun i j k l => factorInner f (D i j) (bracket (α k) (α l))) := by
    rw [← alternatingContraction_swap_pairs (fun i j k l => factorInner f (D i j) (bracket (α k) (α l)))]
    exact alternatingContraction_congr fun i j k l => factorInner_comm _ _
  have L10 := alternatingContraction_swap_third_fourth (fun i j k l => factorInner f (bracket (α i) (α j)) (D k l))
  have L11 : alternatingContraction (fun i j k l => factorInner f (bracket (α i) (α j)) (bracket (α k) (α l))) = 0 := by
    rw [alternatingContraction_congr (T := fun i j k l => factorInner f (bracket (bracket (α i) (α j)) (α k)) (α l))
      fun i j k l => (factorInner_bracket_left _ _ _).symm]
    refine alternatingContraction_eq_zero_of_cyclic_first_second_third _ fun i j k l => ?_
    rw [← factorInner_add_left, ← factorInner_add_left, bracket_bracket_add_cyclic_eq_zero, ← factorInnerCLM_apply, map_zero]; rfl
  have R1 : alternatingContraction (fun i j k l => factorInner f (α j) (DF i k l)) = 0 := by
    refine alternatingContraction_eq_zero_of_cyclic_first_third_fourth _ fun i j k l => ?_
    rw [← factorInner_add_right, ← factorInner_add_right, hDF, factorInner_zero_right]
  have R2 := alternatingContraction_swap_third_fourth (fun i j k l => factorInner f (α j) (DDa i k l))
  have R3 := alternatingContraction_swap_first_third (fun i j k l => factorInner f (α j) (DDa i k l))
  have R4 : alternatingContraction (fun i j k l => factorInner f (α j) (DDa i k l) - factorInner f (α j) (DDa k i l)) =
      alternatingContraction (fun i j k l => factorInner f (α j) (bracket (F i k) (α l))) -
        alternatingContraction (fun i j k l => ∑ m, R i k l m * factorInner f (α j) (α m)) := by
    rw [← alternatingContraction_sub]
    exact alternatingContraction_congr fun i j k l => by rw [← factorInner_sub_right, hDD, factorInner_sub_right, factorInner_sum_smul_right]
  have R5 : alternatingContraction (fun i j k l => ∑ m, R i k l m * factorInner f (α j) (α m)) = 0 := by
    refine alternatingContraction_eq_zero_of_cyclic_first_third_fourth _ fun i j k l => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun m _ => by rw [← add_mul, ← add_mul, hR, zero_mul]
  have R6 : alternatingContraction (fun i j k l => factorInner f (α j) (bracket (F i k) (α l))) =
      alternatingContraction (fun i j k l => factorInner f (F i j) (bracket (α k) (α l))) := by
    rw [alternatingContraction_congr (T := fun i j k l => -factorInner f (F i k) (bracket (α j) (α l))) fun i j k l => factorInner_bracket_right_swap _ _ _,
      alternatingContraction_neg, alternatingContraction_swap_second_third (fun i j k l => factorInner f (F i j) (bracket (α k) (α l))), neg_neg]
  have R7 : alternatingContraction (fun i j k l => factorInner f (α j) (bracket (D i k) (α l))) =
      alternatingContraction (fun i j k l => factorInner f (D i j) (bracket (α k) (α l))) := by
    rw [alternatingContraction_congr (T := fun i j k l => -factorInner f (D i k) (bracket (α j) (α l))) fun i j k l => factorInner_bracket_right_swap _ _ _,
      alternatingContraction_neg, alternatingContraction_swap_second_third (fun i j k l => factorInner f (D i j) (bracket (α k) (α l))), neg_neg]
  have R8 : alternatingContraction (fun i j k l => factorInner f (α j) (bracket (α k) (D i l))) =
      alternatingContraction (fun i j k l => factorInner f (D i j) (bracket (α k) (α l))) := by
    rw [alternatingContraction_congr (T := fun i j k l => factorInner f (D i l) (bracket (α j) (α k)))
      fun i j k l => by rw [← factorInner_bracket_left, factorInner_comm], alternatingContraction_cycle_second_third_fourth (fun i j k l => factorInner f (D i j) (bracket (α k) (α l)))]
  rw [alternatingContraction_sub] at R4
  beta_reduce at L2 L3 L4 L5 L6 L7 L10 R2 R3
  linarith

end TransgressionLocalFormula
end MonopoleEquations
