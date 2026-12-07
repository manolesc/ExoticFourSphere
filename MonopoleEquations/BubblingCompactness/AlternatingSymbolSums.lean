import Mathlib

noncomputable section
namespace MonopoleEquations
namespace TopologicalCurrentDivergence

def alternatingSymbolFour (i j k l : Fin 4) : ℝ :=
  (((j : ℕ) : ℝ) - i) * (((k : ℕ) : ℝ) - i) * (((l : ℕ) : ℝ) - i) * (((k : ℕ) : ℝ) - j) *
    (((l : ℕ) : ℝ) - j) * (((l : ℕ) : ℝ) - k) / 12

def alternatingSymbolThree (m p q : Fin 3) : ℝ := (((p : ℕ) : ℝ) - m) * (((q : ℕ) : ℝ) - m) * (((q : ℕ) : ℝ) - p) / 2

theorem sum_alternatingSymbolThree_mul (T : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ m, ∑ p, ∑ q, alternatingSymbolThree m p q * T m p q =
      T 0 1 2 - T 0 2 1 - T 1 0 2 + T 1 2 0 + T 2 0 1 - T 2 1 0 := by
  simp [Fin.sum_univ_three, alternatingSymbolThree]
  ring

theorem sum_alternatingSymbolFour_mul (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, alternatingSymbolFour i j k l * T i j k l =
      T 0 1 2 3 - T 0 1 3 2 - T 0 2 1 3 + T 0 2 3 1 + T 0 3 1 2 - T 0 3 2 1 - T 1 0 2 3 + T 1 0 3 2 + T 1 2 0 3 - T 1 2 3 0 - T 1 3 0 2 + T 1 3 2 0 + T 2 0 1 3 - T 2 0 3 1 - T 2 1 0 3 + T 2 1 3 0 + T 2 3 0 1 - T 2 3 1 0 - T 3 0 1 2 + T 3 0 2 1 + T 3 1 0 2 - T 3 1 2 0 - T 3 2 0 1 + T 3 2 1 0 := by
  simp [Fin.sum_univ_four, alternatingSymbolFour]
  ring

set_option maxRecDepth 20000 in
theorem sum_alternatingSymbolFour_currentTerms_eq (c : ℝ) (U : Fin 4 → Fin 3 → ℝ) (P : Fin 4 → Fin 4 → Fin 3 → ℝ)
    (H : Fin 4 → Fin 4 → Fin 4 → Fin 3 → ℝ) (hH : ∀ i k l m, H i k l m = H k i l m) :
    ∑ i, ∑ j, ∑ k, ∑ l, alternatingSymbolFour i j k l * (∑ m, (P i j m * P k l m + U j m * H i k l m) +
      c / 3 * ∑ m, ∑ p, ∑ q, alternatingSymbolThree m p q *
        (P i j m * (U k p * U l q) + U j m * (P i k p * U l q + U k p * P i l q))) =
    2 * ∑ m, ((P 0 1 m - P 1 0 m + c * (crossProduct (U 0) (U 1)) m) * (P 2 3 m - P 3 2 m + c * (crossProduct (U 2) (U 3)) m) +
      (P 0 2 m - P 2 0 m + c * (crossProduct (U 0) (U 2)) m) * (P 3 1 m - P 1 3 m + c * (crossProduct (U 3) (U 1)) m) +
      (P 0 3 m - P 3 0 m + c * (crossProduct (U 0) (U 3)) m) * (P 1 2 m - P 2 1 m + c * (crossProduct (U 1) (U 2)) m)) := by
  simp only [sum_alternatingSymbolThree_mul]
  rw [sum_alternatingSymbolFour_mul]
  simp only [Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simp only [hH 1 0, hH 2 0, hH 3 0, hH 2 1, hH 3 1, hH 3 2]
  ring

theorem sum_alternatingSymbolFour_currentTerms_eq_of_summands (c : ℝ) (U : Fin 4 → Fin 3 → ℝ) (P : Fin 4 → Fin 4 → Fin 3 → ℝ)
    (H : Fin 4 → Fin 4 → Fin 4 → Fin 3 → ℝ) (hH : ∀ i k l m, H i k l m = H k i l m)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 3 → ℝ)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hQ : ∀ i j k l m, Q i j k l m = P i j m * P k l m + U j m * H i k l m)
    (hR : ∀ i j k l m p q, R i j k l m p q =
      P i j m * (U k p * U l q) + U j m * (P i k p * U l q + U k p * P i l q)) :
    ∑ i, ∑ j, ∑ k, ∑ l, alternatingSymbolFour i j k l * (∑ m, Q i j k l m +
      c / 3 * ∑ m, ∑ p, ∑ q, alternatingSymbolThree m p q * R i j k l m p q) =
    2 * ∑ m, ((P 0 1 m - P 1 0 m + c * (crossProduct (U 0) (U 1)) m) *
        (P 2 3 m - P 3 2 m + c * (crossProduct (U 2) (U 3)) m) +
      (P 0 2 m - P 2 0 m + c * (crossProduct (U 0) (U 2)) m) *
        (P 3 1 m - P 1 3 m + c * (crossProduct (U 3) (U 1)) m) +
      (P 0 3 m - P 3 0 m + c * (crossProduct (U 0) (U 3)) m) *
        (P 1 2 m - P 2 1 m + c * (crossProduct (U 1) (U 2)) m)) := by
  simp only [hQ, hR]
  exact sum_alternatingSymbolFour_currentTerms_eq c U P H hH

end TopologicalCurrentDivergence
end MonopoleEquations
