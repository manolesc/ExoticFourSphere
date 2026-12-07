import FourManifoldQuotient.CellHolonomy.NamedGeneratorHypotheses
import FourManifoldQuotient.CellHolonomy.WordNormalForm

namespace FourManifoldQuotient
namespace GeneratorRelations

variable {G : Type} [Group G] {k : Fin 12 → Fin 6 → G} {a b x1 x2 x3 : G}

theorem entry_zero_zero_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 0 0 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 0 0) := by
  rw [apply_zero_zero_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_zero_one_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 0 1 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 0 1) := by
  rw [apply_zero_one_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_zero_two_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 0 2 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 0 2) := by
  rw [apply_zero_two_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_zero_three_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 0 3 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 0 3) := by
  rw [apply_zero_three_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_zero_four_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 0 4 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 0 4) := by
  rw [apply_zero_four_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_zero_five_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 0 5 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 0 5) := by
  rw [apply_zero_five_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_one_zero_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 1 0 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 1 0) := by
  rw [entry_one_zero_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_one_one_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 1 1 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 1 1) := by
  rw [apply_one_one_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_one_two_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 1 2 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 1 2) := by
  rw [apply_one_two_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_one_three_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 1 3 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 1 3) := by
  rw [apply_one_three_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_one_four_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 1 4 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 1 4) := by
  rw [entry_one_four_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_one_five_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 1 5 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 1 5) := by
  rw [entry_one_five_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_two_zero_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 2 0 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 2 0) := by
  rw [entry_two_zero_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_two_one_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 2 1 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 2 1) := by
  rw [apply_two_one_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_two_two_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 2 2 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 2 2) := by
  rw [apply_two_two_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_two_three_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 2 3 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 2 3) := by
  rw [entry_two_three_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_two_four_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 2 4 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 2 4) := by
  rw [apply_two_four_eq_a_inv_mul_x2_inv H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_two_five_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 2 5 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 2 5) := by
  rw [apply_two_five_eq_a_inv_mul_x2_inv H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_three_zero_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 3 0 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 3 0) := by
  rw [apply_three_zero_eq_x3_mul_a_inv H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_three_one_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 3 1 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 3 1) := by
  rw [apply_three_one_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_three_two_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 3 2 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 3 2) := by
  rw [apply_three_two_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_three_three_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 3 3 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 3 3) := by
  rw [apply_three_three_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_three_four_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 3 4 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 3 4) := by
  rw [apply_three_four_eq_x3_mul_a_inv H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_three_five_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 3 5 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 3 5) := by
  rw [apply_three_five_eq_x3_mul_a_inv H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_four_zero_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 4 0 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 4 0) := by
  rw [apply_four_zero_eq_x3_mul_a_inv H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_four_one_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 4 1 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 4 1) := by
  rw [apply_four_one_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_four_two_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 4 2 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 4 2) := by
  rw [apply_four_two_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_four_three_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 4 3 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 4 3) := by
  rw [entry_four_three_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_four_four_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 4 4 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 4 4) := by
  rw [entry_four_four_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_four_five_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 4 5 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 4 5) := by
  rw [entry_four_five_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_five_zero_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 5 0 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 5 0) := by
  rw [apply_five_zero_eq_x3_mul_a_inv H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_five_one_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 5 1 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 5 1) := by
  rw [apply_five_one_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_five_two_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 5 2 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 5 2) := by
  rw [apply_five_two_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_five_three_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 5 3 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 5 3) := by
  rw [entry_five_three_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_five_four_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 5 4 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 5 4) := by
  rw [entry_five_four_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_five_five_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 5 5 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 5 5) := by
  rw [entry_five_five_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_six_zero_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 6 0 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 6 0) := by
  rw [apply_six_zero_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_six_one_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 6 1 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 6 1) := by
  rw [apply_six_one_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_six_two_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 6 2 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 6 2) := by
  rw [entry_six_two_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_six_three_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 6 3 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 6 3) := by
  rw [entry_six_three_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_six_four_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 6 4 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 6 4) := by
  rw [entry_six_four_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_six_five_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 6 5 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 6 5) := by
  rw [apply_six_five_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_seven_zero_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 7 0 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 7 0) := by
  rw [apply_seven_zero_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_seven_one_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 7 1 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 7 1) := by
  rw [apply_seven_one_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_seven_two_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 7 2 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 7 2) := by
  rw [entry_seven_two_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_seven_three_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 7 3 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 7 3) := by
  rw [entry_seven_three_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_seven_four_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 7 4 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 7 4) := by
  rw [entry_seven_four_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_seven_five_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 7 5 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 7 5) := by
  rw [apply_seven_five_eq_b H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_eight_zero_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 8 0 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 8 0) := by
  rw [entry_eight_zero_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_eight_one_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 8 1 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 8 1) := by
  rw [apply_eight_one_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_eight_two_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 8 2 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 8 2) := by
  rw [entry_eight_two_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem entry_eight_three_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 8 3 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 8 3) := by
  rw [entry_eight_three_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_eight_four_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 8 4 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 8 4) := by
  rw [apply_eight_four_eq_x1 H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_eight_five_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 8 5 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 8 5) := by
  rw [apply_eight_five_eq_a_inv_mul_x2_inv H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_nine_zero_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 9 0 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 9 0) := by
  rw [apply_nine_zero_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_nine_one_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 9 1 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 9 1) := by
  rw [apply_nine_one_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_nine_two_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 9 2 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 9 2) := by
  rw [entry_nine_two_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_nine_three_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 9 3 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 9 3) := by
  rw [apply_nine_three_eq_x3_inv H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_nine_four_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 9 4 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 9 4) := by
  rw [apply_nine_four_eq_x3_inv H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_nine_five_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 9 5 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 9 5) := by
  rw [entry_nine_five_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_ten_zero_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 10 0 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 10 0) := by
  rw [entry_ten_zero_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_ten_one_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 10 1 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 10 1) := by
  rw [apply_ten_one_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_ten_two_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 10 2 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 10 2) := by
  rw [entry_ten_two_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_ten_three_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 10 3 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 10 3) := by
  rw [apply_ten_three_eq_x3_inv H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_ten_four_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 10 4 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 10 4) := by
  rw [entry_ten_four_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_ten_five_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 10 5 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 10 5) := by
  rw [entry_ten_five_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_eleven_zero_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 11 0 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 11 0) := by
  rw [apply_eleven_zero_eq_x3_mul_a_inv H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_eleven_one_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 11 1 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 11 1) := by
  rw [apply_eleven_one_eq_one H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_eleven_two_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 11 2 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 11 2) := by
  rw [entry_eleven_two_eq H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_eleven_three_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 11 3 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 11 3) := by
  rw [apply_eleven_three_eq_x3_inv H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_eleven_four_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 11 4 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 11 4) := by
  rw [apply_eleven_four_eq_a_inv H]; simp [chamberDirectionWord, mul_assoc]
theorem apply_eleven_five_eq_evalWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 11 5 = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord 11 5) := by
  rw [entry_eleven_five_eq H]; simp [chamberDirectionWord, mul_assoc]

theorem apply_eq_evalWord_chamberDirectionWord (H : NamedGeneratorHypotheses k a b x1 x2 x3) : ∀ C D, k C D = (FiveTuple.mk a b x1 x2 x3).evalWord (chamberDirectionWord C D) := by
  intro C D
  fin_cases C <;> fin_cases D
  exacts [entry_zero_zero_eq_evalWord H, entry_zero_one_eq_evalWord H, entry_zero_two_eq_evalWord H, entry_zero_three_eq_evalWord H, entry_zero_four_eq_evalWord H, entry_zero_five_eq_evalWord H, entry_one_zero_eq_evalWord H, entry_one_one_eq_evalWord H, entry_one_two_eq_evalWord H, entry_one_three_eq_evalWord H, entry_one_four_eq_evalWord H, entry_one_five_eq_evalWord H, entry_two_zero_eq_evalWord H, entry_two_one_eq_evalWord H, entry_two_two_eq_evalWord H, entry_two_three_eq_evalWord H, entry_two_four_eq_evalWord H, entry_two_five_eq_evalWord H, entry_three_zero_eq_evalWord H, entry_three_one_eq_evalWord H, entry_three_two_eq_evalWord H, entry_three_three_eq_evalWord H, entry_three_four_eq_evalWord H, entry_three_five_eq_evalWord H, entry_four_zero_eq_evalWord H, entry_four_one_eq_evalWord H, entry_four_two_eq_evalWord H, entry_four_three_eq_evalWord H, entry_four_four_eq_evalWord H, entry_four_five_eq_evalWord H, entry_five_zero_eq_evalWord H, entry_five_one_eq_evalWord H, entry_five_two_eq_evalWord H, entry_five_three_eq_evalWord H, entry_five_four_eq_evalWord H, entry_five_five_eq_evalWord H, entry_six_zero_eq_evalWord H, entry_six_one_eq_evalWord H, entry_six_two_eq_evalWord H, entry_six_three_eq_evalWord H, entry_six_four_eq_evalWord H, entry_six_five_eq_evalWord H, entry_seven_zero_eq_evalWord H, entry_seven_one_eq_evalWord H, entry_seven_two_eq_evalWord H, entry_seven_three_eq_evalWord H, entry_seven_four_eq_evalWord H, entry_seven_five_eq_evalWord H, entry_eight_zero_eq_evalWord H, entry_eight_one_eq_evalWord H, entry_eight_two_eq_evalWord H, entry_eight_three_eq_evalWord H, apply_eight_four_eq_evalWord H, apply_eight_five_eq_evalWord H, apply_nine_zero_eq_evalWord H, apply_nine_one_eq_evalWord H, apply_nine_two_eq_evalWord H, apply_nine_three_eq_evalWord H, apply_nine_four_eq_evalWord H, apply_nine_five_eq_evalWord H, apply_ten_zero_eq_evalWord H, apply_ten_one_eq_evalWord H, apply_ten_two_eq_evalWord H, apply_ten_three_eq_evalWord H, apply_ten_four_eq_evalWord H, apply_ten_five_eq_evalWord H, apply_eleven_zero_eq_evalWord H, apply_eleven_one_eq_evalWord H, apply_eleven_two_eq_evalWord H, apply_eleven_three_eq_evalWord H, apply_eleven_four_eq_evalWord H, apply_eleven_five_eq_evalWord H]

end GeneratorRelations
end FourManifoldQuotient
