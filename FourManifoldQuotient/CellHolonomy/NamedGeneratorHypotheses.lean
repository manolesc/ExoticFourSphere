import FourManifoldQuotient.CellHolonomy.FiveTupleWords

namespace FourManifoldQuotient
namespace GeneratorRelations

variable {G : Type} [Group G]

structure NamedGeneratorHypotheses (k : Fin 12 → Fin 6 → G) (a b x1 x2 x3 : G) : Prop where
  satisfiesChamberDirectionRelations : SatisfiesChamberDirectionRelations k
  zero_chamber_eq_one : ∀ D, k 0 D = 1
  generator_direction_one : ∀ C, k C 1 = 1
  generator_eleven_four : k 11 4 = a⁻¹
  generator_seven_five : k 7 5 = b
  generator_eight_four : k 8 4 = x1
  generator_nine_three : k 9 3 = x3⁻¹
  generator_two_four : k 2 4 = a⁻¹ * x2⁻¹

variable {k : Fin 12 → Fin 6 → G} {a b x1 x2 x3 : G}

theorem apply_zero_zero_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 0 0 = 1 := H.zero_chamber_eq_one 0
theorem apply_zero_one_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 0 1 = 1 := H.zero_chamber_eq_one 1
theorem apply_zero_two_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 0 2 = 1 := H.zero_chamber_eq_one 2
theorem apply_zero_three_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 0 3 = 1 := H.zero_chamber_eq_one 3
theorem apply_zero_four_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 0 4 = 1 := H.zero_chamber_eq_one 4
theorem apply_zero_five_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 0 5 = 1 := H.zero_chamber_eq_one 5
theorem apply_one_one_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 1 1 = 1 := H.generator_direction_one 1
theorem apply_two_one_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 2 1 = 1 := H.generator_direction_one 2
theorem apply_three_one_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 3 1 = 1 := H.generator_direction_one 3
theorem apply_four_one_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 4 1 = 1 := H.generator_direction_one 4
theorem apply_five_one_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 5 1 = 1 := H.generator_direction_one 5
theorem apply_six_one_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 6 1 = 1 := H.generator_direction_one 6
theorem apply_seven_one_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 7 1 = 1 := H.generator_direction_one 7
theorem apply_eight_one_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 8 1 = 1 := H.generator_direction_one 8
theorem apply_nine_one_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 9 1 = 1 := H.generator_direction_one 9
theorem apply_ten_one_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 10 1 = 1 := H.generator_direction_one 10
theorem apply_eleven_one_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 11 1 = 1 := H.generator_direction_one 11
theorem apply_eleven_four_eq_a_inv (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 11 4 = (a⁻¹) := H.generator_eleven_four
theorem apply_seven_five_eq_b (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 7 5 = (b) := H.generator_seven_five
theorem apply_eight_four_eq_x1 (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 8 4 = (x1) := H.generator_eight_four
theorem apply_nine_three_eq_x3_inv (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 9 3 = (x3⁻¹) := H.generator_nine_three
theorem apply_two_four_eq_a_inv_mul_x2_inv (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 2 4 = (a⁻¹ * x2⁻¹) := H.generator_two_four

theorem apply_one_two_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 1 2 = 1 := by
  have h := H.satisfiesChamberDirectionRelations 1 0 1 2 (by decide)
  rw [apply_one_one_eq_one H, apply_zero_one_eq_one H, apply_zero_two_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_one_three_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 1 3 = 1 := by
  have h := H.satisfiesChamberDirectionRelations 1 0 1 3 (by decide)
  rw [apply_one_one_eq_one H, apply_zero_one_eq_one H, apply_zero_three_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_two_two_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 2 2 = 1 := by
  have h := H.satisfiesChamberDirectionRelations 2 0 1 2 (by decide)
  rw [apply_two_one_eq_one H, apply_zero_one_eq_one H, apply_zero_two_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_three_two_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 3 2 = 1 := by
  have h := H.satisfiesChamberDirectionRelations 3 0 1 2 (by decide)
  rw [apply_three_one_eq_one H, apply_zero_one_eq_one H, apply_zero_two_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_three_three_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 3 3 = 1 := by
  have h := H.satisfiesChamberDirectionRelations 3 0 1 3 (by decide)
  rw [apply_three_one_eq_one H, apply_zero_one_eq_one H, apply_zero_three_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_four_two_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 4 2 = 1 := by
  have h := H.satisfiesChamberDirectionRelations 4 0 1 2 (by decide)
  rw [apply_four_one_eq_one H, apply_zero_one_eq_one H, apply_zero_two_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_five_two_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 5 2 = 1 := by
  have h := H.satisfiesChamberDirectionRelations 5 0 1 2 (by decide)
  rw [apply_five_one_eq_one H, apply_zero_one_eq_one H, apply_zero_two_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_six_zero_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 6 0 = 1 := by
  have h := H.satisfiesChamberDirectionRelations 6 0 1 0 (by decide)
  rw [apply_six_one_eq_one H, apply_zero_one_eq_one H, apply_zero_zero_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_six_five_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 6 5 = 1 := by
  have h := H.satisfiesChamberDirectionRelations 6 0 0 5 (by decide)
  rw [apply_six_zero_eq_one H, apply_zero_zero_eq_one H, apply_zero_five_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_seven_zero_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 7 0 = 1 := by
  have h := H.satisfiesChamberDirectionRelations 7 0 1 0 (by decide)
  rw [apply_seven_one_eq_one H, apply_zero_one_eq_one H, apply_zero_zero_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_nine_zero_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 9 0 = 1 := by
  have h := H.satisfiesChamberDirectionRelations 9 0 1 0 (by decide)
  rw [apply_nine_one_eq_one H, apply_zero_one_eq_one H, apply_zero_zero_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_nine_four_eq_x3_inv (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 9 4 = (x3⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 9 0 3 4 (by decide)
  rw [apply_nine_three_eq_x3_inv H, apply_zero_three_eq_one H, apply_zero_four_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_ten_three_eq_x3_inv (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 10 3 = (x3⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 10 9 1 3 (by decide)
  rw [apply_ten_one_eq_one H, apply_nine_one_eq_one H, apply_nine_three_eq_x3_inv H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_eleven_three_eq_x3_inv (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 11 3 = (x3⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 11 9 1 3 (by decide)
  rw [apply_eleven_one_eq_one H, apply_nine_one_eq_one H, apply_nine_three_eq_x3_inv H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_two_five_eq_a_inv_mul_x2_inv (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 2 5 = (a⁻¹ * x2⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 2 0 4 5 (by decide)
  rw [apply_two_four_eq_a_inv_mul_x2_inv H, apply_zero_four_eq_one H, apply_zero_five_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_three_four_eq_x3_mul_a_inv (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 3 4 = (x3 * a⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 3 11 3 4 (by decide)
  rw [apply_three_three_eq_one H, apply_eleven_three_eq_x3_inv H, apply_eleven_four_eq_a_inv H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_three_zero_eq_x3_mul_a_inv (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 3 0 = (x3 * a⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 3 0 4 0 (by decide)
  rw [apply_three_four_eq_x3_mul_a_inv H, apply_zero_four_eq_one H, apply_zero_zero_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_three_five_eq_x3_mul_a_inv (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 3 5 = (x3 * a⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 3 0 0 5 (by decide)
  rw [apply_three_zero_eq_x3_mul_a_inv H, apply_zero_zero_eq_one H, apply_zero_five_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_four_zero_eq_x3_mul_a_inv (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 4 0 = (x3 * a⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 4 3 1 0 (by decide)
  rw [apply_four_one_eq_one H, apply_three_one_eq_one H, apply_three_zero_eq_x3_mul_a_inv H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_five_zero_eq_x3_mul_a_inv (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 5 0 = (x3 * a⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 5 3 1 0 (by decide)
  rw [apply_five_one_eq_one H, apply_three_one_eq_one H, apply_three_zero_eq_x3_mul_a_inv H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_eight_five_eq_a_inv_mul_x2_inv (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 8 5 = (a⁻¹ * x2⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 8 2 1 5 (by decide)
  rw [apply_eight_one_eq_one H, apply_two_one_eq_one H, apply_two_five_eq_a_inv_mul_x2_inv H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem apply_eleven_zero_eq_x3_mul_a_inv (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 11 0 = (x3 * a⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 11 3 1 0 (by decide)
  rw [apply_eleven_one_eq_one H, apply_three_one_eq_one H, apply_three_zero_eq_x3_mul_a_inv H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_two_zero_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 2 0 = (a⁻¹ * x2⁻¹ * b⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 2 7 5 0 (by decide)
  rw [apply_two_five_eq_a_inv_mul_x2_inv H, apply_seven_five_eq_b H, apply_seven_zero_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_one_zero_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 1 0 = (a⁻¹ * x2⁻¹ * b⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 1 2 1 0 (by decide)
  rw [apply_one_one_eq_one H, apply_two_one_eq_one H, entry_two_zero_eq H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_one_four_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 1 4 = (a⁻¹ * x2⁻¹ * b⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 1 0 0 4 (by decide)
  rw [entry_one_zero_eq H, apply_zero_zero_eq_one H, apply_zero_four_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_one_five_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 1 5 = (a⁻¹ * x2⁻¹ * b⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 1 0 0 5 (by decide)
  rw [entry_one_zero_eq H, apply_zero_zero_eq_one H, apply_zero_five_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_four_four_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 4 4 = (x3 * a⁻¹ * b) := by
  have h := H.satisfiesChamberDirectionRelations 4 2 0 4 (by decide)
  rw [apply_four_zero_eq_x3_mul_a_inv H, entry_two_zero_eq H, apply_two_four_eq_a_inv_mul_x2_inv H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_four_five_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 4 5 = (x3 * a⁻¹ * b) := by
  have h := H.satisfiesChamberDirectionRelations 4 0 4 5 (by decide)
  rw [entry_four_four_eq H, apply_zero_four_eq_one H, apply_zero_five_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_six_four_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 6 4 = (x2 * a * x1) := by
  have h := H.satisfiesChamberDirectionRelations 6 8 5 4 (by decide)
  rw [apply_six_five_eq_one H, apply_eight_five_eq_a_inv_mul_x2_inv H, apply_eight_four_eq_x1 H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_six_two_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 6 2 = (x2 * a * x1) := by
  have h := H.satisfiesChamberDirectionRelations 6 0 4 2 (by decide)
  rw [entry_six_four_eq H, apply_zero_four_eq_one H, apply_zero_two_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_six_three_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 6 3 = (x2 * a * x1) := by
  have h := H.satisfiesChamberDirectionRelations 6 0 2 3 (by decide)
  rw [entry_six_two_eq H, apply_zero_two_eq_one H, apply_zero_three_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_seven_two_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 7 2 = (x2 * a * x1) := by
  have h := H.satisfiesChamberDirectionRelations 7 6 0 2 (by decide)
  rw [apply_seven_zero_eq_one H, apply_six_zero_eq_one H, entry_six_two_eq H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_eight_zero_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 8 0 = (a⁻¹ * x2⁻¹ * b⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 8 1 1 0 (by decide)
  rw [apply_eight_one_eq_one H, apply_one_one_eq_one H, entry_one_zero_eq H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_eight_two_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 8 2 = (x1 * x2 * a) := by
  have h := H.satisfiesChamberDirectionRelations 8 2 4 2 (by decide)
  rw [apply_eight_four_eq_x1 H, apply_two_four_eq_a_inv_mul_x2_inv H, apply_two_two_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_nine_two_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 9 2 = (x2 * a * x1) := by
  have h := H.satisfiesChamberDirectionRelations 9 6 0 2 (by decide)
  rw [apply_nine_zero_eq_one H, apply_six_zero_eq_one H, entry_six_two_eq H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_ten_zero_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 10 0 = (a⁻¹ * x2⁻¹ * b⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 10 1 1 0 (by decide)
  rw [apply_ten_one_eq_one H, apply_one_one_eq_one H, entry_one_zero_eq H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_ten_two_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 10 2 = (x2 * a * x1) := by
  have h := H.satisfiesChamberDirectionRelations 10 6 1 2 (by decide)
  rw [apply_ten_one_eq_one H, apply_six_one_eq_one H, entry_six_two_eq H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_eleven_two_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 11 2 = (x2 * a * x1) := by
  have h := H.satisfiesChamberDirectionRelations 11 6 1 2 (by decide)
  rw [apply_eleven_one_eq_one H, apply_six_one_eq_one H, entry_six_two_eq H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_five_three_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 5 3 = (x1⁻¹ * a⁻¹ * x2⁻¹ * x3⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 5 9 2 3 (by decide)
  rw [apply_five_two_eq_one H, entry_nine_two_eq H, apply_nine_three_eq_x3_inv H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_five_four_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 5 4 = (x1⁻¹ * a⁻¹ * x2⁻¹ * a⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 5 3 3 4 (by decide)
  rw [entry_five_three_eq H, apply_three_three_eq_one H, apply_three_four_eq_x3_mul_a_inv H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_five_five_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 5 5 = (x1⁻¹ * a⁻¹ * x2⁻¹ * a⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 5 0 4 5 (by decide)
  rw [entry_five_four_eq H, apply_zero_four_eq_one H, apply_zero_five_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_seven_three_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 7 3 = (b * x2 * a * x1) := by
  have h := H.satisfiesChamberDirectionRelations 7 6 5 3 (by decide)
  rw [apply_seven_five_eq_b H, apply_six_five_eq_one H, entry_six_three_eq H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_seven_four_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 7 4 = (b * x2 * a * x1) := by
  have h := H.satisfiesChamberDirectionRelations 7 0 3 4 (by decide)
  rw [entry_seven_three_eq H, apply_zero_three_eq_one H, apply_zero_four_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_eight_three_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 8 3 = (x1 * b * x2 * a) := by
  have h := H.satisfiesChamberDirectionRelations 8 1 4 3 (by decide)
  rw [apply_eight_four_eq_x1 H, entry_one_four_eq H, apply_one_three_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_nine_five_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 9 5 = (x3⁻¹ * x1⁻¹ * a⁻¹ * x2⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 9 6 3 5 (by decide)
  rw [apply_nine_three_eq_x3_inv H, entry_six_three_eq H, apply_six_five_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_ten_four_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 10 4 = (x3⁻¹ * a⁻¹ * x2⁻¹ * b⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 10 1 3 4 (by decide)
  rw [apply_ten_three_eq_x3_inv H, apply_one_three_eq_one H, entry_one_four_eq H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_eleven_five_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 11 5 = (x1⁻¹ * a⁻¹ * x2⁻¹ * a⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 11 5 0 5 (by decide)
  rw [apply_eleven_zero_eq_x3_mul_a_inv H, apply_five_zero_eq_x3_mul_a_inv H, entry_five_five_eq H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_two_three_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 2 3 = (a⁻¹ * x2⁻¹ * b * x2 * a) := by
  have h := H.satisfiesChamberDirectionRelations 2 1 4 3 (by decide)
  rw [apply_two_four_eq_a_inv_mul_x2_inv H, entry_one_four_eq H, apply_one_three_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_four_three_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 4 3 = (a⁻¹ * x2⁻¹ * b * x2 * a) := by
  have h := H.satisfiesChamberDirectionRelations 4 2 1 3 (by decide)
  rw [apply_four_one_eq_one H, apply_two_one_eq_one H, entry_two_three_eq H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

theorem entry_ten_five_eq (H : NamedGeneratorHypotheses k a b x1 x2 x3) : k 10 5 = (x3⁻¹ * a⁻¹ * x2⁻¹ * b⁻¹ * x1⁻¹ * a⁻¹ * x2⁻¹) := by
  have h := H.satisfiesChamberDirectionRelations 10 6 4 5 (by decide)
  rw [entry_ten_four_eq H, entry_six_four_eq H, apply_six_five_eq_one H, inv_mul_eq_iff_eq_mul] at h
  rw [h]; group

end GeneratorRelations
end FourManifoldQuotient
