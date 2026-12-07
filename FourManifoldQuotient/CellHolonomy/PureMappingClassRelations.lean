import FourManifoldQuotient.CellHolonomy.ChamberEntryWords

namespace FourManifoldQuotient
namespace GeneratorRelations

variable {G : Type} [Group G] {k : Fin 12 → Fin 6 → G} {a b x1 x2 x3 : G}

theorem x3_a_b_x2_relator_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : (x3 * a⁻¹ * b⁻¹ * a * x3⁻¹ * a⁻¹ * x2⁻¹ * b * x2 * a) = 1 := by
  have h := H.satisfiesChamberDirectionRelations 3 4 3 4 (by decide)
  rw [apply_three_three_eq_one H, apply_three_four_eq_x3_mul_a_inv H, entry_four_three_eq H, entry_four_four_eq H] at h
  have h2 := mul_inv_eq_one.mpr h
  rw [← h2]; group

theorem x2_a_x1_relator_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : (x2 * a * x1 * a⁻¹ * x2⁻¹ * x1⁻¹) = 1 := by
  have h := H.satisfiesChamberDirectionRelations 6 8 1 2 (by decide)
  rw [apply_six_one_eq_one H, entry_six_two_eq H, apply_eight_one_eq_one H, entry_eight_two_eq H] at h
  have h2 := mul_inv_eq_one.mpr h
  rw [← h2]; group

theorem x1_a_x2_relator_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : (x1⁻¹ * a⁻¹ * x2⁻¹ * a * x2 * a * x1 * a⁻¹) = 1 := by
  have h := H.satisfiesChamberDirectionRelations 6 11 4 5 (by decide)
  rw [entry_six_four_eq H, apply_six_five_eq_one H, apply_eleven_four_eq_a_inv H, entry_eleven_five_eq H] at h
  have h2 := mul_inv_eq_one.mpr h
  rw [← h2]; group

theorem b_x2_a_x1_relator_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : (b * x2 * a * x1 * a⁻¹ * x2⁻¹ * b⁻¹ * x1⁻¹) = 1 := by
  have h := H.satisfiesChamberDirectionRelations 7 8 1 3 (by decide)
  rw [apply_seven_one_eq_one H, entry_seven_three_eq H, apply_eight_one_eq_one H, entry_eight_three_eq H] at h
  have h2 := mul_inv_eq_one.mpr h
  rw [← h2]; group

theorem x3_b_x2_a_relator_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : (x3⁻¹ * b * x2 * a * x3 * a⁻¹ * x2⁻¹ * b⁻¹) = 1 := by
  have h := H.satisfiesChamberDirectionRelations 9 10 0 4 (by decide)
  rw [apply_nine_zero_eq_one H, apply_nine_four_eq_x3_inv H, entry_ten_zero_eq H, entry_ten_four_eq H] at h
  have h2 := mul_inv_eq_one.mpr h
  rw [← h2]; group

theorem x3_a_commutator_eq_one (H : NamedGeneratorHypotheses k a b x1 x2 x3) : (x3⁻¹ * a * x3 * a⁻¹) = 1 := by
  have h := H.satisfiesChamberDirectionRelations 9 11 0 4 (by decide)
  rw [apply_nine_zero_eq_one H, apply_nine_four_eq_x3_inv H, apply_eleven_zero_eq_x3_mul_a_inv H, apply_eleven_four_eq_a_inv H] at h
  have h2 := mul_inv_eq_one.mpr h
  rw [← h2]; group

theorem satisfiesPureMappingClassRelations (H : NamedGeneratorHypotheses k a b x1 x2 x3) : (FiveTuple.mk a b x1 x2 x3).SatisfiesPureMappingClassRelations where
  conj_a_x1 := by
    show (a * x1 * a⁻¹) = (x2⁻¹ * x1 * x2)
    rw [← mul_inv_eq_one]
    calc (a * x1 * a⁻¹) * (x2⁻¹ * x1 * x2)⁻¹ = ((a * x1 * a⁻¹ * x2⁻¹ * x1⁻¹) * (x2 * a * x1 * a⁻¹ * x2⁻¹ * x1⁻¹) * (a * x1 * a⁻¹ * x2⁻¹ * x1⁻¹)⁻¹) := by group
      _ = 1 := by rw [x2_a_x1_relator_eq_one H]; group
  conj_a_x2 := by
    show (a * x2 * a⁻¹) = (x2⁻¹ * x1⁻¹ * x2 * x1 * x2)
    rw [← mul_inv_eq_one]
    calc (a * x2 * a⁻¹) * (x2⁻¹ * x1⁻¹ * x2 * x1 * x2)⁻¹ = ((a * x2 * a⁻¹ * x2⁻¹ * x1⁻¹ * x2⁻¹) * (x2 * a * x1 * a⁻¹ * x2⁻¹ * x1⁻¹)⁻¹ * (a * x2 * a⁻¹ * x2⁻¹ * x1⁻¹ * x2⁻¹)⁻¹) * ((a * x2 * a⁻¹ * x2⁻¹ * x1⁻¹ * a * x1 * x2 * x1⁻¹ * a⁻¹ * x2⁻¹) * (x2 * a * x1 * a⁻¹ * x2⁻¹ * x1⁻¹) * (a * x2 * a⁻¹ * x2⁻¹ * x1⁻¹ * a * x1 * x2 * x1⁻¹ * a⁻¹ * x2⁻¹)⁻¹) * ((a * x2 * a⁻¹ * x2⁻¹ * x1⁻¹ * a * x1 * x2) * (x1⁻¹ * a⁻¹ * x2⁻¹ * a * x2 * a * x1 * a⁻¹) * (a * x2 * a⁻¹ * x2⁻¹ * x1⁻¹ * a * x1 * x2)⁻¹) * ((a * x2 * a⁻¹ * x2⁻¹ * x1⁻¹ * a) * (x2 * a * x1 * a⁻¹ * x2⁻¹ * x1⁻¹)⁻¹ * (a * x2 * a⁻¹ * x2⁻¹ * x1⁻¹ * a)⁻¹) := by group
      _ = 1 := by rw [x2_a_x1_relator_eq_one H, x1_a_x2_relator_eq_one H]; group
  conj_a_x3 := by
    show (a * x3 * a⁻¹) = (x3)
    rw [← mul_inv_eq_one]
    calc (a * x3 * a⁻¹) * (x3)⁻¹ = ((a * x3 * a⁻¹) * (x3⁻¹ * a * x3 * a⁻¹) * (a * x3 * a⁻¹)⁻¹) := by group
      _ = 1 := by rw [x3_a_commutator_eq_one H]; group
  conj_b_x1 := by
    show (b * x1 * b⁻¹) = (x1)
    rw [← mul_inv_eq_one]
    calc (b * x1 * b⁻¹) * (x1)⁻¹ = ((b * x1 * x2 * a * x1⁻¹ * a⁻¹ * x2⁻¹ * b⁻¹) * (b * x2 * a * x1 * a⁻¹ * x2⁻¹ * b⁻¹ * x1⁻¹) * (b * x1 * x2 * a * x1⁻¹ * a⁻¹ * x2⁻¹ * b⁻¹)⁻¹) * ((b) * (x2 * a * x1 * a⁻¹ * x2⁻¹ * x1⁻¹)⁻¹ * (b)⁻¹) := by group
      _ = 1 := by rw [x2_a_x1_relator_eq_one H, b_x2_a_x1_relator_eq_one H]; group
  conj_b_x2 := by
    show (b * x2 * b⁻¹) = (x3⁻¹ * x2 * x3)
    rw [← mul_inv_eq_one]
    calc (b * x2 * b⁻¹) * (x3⁻¹ * x2 * x3)⁻¹ = ((b * x2 * b⁻¹ * x3⁻¹ * x2⁻¹ * b * x2 * a * x3 * a⁻¹ * x2⁻¹ * b⁻¹) * (x3⁻¹ * b * x2 * a * x3 * a⁻¹ * x2⁻¹ * b⁻¹)⁻¹ * (b * x2 * b⁻¹ * x3⁻¹ * x2⁻¹ * b * x2 * a * x3 * a⁻¹ * x2⁻¹ * b⁻¹)⁻¹) * ((b * x2 * b⁻¹ * x3⁻¹ * x2⁻¹ * b * x2 * a) * (x3 * a⁻¹ * b⁻¹ * a * x3⁻¹ * a⁻¹ * x2⁻¹ * b * x2 * a) * (b * x2 * b⁻¹ * x3⁻¹ * x2⁻¹ * b * x2 * a)⁻¹) * ((b * x2 * b⁻¹) * (x3⁻¹ * a * x3 * a⁻¹) * (b * x2 * b⁻¹)⁻¹) := by group
      _ = 1 := by rw [x3_a_b_x2_relator_eq_one H, x3_b_x2_a_relator_eq_one H, x3_a_commutator_eq_one H]; group
  conj_b_x3 := by
    show (b * x3 * b⁻¹) = (x3⁻¹ * x2⁻¹ * x3 * x2 * x3)
    rw [← mul_inv_eq_one]
    calc (b * x3 * b⁻¹) * (x3⁻¹ * x2⁻¹ * x3 * x2 * x3)⁻¹ = ((b * x3 * b⁻¹ * x3⁻¹ * x2⁻¹ * x3⁻¹ * x2 * a * x3 * a⁻¹) * (x3⁻¹ * a * x3 * a⁻¹)⁻¹ * (b * x3 * b⁻¹ * x3⁻¹ * x2⁻¹ * x3⁻¹ * x2 * a * x3 * a⁻¹)⁻¹) * ((b * x3 * b⁻¹ * x3⁻¹ * x2⁻¹ * x3⁻¹ * b * x2 * a) * (x3 * a⁻¹ * b⁻¹ * a * x3⁻¹ * a⁻¹ * x2⁻¹ * b * x2 * a)⁻¹ * (b * x3 * b⁻¹ * x3⁻¹ * x2⁻¹ * x3⁻¹ * b * x2 * a)⁻¹) * ((b * x3 * b⁻¹ * x3⁻¹ * x2⁻¹) * (x3⁻¹ * b * x2 * a * x3 * a⁻¹ * x2⁻¹ * b⁻¹) * (b * x3 * b⁻¹ * x3⁻¹ * x2⁻¹)⁻¹) * ((b * x3 * b⁻¹ * x3⁻¹ * x2⁻¹ * b * x2 * a * x3 * a⁻¹) * (x3⁻¹ * a * x3 * a⁻¹)⁻¹ * (b * x3 * b⁻¹ * x3⁻¹ * x2⁻¹ * b * x2 * a * x3 * a⁻¹)⁻¹) * ((b * x3 * b⁻¹ * x3⁻¹ * x2⁻¹ * b * x2 * a) * (x3 * a⁻¹ * b⁻¹ * a * x3⁻¹ * a⁻¹ * x2⁻¹ * b * x2 * a) * (b * x3 * b⁻¹ * x3⁻¹ * x2⁻¹ * b * x2 * a)⁻¹) * ((b * x3 * b⁻¹) * (x3⁻¹ * a * x3 * a⁻¹) * (b * x3 * b⁻¹)⁻¹) := by group
      _ = 1 := by rw [x3_a_b_x2_relator_eq_one H, x3_b_x2_a_relator_eq_one H, x3_a_commutator_eq_one H]; group

end GeneratorRelations

open GeneratorRelations in
theorem chamberRelationSolutionsEvalWords_holds : ChamberRelationSolutionsEvalWords := by
  intro G _ k hR h0 h1
  have H : NamedGeneratorHypotheses k (k 11 4)⁻¹ (k 7 5) (k 8 4) ((k 2 4)⁻¹ * k 11 4) (k 9 3)⁻¹ :=
    ⟨hR, h0, h1, by simp, rfl, rfl, by simp, by group⟩
  exact ⟨_, satisfiesPureMappingClassRelations H, apply_eq_evalWord_chamberDirectionWord H⟩

end FourManifoldQuotient
