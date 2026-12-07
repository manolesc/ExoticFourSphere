import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.PositiveClassTypeSymmetry
import MonopoleEquations.RadialAndCylinderGauges.UnitAmplitudePath
noncomputable section
namespace MonopoleEquations
namespace AdmissiblePathConstruction
open PlanarFieldEquations

lemma exists_isAdmissible_path_of_unitAmplitudePath (v t : Fin 4 → ℝ) (hp : (unitAmplitudePath v t).IsAdmissible) (h : t 0 = -1 / 2 ∨ t 1 = -1 / 2) :
    ∃ p : PlanarFieldEquations.ParameterPath, p.IsAdmissible ∧ p.tauAt 0 = 0 ∧ p.exponentsAt 0 = v ∧ p.tauAt 1 = 1 ∧ (p.exponentsAt 1 0 = -1 / 2 ∨ p.exponentsAt 1 1 = -1 / 2) := by
  obtain ⟨a, b, c, d⟩ := unitAmplitudePath_endpoints v t
  exact ⟨unitAmplitudePath v t, hp, a, b, c, by rw [d]; exact h⟩

end AdmissiblePathConstruction
open PlanarFieldEquations AdmissiblePathConstruction

theorem exponentTypesAndPathsAdmissible : ExponentTypesAndPathsAdmissible := by
  refine ⟨fun y hy => ⟨admissibleExponentsAt_zero_of_mem_positiveClassTypes hy, negLastTwoCoords_mem_positiveClassTypes hy, negLastTwoCoords_negLastTwoCoords y⟩, baseType_mem_positiveClassTypes, negLastTwoCoords_baseType, finite_positiveClassTypes_of_abs_le,
    ⟨unitAmplitudePath baseType 0, isAdmissible_unitAmplitudePath_baseType_zero, (unitAmplitudePath_endpoints _ _).1, (unitAmplitudePath_endpoints _ _).2.1, (unitAmplitudePath_endpoints _ _).2.2.1, (unitAmplitudePath_endpoints _ _).2.2.2⟩, ?_⟩
  intro y hy hi hne
  have h2 : y 2 = 0 := by
    have := congrFun hi 2
    rw [(negLastTwoCoords_apply y).2.2.1] at this
    linarith
  have h3 : y 3 = 0 := by
    have := congrFun hi 3
    rw [(negLastTwoCoords_apply y).2.2.2] at this
    linarith
  obtain ⟨h | h, h1⟩ := hy
  · obtain ⟨h0, -⟩ := h
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (by funext i; fin_cases i <;> simp [baseType, h0, h1, h2, h3]) hne
    · have e : y = ![1 / 6, -1 / 2, 0, 0] := by funext i; fin_cases i <;> simp [h0, h1, h2, h3]
      subst e
      exact exists_isAdmissible_path_of_unitAmplitudePath _ _ isAdmissible_unitAmplitudePath_first_coord_to_zero (Or.inr (by norm_num))
    · have e : y = ![-1 / 2, 1 / 6, 0, 0] := by funext i; fin_cases i <;> simp [h0, h1, h2, h3]
      subst e
      exact exists_isAdmissible_path_of_unitAmplitudePath _ _ isAdmissible_unitAmplitudePath_second_coord_to_quarter (Or.inl (by norm_num))
    · have e : y = ![-1 / 2, -1 / 2, 0, 0] := by funext i; fin_cases i <;> simp [h0, h1, h2, h3]
      subst e
      exact exists_isAdmissible_path_of_unitAmplitudePath _ _ isAdmissible_unitAmplitudePath_const_neg_half (Or.inl (by norm_num))
  · exfalso
    obtain ⟨-, k, l, hk, -⟩ := h
    have : ((1 + 2 * k : ℤ) : ℝ) = 0 := by push_cast; linarith
    have : 1 + 2 * k = 0 := by exact_mod_cast this
    omega

instance instFactExponentTypesAndPathsAdmissible : Fact ExponentTypesAndPathsAdmissible := ⟨exponentTypesAndPathsAdmissible⟩

end MonopoleEquations
