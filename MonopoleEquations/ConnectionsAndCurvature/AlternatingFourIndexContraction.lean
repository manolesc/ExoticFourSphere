import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TransgressionLocalFormula

def alternatingContraction (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, alternatingSymbolFour i j k l * S i j k l

abbrev FourIndex := Fin 4 × Fin 4 × Fin 4 × Fin 4
def alternatingSymbolFourIndex (p : FourIndex) : ℝ := alternatingSymbolFour p.1 p.2.1 p.2.2.1 p.2.2.2

theorem alternatingContraction_eq_sum (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    alternatingContraction S = ∑ p : FourIndex, alternatingSymbolFourIndex p * S p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp only [alternatingContraction, alternatingSymbolFourIndex, Fintype.sum_prod_type]

theorem sum_alternatingSymbolFourIndex_mul_comp_equiv (σ : FourIndex ≃ FourIndex) (c : ℝ) (h : ∀ p, alternatingSymbolFourIndex p = c * alternatingSymbolFourIndex (σ p))
    (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ p : FourIndex, alternatingSymbolFourIndex p * S (σ p).1 (σ p).2.1 (σ p).2.2.1 (σ p).2.2.2 = c * alternatingContraction S := by
  rw [alternatingContraction_eq_sum, Finset.mul_sum]
  exact Fintype.sum_equiv σ _ _ fun p => by rw [h]; ring

variable (S T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)

theorem alternatingContraction_swap_first_second : alternatingContraction (fun i j k l => S j i k l) = -alternatingContraction S := by
  rw [alternatingContraction_eq_sum, neg_eq_neg_one_mul]
  exact sum_alternatingSymbolFourIndex_mul_comp_equiv ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl,
    fun _ => rfl⟩ (-1) (fun p => by simp only [alternatingSymbolFourIndex, alternatingSymbolFour, Equiv.coe_fn_mk]; ring) S
theorem alternatingContraction_swap_third_fourth : alternatingContraction (fun i j k l => S i j l k) = -alternatingContraction S := by
  rw [alternatingContraction_eq_sum, neg_eq_neg_one_mul]
  exact sum_alternatingSymbolFourIndex_mul_comp_equiv ⟨fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1), fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1),
    fun _ => rfl, fun _ => rfl⟩ (-1) (fun p => by simp only [alternatingSymbolFourIndex, alternatingSymbolFour, Equiv.coe_fn_mk]; ring) S
theorem alternatingContraction_swap_second_third : alternatingContraction (fun i j k l => S i k j l) = -alternatingContraction S := by
  rw [alternatingContraction_eq_sum, neg_eq_neg_one_mul]
  exact sum_alternatingSymbolFourIndex_mul_comp_equiv ⟨fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2), fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2),
    fun _ => rfl, fun _ => rfl⟩ (-1) (fun p => by simp only [alternatingSymbolFourIndex, alternatingSymbolFour, Equiv.coe_fn_mk]; ring) S
theorem alternatingContraction_swap_first_third : alternatingContraction (fun i j k l => S k j i l) = -alternatingContraction S := by
  rw [alternatingContraction_eq_sum, neg_eq_neg_one_mul]
  exact sum_alternatingSymbolFourIndex_mul_comp_equiv ⟨fun p => (p.2.2.1, p.2.1, p.1, p.2.2.2), fun p => (p.2.2.1, p.2.1, p.1, p.2.2.2),
    fun _ => rfl, fun _ => rfl⟩ (-1) (fun p => by simp only [alternatingSymbolFourIndex, alternatingSymbolFour, Equiv.coe_fn_mk]; ring) S
theorem alternatingContraction_swap_pairs : alternatingContraction (fun i j k l => S k l i j) = alternatingContraction S := by
  rw [alternatingContraction_eq_sum, ← one_mul (alternatingContraction S)]
  exact sum_alternatingSymbolFourIndex_mul_comp_equiv ⟨fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1),
    fun _ => rfl, fun _ => rfl⟩ 1 (fun p => by simp only [alternatingSymbolFourIndex, alternatingSymbolFour, Equiv.coe_fn_mk]; ring) S
theorem alternatingContraction_cycle_first_third_fourth : alternatingContraction (fun i j k l => S k j l i) = alternatingContraction S := by
  rw [alternatingContraction_eq_sum, ← one_mul (alternatingContraction S)]
  exact sum_alternatingSymbolFourIndex_mul_comp_equiv ⟨fun p => (p.2.2.1, p.2.1, p.2.2.2, p.1), fun p => (p.2.2.2, p.2.1, p.1, p.2.2.1),
    fun _ => rfl, fun _ => rfl⟩ 1 (fun p => by simp only [alternatingSymbolFourIndex, alternatingSymbolFour, Equiv.coe_fn_mk]; ring) S
theorem alternatingContraction_cycle_first_second_third : alternatingContraction (fun i j k l => S j k i l) = alternatingContraction S := by
  rw [alternatingContraction_eq_sum, ← one_mul (alternatingContraction S)]
  exact sum_alternatingSymbolFourIndex_mul_comp_equiv ⟨fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2), fun p => (p.2.2.1, p.1, p.2.1, p.2.2.2),
    fun _ => rfl, fun _ => rfl⟩ 1 (fun p => by simp only [alternatingSymbolFourIndex, alternatingSymbolFour, Equiv.coe_fn_mk]; ring) S
theorem alternatingContraction_cycle_second_third_fourth : alternatingContraction (fun i j k l => S i l j k) = alternatingContraction S := by
  rw [alternatingContraction_eq_sum, ← one_mul (alternatingContraction S)]
  exact sum_alternatingSymbolFourIndex_mul_comp_equiv ⟨fun p => (p.1, p.2.2.2, p.2.1, p.2.2.1), fun p => (p.1, p.2.2.1, p.2.2.2, p.2.1),
    fun _ => rfl, fun _ => rfl⟩ 1 (fun p => by simp only [alternatingSymbolFourIndex, alternatingSymbolFour, Equiv.coe_fn_mk]; ring) S

theorem alternatingContraction_add : alternatingContraction (fun i j k l => S i j k l + T i j k l) = alternatingContraction S + alternatingContraction T := by
  simp only [alternatingContraction, mul_add, Finset.sum_add_distrib]
theorem alternatingContraction_sub : alternatingContraction (fun i j k l => S i j k l - T i j k l) = alternatingContraction S - alternatingContraction T := by
  simp only [alternatingContraction, mul_sub, Finset.sum_sub_distrib]
theorem alternatingContraction_const_mul (c : ℝ) : alternatingContraction (fun i j k l => c * S i j k l) = c * alternatingContraction S := by
  simp only [alternatingContraction, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
    fun _ _ => by ring
theorem alternatingContraction_neg : alternatingContraction (fun i j k l => -S i j k l) = -alternatingContraction S := by
  simp only [alternatingContraction, mul_neg, Finset.sum_neg_distrib]
theorem alternatingContraction_zero : alternatingContraction (fun _ _ _ _ => 0) = 0 := by simp [alternatingContraction]
theorem alternatingContraction_congr {S T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (h : ∀ i j k l, S i j k l = T i j k l) :
    alternatingContraction S = alternatingContraction T := by
  simp only [alternatingContraction, h]

theorem alternatingContraction_eq_zero_of_cyclic_first_third_fourth (h : ∀ i j k l, S i j k l + S k j l i + S l j i k = 0) : alternatingContraction S = 0 := by
  have h1 := alternatingContraction_cycle_first_third_fourth S
  have h2 : alternatingContraction (fun i j k l => S l j i k) = alternatingContraction S := by
    rw [← h1]; exact alternatingContraction_cycle_first_third_fourth (fun i j k l => S k j l i)
  have h3 : alternatingContraction (fun i j k l => S i j k l + S k j l i + S l j i k) = 0 := by
    simp only [h, alternatingContraction_zero]
  rw [alternatingContraction_add, alternatingContraction_add, h1, h2] at h3
  linarith
theorem alternatingContraction_eq_zero_of_cyclic_first_second_third (h : ∀ i j k l, S i j k l + S j k i l + S k i j l = 0) : alternatingContraction S = 0 := by
  have h1 := alternatingContraction_cycle_first_second_third S
  have h2 : alternatingContraction (fun i j k l => S k i j l) = alternatingContraction S := by
    rw [← h1]; exact alternatingContraction_cycle_first_second_third (fun i j k l => S j k i l)
  have h3 : alternatingContraction (fun i j k l => S i j k l + S j k i l + S k i j l) = 0 := by
    simp only [h, alternatingContraction_zero]
  rw [alternatingContraction_add, alternatingContraction_add, h1, h2] at h3
  linarith

section
variable {r s : ℕ} (f : GaugeFactor r s)

def factorIndicator : GaugeFactor r s → ℝ := fun g => if g = f then 1 else 0

theorem factorInner_eq_inner_couplingScale (ξ η : InfinitesimalGaugeAlgebra r s) : factorInner f ξ η = ⟪InfinitesimalGaugeAlgebra.couplingScale (factorIndicator f) ξ, η⟫ := by
  simp only [factorInner, PiLp.inner_apply, InfinitesimalGaugeAlgebra.couplingScale_apply, factorIndicator, GaugeAlgebraBasisIndex.factor]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [RCLike.inner_apply]
  by_cases h : Sum.map Prod.fst id α = f <;> simp [h, mul_comm]

def factorInnerCLM : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] ℝ := innerSL ℝ ∘L InfinitesimalGaugeAlgebra.couplingScale (factorIndicator f)

theorem factorInnerCLM_apply (ξ η : InfinitesimalGaugeAlgebra r s) : factorInnerCLM f ξ η = factorInner f ξ η := by
  rw [factorInner_eq_inner_couplingScale]; rfl

variable {f}
theorem factorInner_comm (ξ η : InfinitesimalGaugeAlgebra r s) : factorInner f ξ η = factorInner f η ξ := by
  simp only [factorInner, mul_comm]
theorem factorInner_bracket_left (x y z : InfinitesimalGaugeAlgebra r s) : factorInner f (InfinitesimalGaugeAlgebra.bracket x y) z = factorInner f x (InfinitesimalGaugeAlgebra.bracket y z) := by
  rw [factorInner_eq_inner_couplingScale, factorInner_eq_inner_couplingScale, InfinitesimalGaugeAlgebra.inner_couplingScale, InfinitesimalGaugeAlgebra.inner_bracket_eq_inner_bracket, ← InfinitesimalGaugeAlgebra.couplingScale_bracket, ← InfinitesimalGaugeAlgebra.inner_couplingScale]
theorem factorInner_bracket_right_swap (x y z : InfinitesimalGaugeAlgebra r s) : factorInner f x (InfinitesimalGaugeAlgebra.bracket y z) = -factorInner f y (InfinitesimalGaugeAlgebra.bracket x z) := by
  rw [← factorInner_bracket_left, InfinitesimalGaugeAlgebra.bracket_anticomm, ← factorInnerCLM_apply, map_neg, ContinuousLinearMap.neg_apply, factorInnerCLM_apply,
    factorInner_bracket_left]
theorem factorInner_add_left (x y z : InfinitesimalGaugeAlgebra r s) : factorInner f (x + y) z = factorInner f x z + factorInner f y z := by
  simp only [← factorInnerCLM_apply, map_add, ContinuousLinearMap.add_apply]
theorem factorInner_add_right (x y z : InfinitesimalGaugeAlgebra r s) : factorInner f x (y + z) = factorInner f x y + factorInner f x z := by
  simp only [← factorInnerCLM_apply, map_add]
theorem factorInner_sub_left (x y z : InfinitesimalGaugeAlgebra r s) : factorInner f (x - y) z = factorInner f x z - factorInner f y z := by
  simp only [← factorInnerCLM_apply, map_sub, ContinuousLinearMap.sub_apply]
theorem factorInner_sub_right (x y z : InfinitesimalGaugeAlgebra r s) : factorInner f x (y - z) = factorInner f x y - factorInner f x z := by
  simp only [← factorInnerCLM_apply, map_sub]
theorem factorInner_smul_right (c : ℝ) (x z : InfinitesimalGaugeAlgebra r s) : factorInner f x (c • z) = c * factorInner f x z := by
  simp only [← factorInnerCLM_apply, map_smul, smul_eq_mul]
theorem factorInner_zero_right (x : InfinitesimalGaugeAlgebra r s) : factorInner f x 0 = 0 := by
  simp only [← factorInnerCLM_apply, map_zero]
theorem factorInner_sum_smul_right (x : InfinitesimalGaugeAlgebra r s) (c : Fin 4 → ℝ) (y : Fin 4 → InfinitesimalGaugeAlgebra r s) :
    factorInner f x (∑ m, c m • y m) = ∑ m, c m * factorInner f x (y m) := by
  simp only [← factorInnerCLM_apply, map_sum, map_smul, smul_eq_mul]
theorem factorInner_sum_smul_left (c : Fin 4 → ℝ) (y : Fin 4 → InfinitesimalGaugeAlgebra r s) (z : InfinitesimalGaugeAlgebra r s) :
    factorInner f (∑ m, c m • y m) z = ∑ m, c m * factorInner f (y m) z := by
  simp only [← factorInnerCLM_apply, map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
end

end TransgressionLocalFormula
end MonopoleEquations
