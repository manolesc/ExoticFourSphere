import MonopoleEquations.ConnectionsAndCurvature.ReducibleConnectionChargeAlgebra
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ReducibleConnectionCharge
variable {r s : ℕ}

def innerTwoForm (c : ℝ) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (η : InfinitesimalGaugeAlgebra r s) : CotangentTensor (CotangentTensor ℝ) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => c * ⟪F i j, η⟫

@[simp] theorem innerTwoForm_apply (c : ℝ) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (η : InfinitesimalGaugeAlgebra r s) (i j : Fin 4) :
    innerTwoForm c F η i j = c * ⟪F i j, η⟫ := rfl

theorem selfDualPart_innerTwoForm (c : ℝ) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (η : InfinitesimalGaugeAlgebra r s) (a : Fin 3) :
    selfDualComponents ℝ (innerTwoForm c F η) a = c * ⟪selfDualComponents _ F a, η⟫ ∧ antiSelfDualComponents ℝ (innerTwoForm c F η) a = c * ⟪antiSelfDualComponents _ F a, η⟫ := by
  fin_cases a <;> simp [selfDualComponents, antiSelfDualComponents, inner_add_left, inner_sub_left, mul_add, mul_sub]

theorem bracket_selfDualPart_eq_zero (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (η : InfinitesimalGaugeAlgebra r s) (h : ∀ i j, InfinitesimalGaugeAlgebra.bracket (F i j) η = 0) (a : Fin 3) :
    InfinitesimalGaugeAlgebra.bracket (selfDualComponents _ F a) η = 0 ∧ InfinitesimalGaugeAlgebra.bracket (antiSelfDualComponents _ F a) η = 0 := by
  fin_cases a <;> simp [selfDualComponents, antiSelfDualComponents, map_add, map_sub, h]

theorem norm_sq_selfDualTensor (v : SelfDualTensor ℝ) : ‖v‖ ^ 2 = ∑ a, v a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

theorem sum_ite_factor_inl (f : Fin r) (g : GaugeAlgebraBasisIndex r s → ℝ) :
    ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = .inl f then g α else 0) = ∑ k, g (.inl (f, k)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [GaugeAlgebraBasisIndex.factor]

theorem sum_ite_factor_inr (b : Fin s) (g : GaugeAlgebraBasisIndex r s → ℝ) :
    ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = .inr b then g α else 0) = g (.inr b) := by
  rw [Fintype.sum_sum_type]
  simp [GaugeAlgebraBasisIndex.factor]

theorem inner_eq_sum_of_factor_support (w η : InfinitesimalGaugeAlgebra r s) (f : Fin r) (hη : ∀ α : GaugeAlgebraBasisIndex r s, α.factor ≠ .inl f → η α = 0) :
    ⟪w, η⟫ = ∑ k, w (.inl (f, k)) * η (.inl (f, k)) := by
  rw [GaugeAlgebraBracketFormulas.inner_def]
  have h2 : ∑ b : Fin s, w (.inr b) * η (.inr b) = 0 :=
    Finset.sum_eq_zero fun b _ => by rw [hη (.inr b) (by simp [GaugeAlgebraBasisIndex.factor]), mul_zero]
  rw [h2, add_zero, Finset.sum_eq_single f]
  · intro a _ ha
    exact Finset.sum_eq_zero fun k _ => by rw [hη (.inl (a, k)) (by simp [GaugeAlgebraBasisIndex.factor, ha]), mul_zero]
  · simp

theorem sum_sq_eq_inner_sq_of_bracket_eq_zero (w η : InfinitesimalGaugeAlgebra r s) (f : Fin r) {c : ℝ} (hc : c ≠ 0)
    (hη : ∀ α : GaugeAlgebraBasisIndex r s, α.factor ≠ .inl f → η α = 0) (hn : ∑ k, η (.inl (f, k)) ^ 2 = c ^ 2)
    (hb : InfinitesimalGaugeAlgebra.bracket w η = 0) : ∑ k, w (.inl (f, k)) ^ 2 = (c⁻¹ * ⟪w, η⟫) ^ 2 := by
  have hl := sum_sq_mul_sum_sq_eq_sq_of_bracket_eq_zero w η f hb
  rw [hn, ← inner_eq_sum_of_factor_support w η f hη] at hl
  field_simp
  linarith

theorem topologicalChargeDensity_inl_eq (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (η : InfinitesimalGaugeAlgebra r s) (f : Fin r) {c : ℝ} (hc : c ≠ 0)
    (hη : ∀ α : GaugeAlgebraBasisIndex r s, α.factor ≠ .inl f → η α = 0) (hn : ∑ k, η (.inl (f, k)) ^ 2 = c ^ 2)
    (hbr : ∀ i j, InfinitesimalGaugeAlgebra.bracket (F i j) η = 0) :
    topologicalChargeDensity (.inl f) F = ‖selfDualComponents ℝ (innerTwoForm c⁻¹ F η)‖ ^ 2 - ‖antiSelfDualComponents ℝ (innerTwoForm c⁻¹ F η)‖ ^ 2 := by
  rw [norm_sq_selfDualTensor, norm_sq_selfDualTensor, ← Finset.sum_sub_distrib, topologicalChargeDensity]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_ite_factor_inl f (fun α => selfDualComponents _ F a α ^ 2 - antiSelfDualComponents _ F a α ^ 2), Finset.sum_sub_distrib,
    sum_sq_eq_inner_sq_of_bracket_eq_zero _ η f hc hη hn (bracket_selfDualPart_eq_zero F η hbr a).1, sum_sq_eq_inner_sq_of_bracket_eq_zero _ η f hc hη hn (bracket_selfDualPart_eq_zero F η hbr a).2,
    (selfDualPart_innerTwoForm c⁻¹ F η a).1, (selfDualPart_innerTwoForm c⁻¹ F η a).2]

theorem topologicalChargeDensity_inr_eq (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (b : Fin s) :
    topologicalChargeDensity (.inr b) F = ‖selfDualComponents ℝ (innerTwoForm 1 F (InfinitesimalGaugeAlgebra.basisVector (.inr b)))‖ ^ 2 -
      ‖antiSelfDualComponents ℝ (innerTwoForm 1 F (InfinitesimalGaugeAlgebra.basisVector (.inr b)))‖ ^ 2 := by
  rw [norm_sq_selfDualTensor, norm_sq_selfDualTensor, ← Finset.sum_sub_distrib, topologicalChargeDensity]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_ite_factor_inr b (fun α => selfDualComponents _ F a α ^ 2 - antiSelfDualComponents _ F a α ^ 2),
    (selfDualPart_innerTwoForm 1 F _ a).1, (selfDualPart_innerTwoForm 1 F _ a).2, InfinitesimalGaugeAlgebra.inner_basisVector, InfinitesimalGaugeAlgebra.inner_basisVector, one_mul, one_mul]

end ReducibleConnectionCharge
end MonopoleEquations
