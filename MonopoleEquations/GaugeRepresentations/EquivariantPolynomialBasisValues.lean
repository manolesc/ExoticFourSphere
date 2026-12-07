import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.EquivariantPolynomialValues
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.EquivariantPolynomialSpan

def spFactorIndicator (a : Fin 2) : GaugeFactor 2 2 → ℝ := fun f => if f = .inl a then 1 else 0

theorem bifundamentalDoubletFirstRep_quaternionMul_apply (a : ℍ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (i : BifundamentalIndex ⊕ Fin 2) : bifundamentalDoubletFirstRep.quaternionMul a v i = a * v i := rfl
theorem bifundamentalDoubletFirstRep_infinitesimalAction_inl (ξ v i) : bifundamentalDoubletFirstRep.infinitesimalAction ξ v (.inl i) =
    bifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ (.inr 0)) (fun j => v (.inl j)) i := (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepInfinitesimalActionEq ξ v).1 i
theorem bifundamentalDoubletFirstRep_infinitesimalAction_inr (ξ v a) : bifundamentalDoubletFirstRep.infinitesimalAction ξ v (.inr a) =
    doubletAction (ξ.spComponent 0) (ξ (.inr 1)) (fun b => v (.inr b)) a := (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepInfinitesimalActionEq ξ v).2 a

theorem couplingScale_spFactorIndicator (a : Fin 2) (ξ : InfinitesimalGaugeAlgebra 2 2) (x : Fin 3 → ℝ) (h : ∀ j, ξ (.inl (a, j)) = x j) :
    InfinitesimalGaugeAlgebra.couplingScale (spFactorIndicator a) ξ = ∑ j, x j • InfinitesimalGaugeAlgebra.basisVector (.inl (a, j)) := by
  ext (⟨b, k⟩ | c)
  · by_cases hb : b = a
    · subst hb
      fin_cases k <;> simp [InfinitesimalGaugeAlgebra.couplingScale_apply, spFactorIndicator, GaugeAlgebraBasisIndex.factor, InfinitesimalGaugeAlgebra.basisVector, h, Fin.sum_univ_three]
    · simp [InfinitesimalGaugeAlgebra.couplingScale_apply, spFactorIndicator, GaugeAlgebraBasisIndex.factor, InfinitesimalGaugeAlgebra.basisVector, hb, Fin.sum_univ_three]
  · simp [InfinitesimalGaugeAlgebra.couplingScale_apply, spFactorIndicator, GaugeAlgebraBasisIndex.factor, InfinitesimalGaugeAlgebra.basisVector, Fin.sum_univ_three]

theorem inv_sqrt_two_mul_inv_sqrt_two : (√2 : ℝ)⁻¹ * (√2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem polarizedMomentMap_inr_one_inr_one_apply_inl_zero (k j : Fin 3) : bifundamentalDoubletFirstRep.polarizedMomentMap k (firstRepBasePoint 1) (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 1))
    (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 1)) (firstRepBasePoint 1))) (.inl (0, j)) = if j = k then -1 else 0 := by
  simp only [QuaternionicRepresentation.polarizedMomentMap_apply, QuaternionInnerProductSpace.inner_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, bifundamentalDoubletFirstRep_quaternionMul_apply, bifundamentalDoubletFirstRep_infinitesimalAction_inl, bifundamentalDoubletFirstRep_infinitesimalAction_inr,
    bifundamentalAction, doubletAction, Fin.sum_univ_two, Fin.sum_univ_three, quaternion_inner_eq_coords]
  fin_cases k <;> fin_cases j <;> simp [firstRepBasePoint, InfinitesimalGaugeAlgebra.spComponent, InfinitesimalGaugeAlgebra.basisVector, imCoords, imaginaryUnits, complexMulMatrix]

theorem polarizedMomentMap_inr_zero_inr_zero_apply_inl_one (j : Fin 3) : bifundamentalDoubletFirstRep.polarizedMomentMap 0 (firstRepBasePoint 1) (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 0))
    (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 0)) (firstRepBasePoint 1))) (.inl (1, j)) = if j = 0 then -2 else 0 := by
  simp only [QuaternionicRepresentation.polarizedMomentMap_apply, QuaternionInnerProductSpace.inner_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, bifundamentalDoubletFirstRep_quaternionMul_apply, bifundamentalDoubletFirstRep_infinitesimalAction_inl, bifundamentalDoubletFirstRep_infinitesimalAction_inr,
    bifundamentalAction, doubletAction, Fin.sum_univ_two, Fin.sum_univ_three, quaternion_inner_eq_coords]
  fin_cases j <;> simp [firstRepBasePoint, InfinitesimalGaugeAlgebra.spComponent, InfinitesimalGaugeAlgebra.basisVector, imCoords, imaginaryUnits, complexMulMatrix]
  linear_combination (-4) * inv_sqrt_two_mul_inv_sqrt_two

theorem polarizedMomentMap_inr_zero_inl_zero_two_apply_inl_one (j : Fin 3) : bifundamentalDoubletFirstRep.polarizedMomentMap 0 (firstRepBasePoint 1) (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 0))
    (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inl (0, 2))) (firstRepBasePoint 1))) (.inl (1, j)) = if j = 1 then -4 * (√2)⁻¹ else 0 := by
  simp only [QuaternionicRepresentation.polarizedMomentMap_apply, QuaternionInnerProductSpace.inner_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, bifundamentalDoubletFirstRep_quaternionMul_apply, bifundamentalDoubletFirstRep_infinitesimalAction_inl, bifundamentalDoubletFirstRep_infinitesimalAction_inr,
    bifundamentalAction, doubletAction, Fin.sum_univ_two, Fin.sum_univ_three, quaternion_inner_eq_coords]
  fin_cases j <;> simp [firstRepBasePoint, InfinitesimalGaugeAlgebra.spComponent, InfinitesimalGaugeAlgebra.basisVector, imCoords, imaginaryUnits, complexMulMatrix]
  ring

theorem polarizedMomentMap_inr_zero_inl_zero_one_apply_inl_one (j : Fin 3) : bifundamentalDoubletFirstRep.polarizedMomentMap 0 (firstRepBasePoint 1) (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 0))
    (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inl (0, 1))) (firstRepBasePoint 1))) (.inl (1, j)) = if j = 2 then 4 * (√2)⁻¹ else 0 := by
  simp only [QuaternionicRepresentation.polarizedMomentMap_apply, QuaternionInnerProductSpace.inner_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, bifundamentalDoubletFirstRep_quaternionMul_apply, bifundamentalDoubletFirstRep_infinitesimalAction_inl, bifundamentalDoubletFirstRep_infinitesimalAction_inr,
    bifundamentalAction, doubletAction, Fin.sum_univ_two, Fin.sum_univ_three, quaternion_inner_eq_coords]
  fin_cases j <;> simp [firstRepBasePoint, InfinitesimalGaugeAlgebra.spComponent, InfinitesimalGaugeAlgebra.basisVector, imCoords, imaginaryUnits, complexMulMatrix]
  ring

theorem isEquivariantPolynomialValue_basisVector_of_polarizedMomentMap {d : ℕ} {w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)} (h : IsEquivariantPolynomialValue bifundamentalDoubletFirstRep (firstRepBasePoint 1) d bifundamentalDoubletFirstRep.groupAction w) (k : Fin 3)
    (a : Fin 2) (l : Fin 3) (c : ℝ) (hc : c ≠ 0)
    (hv : ∀ j, bifundamentalDoubletFirstRep.polarizedMomentMap k (firstRepBasePoint 1) w (.inl (a, j)) = if j = l then c else 0) :
    IsEquivariantPolynomialValue bifundamentalDoubletFirstRep (firstRepBasePoint 1) (d + 1) InfinitesimalGaugeAlgebra.adjointAction (InfinitesimalGaugeAlgebra.basisVector (.inl (a, l))) := by
  have h1 := (h.couplingScale_polarizedMomentMap QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary k (spFactorIndicator a)).smul c⁻¹
  rw [couplingScale_spFactorIndicator a _ _ hv] at h1
  simpa [ite_smul, smul_smul, hc] using h1

theorem isEquivariantPolynomialValue_basisVector_inl_zero (k : Fin 3) : IsEquivariantPolynomialValue bifundamentalDoubletFirstRep (firstRepBasePoint 1) 2 InfinitesimalGaugeAlgebra.adjointAction (InfinitesimalGaugeAlgebra.basisVector (.inl (0, k))) :=
  isEquivariantPolynomialValue_basisVector_of_polarizedMomentMap (((IsEquivariantPolynomialValue.basisVector_inr 1).infinitesimalAction QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).infinitesimalAction_basisVector_inr QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary 1) k 0 k (-1) (by norm_num) (polarizedMomentMap_inr_one_inr_one_apply_inl_zero k)

theorem exists_le_four_isEquivariantPolynomialValue_basisVector (α : GaugeAlgebraBasisIndex 2 2) : ∃ d ≤ 4, IsEquivariantPolynomialValue bifundamentalDoubletFirstRep (firstRepBasePoint 1) d InfinitesimalGaugeAlgebra.adjointAction (InfinitesimalGaugeAlgebra.basisVector α) := by
  have hV := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  have h2 : (√2 : ℝ)⁻¹ ≠ 0 := by positivity
  rcases α with ⟨a, k⟩ | b
  · fin_cases a
    · exact ⟨2, by norm_num, isEquivariantPolynomialValue_basisVector_inl_zero k⟩
    · fin_cases k
      · exact ⟨2, by norm_num, isEquivariantPolynomialValue_basisVector_of_polarizedMomentMap (((IsEquivariantPolynomialValue.basisVector_inr 0).infinitesimalAction hV).infinitesimalAction_basisVector_inr hV 0) 0 1 0 (-2) (by norm_num) polarizedMomentMap_inr_zero_inr_zero_apply_inl_one⟩
      · exact ⟨4, le_rfl, isEquivariantPolynomialValue_basisVector_of_polarizedMomentMap (((isEquivariantPolynomialValue_basisVector_inl_zero 2).infinitesimalAction hV).infinitesimalAction_basisVector_inr hV 0) 0 1 1 _ (mul_ne_zero (by norm_num) h2) polarizedMomentMap_inr_zero_inl_zero_two_apply_inl_one⟩
      · exact ⟨4, le_rfl, isEquivariantPolynomialValue_basisVector_of_polarizedMomentMap (((isEquivariantPolynomialValue_basisVector_inl_zero 1).infinitesimalAction hV).infinitesimalAction_basisVector_inr hV 0) 0 1 2 _ (mul_ne_zero (by norm_num) h2) polarizedMomentMap_inr_zero_inl_zero_one_apply_inl_one⟩
  · exact ⟨0, by norm_num, IsEquivariantPolynomialValue.basisVector_inr b⟩
end MonopoleEquations.EquivariantPolynomialSpan
