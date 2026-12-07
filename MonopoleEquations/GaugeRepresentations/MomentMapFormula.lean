import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace MomentMapComponents
variable {r s : ℕ}

@[simp] theorem imaginaryQuaternion_re (x : Fin 3 → ℝ) : (imaginaryQuaternion x).re = 0 := rfl
@[simp] theorem imaginaryQuaternion_imI (x : Fin 3 → ℝ) : (imaginaryQuaternion x).imI = x 0 := rfl
@[simp] theorem imaginaryQuaternion_imJ (x : Fin 3 → ℝ) : (imaginaryQuaternion x).imJ = x 1 := rfl
@[simp] theorem imaginaryQuaternion_imK (x : Fin 3 → ℝ) : (imaginaryQuaternion x).imK = x 2 := rfl

theorem basisVector_apply (α β : GaugeAlgebraBasisIndex r s) : InfinitesimalGaugeAlgebra.basisVector α β = if β = α then 1 else 0 := by
  simp [InfinitesimalGaugeAlgebra.basisVector]

theorem spComponent_basisVector_inl (a a' : Fin r) (j : Fin 3) :
    (InfinitesimalGaugeAlgebra.basisVector (.inl (a', j) : GaugeAlgebraBasisIndex r s)).spComponent a = if a = a' then imaginaryUnits j else 0 := by
  by_cases h : a = a'
  · subst h; ext <;> fin_cases j <;> simp [InfinitesimalGaugeAlgebra.spComponent, basisVector_apply, imaginaryUnits]
  · ext <;> simp [InfinitesimalGaugeAlgebra.spComponent, basisVector_apply, h]

theorem spComponent_basisVector_inr (a : Fin r) (b : Fin s) : (InfinitesimalGaugeAlgebra.basisVector (.inr b : GaugeAlgebraBasisIndex r s)).spComponent a = 0 := by
  ext <;> simp [InfinitesimalGaugeAlgebra.spComponent, basisVector_apply]

theorem inner_eq_sum_coords_mul (a b : ℍ) :
    ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  simp [Quaternion.inner_def]

theorem polarizedMomentMap_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    (a : Fin 3) (v w : V) (α : GaugeAlgebraBasisIndex r s) :
    P.polarizedMomentMap a v w α = ⟪P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v), w⟫ := by
  simp [QuaternionicRepresentation.polarizedMomentMap, basisVector_apply, -Fintype.sum_sum_type, Finset.sum_ite_eq]
  rfl

theorem momentMap_ofMatrix {ι : Type} [Fintype ι] (M : GaugeAmbientAlgebra r s → ι → ι → ℍ) (v : QuaternionInnerProductSpace ι) (k : Fin 3)
    (α : GaugeAlgebraBasisIndex r s) :
    (QuaternionicRepresentation.ofMatrix M).momentMap v k α = ∑ i, ⟪imaginaryUnits k * (QuaternionicRepresentation.ofMatrix M).infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v i, v i⟫ := by
  rw [QuaternionicRepresentation.momentMap, polarizedMomentMap_apply, PiLp.inner_apply]
  rfl

theorem inner_imaginaryUnits_mul_eq_neg (k : Fin 3) (a b : ℍ) : ⟪imaginaryUnits k * a, b⟫ = -⟪a, imaginaryUnits k * b⟫ := by
  rw [inner_eq_sum_coords_mul, inner_eq_sum_coords_mul]; fin_cases k <;> simp [imaginaryUnits] <;> ring

theorem imCoords_commutator_imaginaryUnits (m l n : Fin 3) : imCoords (imaginaryUnits m * imaginaryUnits l - imaginaryUnits l * imaginaryUnits m) n = 2 * alternatingSymbolThree m l n := by
  fin_cases m <;> fin_cases l <;> fin_cases n <;> simp [imCoords, imaginaryUnits, alternatingSymbolThree] <;> norm_num

@[simp] theorem imCoords_zero (n : Fin 3) : imCoords 0 n = 0 := by fin_cases n <;> simp [imCoords]
@[simp] theorem quaternionCoords_zero (n : Fin 4) : quaternionCoords 0 n = 0 := by fin_cases n <;> simp [quaternionCoords]
@[simp] theorem quaternionCoords_neg (p : ℍ) (n : Fin 4) : quaternionCoords (-p) n = -quaternionCoords p n := by fin_cases n <;> simp [quaternionCoords]
end MomentMapComponents

namespace MomentMapComponents
theorem bifundamentalRep_momentMap (v : QuaternionInnerProductSpace BifundamentalIndex) (k : Fin 3) (α : GaugeAlgebraBasisIndex 2 1) :
    bifundamentalRep.momentMap v k α = ∑ i, ⟪imaginaryUnits k * bifundamentalRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v i, v i⟫ := momentMap_ofMatrix _ v k α

theorem bifundamentalRep_momentMap_first_sp (h : BifundamentalRepInfinitesimalActionEq) (v : QuaternionInnerProductSpace BifundamentalIndex) (k j : Fin 3) :
    bifundamentalRep.momentMap v k (.inl (0, j)) = bifundamentalMomentFirst (fun i => v i) k j := by
  unfold BifundamentalRepInfinitesimalActionEq at h; rw [bifundamentalRep_momentMap]
  simp [h, bifundamentalAction, spComponent_basisVector_inl, spComponent_basisVector_inr, basisVector_apply, bifundamentalMomentFirst, quaternionMomentMatrix]

theorem bifundamentalRep_momentMap_second_sp (h : BifundamentalRepInfinitesimalActionEq) (v : QuaternionInnerProductSpace BifundamentalIndex) (k j : Fin 3) :
    bifundamentalRep.momentMap v k (.inl (1, j)) = bifundamentalMomentSecond (fun i => v i) k j := by
  unfold BifundamentalRepInfinitesimalActionEq at h; rw [bifundamentalRep_momentMap]
  simp [h, bifundamentalAction, spComponent_basisVector_inl, spComponent_basisVector_inr, basisVector_apply, bifundamentalMomentSecond, imCoords_commutator_imaginaryUnits, Finset.mul_sum, inner_sum,
    sum_inner, real_inner_smul_left, Fintype.sum_prod_type]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> rw [Finset.sum_comm] <;> simp [Finset.mul_sum, mul_assoc]

theorem bifundamentalRep_momentMap_circle (h : BifundamentalRepInfinitesimalActionEq) (v : QuaternionInnerProductSpace BifundamentalIndex) (k : Fin 3) :
    bifundamentalRep.momentMap v k (.inr 0) = bifundamentalMomentCircle (fun i => v i) k := by
  unfold BifundamentalRepInfinitesimalActionEq at h; rw [bifundamentalRep_momentMap]
  simp [h, bifundamentalAction, spComponent_basisVector_inl, spComponent_basisVector_inr, basisVector_apply, bifundamentalMomentCircle, complexMulMatrix, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hs : ∀ x, ⟪imaginaryUnits k * v (1, x), v (0, x)⟫ = -⟪imaginaryUnits k * v (0, x), v (1, x)⟫ := fun x => by
    rw [inner_imaginaryUnits_mul_eq_neg, real_inner_comm]
  simp only [hs, Finset.sum_neg_distrib, neg_neg]; ring
end MomentMapComponents

namespace MomentMapComponents
variable (k j : Fin 3)
theorem sum_inner_bifundamentalAction_first (R : BifundamentalIndex → ℍ) : ∑ i, ⟪imaginaryUnits k * bifundamentalAction (imaginaryUnits j) 0 0 R i, R i⟫ = bifundamentalMomentFirst R k j := by
  simp [bifundamentalAction, bifundamentalMomentFirst, quaternionMomentMatrix]
theorem sum_inner_bifundamentalAction_second (R : BifundamentalIndex → ℍ) : ∑ i, ⟪imaginaryUnits k * bifundamentalAction 0 (imaginaryUnits j) 0 R i, R i⟫ = bifundamentalMomentSecond R k j := by
  simp [bifundamentalAction, bifundamentalMomentSecond, imCoords_commutator_imaginaryUnits, Finset.mul_sum, sum_inner, real_inner_smul_left, Fintype.sum_prod_type]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> rw [Finset.sum_comm] <;> simp [Finset.mul_sum, mul_assoc]
theorem sum_inner_bifundamentalAction_circle (R : BifundamentalIndex → ℍ) : ∑ i, ⟪imaginaryUnits k * bifundamentalAction 0 0 1 R i, R i⟫ = bifundamentalMomentCircle R k := by
  simp [bifundamentalAction, bifundamentalMomentCircle, complexMulMatrix, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hs : ∀ x, ⟪imaginaryUnits k * R (1, x), R (0, x)⟫ = -⟪imaginaryUnits k * R (0, x), R (1, x)⟫ := fun x => by
    rw [inner_imaginaryUnits_mul_eq_neg, real_inner_comm]
  simp only [hs, Finset.sum_neg_distrib, neg_neg]; ring
@[simp] theorem bifundamentalAction_zero (R : BifundamentalIndex → ℍ) (i : BifundamentalIndex) : bifundamentalAction 0 0 0 R i = 0 := by simp [bifundamentalAction]
theorem inner_doubletAction_sp (x : Fin 2 → ℍ) : ⟪imaginaryUnits k * doubletAction (imaginaryUnits j) 0 x 0, x 0⟫ + ⟪imaginaryUnits k * doubletAction (imaginaryUnits j) 0 x 1, x 1⟫ = doubletMomentSp x k j := by
  simp [doubletAction, doubletMomentSp, quaternionMomentMatrix, Fin.sum_univ_two]
theorem inner_doubletAction_circle (x : Fin 2 → ℍ) : ⟪imaginaryUnits k * doubletAction 0 1 x 0, x 0⟫ + ⟪imaginaryUnits k * doubletAction 0 1 x 1, x 1⟫ = doubletMomentCircle x k := by
  simp [doubletAction, doubletMomentCircle, complexMulMatrix, Fin.sum_univ_two]
  rw [inner_imaginaryUnits_mul_eq_neg, real_inner_comm]; ring
@[simp] theorem doubletAction_zero (x : Fin 2 → ℍ) (a : Fin 2) : doubletAction 0 0 x a = 0 := by simp [doubletAction]
theorem sum_inner_trifundamentalAction_first (A : Fin 4 → ℍ) : ∑ m, ⟪imaginaryUnits k * trifundamentalAction (imaginaryUnits j) 0 0 A m, A m⟫ = trifundamentalMomentFirst A k j := by
  simp [trifundamentalAction, trifundamentalMomentFirst, quaternionMomentMatrix]
theorem sum_inner_trifundamentalAction_second (A : Fin 4 → ℍ) : ∑ m, ⟪imaginaryUnits k * trifundamentalAction 0 (imaginaryUnits j) 0 A m, A m⟫ = trifundamentalMomentSecond A k j := by
  simp [trifundamentalAction, trifundamentalMomentSecond, Finset.mul_sum, sum_inner, real_inner_smul_left]
theorem sum_inner_trifundamentalAction_third (A : Fin 4 → ℍ) : ∑ m, ⟪imaginaryUnits k * trifundamentalAction 0 0 (imaginaryUnits j) A m, A m⟫ = trifundamentalMomentThird A k j := by
  simp [trifundamentalAction, trifundamentalMomentThird, Finset.mul_sum, sum_inner, real_inner_smul_left, Finset.sum_neg_distrib]
@[simp] theorem trifundamentalAction_zero (A : Fin 4 → ℍ) (m : Fin 4) : trifundamentalAction 0 0 0 A m = 0 := by simp [trifundamentalAction]
end MomentMapComponents

namespace MomentMapComponents
theorem bifundamentalDoubletFirstRep_momentMap_apply (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (k : Fin 3) (α : GaugeAlgebraBasisIndex 2 2) :
    bifundamentalDoubletFirstRep.momentMap v k α = ∑ i, ⟪imaginaryUnits k * bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v i, v i⟫ := momentMap_ofMatrix _ v k α
theorem bifundamentalDoubletSecondRep_momentMap_apply (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (k : Fin 3) (α : GaugeAlgebraBasisIndex 2 2) :
    bifundamentalDoubletSecondRep.momentMap v k α = ∑ i, ⟪imaginaryUnits k * bifundamentalDoubletSecondRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v i, v i⟫ := momentMap_ofMatrix _ v k α
theorem bifundamentalTrifundamentalRep_momentMap_apply (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4)) (k : Fin 3) (α : GaugeAlgebraBasisIndex 3 1) :
    bifundamentalTrifundamentalRep.momentMap v k α = ∑ i, ⟪imaginaryUnits k * bifundamentalTrifundamentalRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v i, v i⟫ := momentMap_ofMatrix _ v k α
end MomentMapComponents

open MomentMapComponents in
theorem bifundamentalRepMomentMapEq [Fact BifundamentalRepInfinitesimalActionEq] : BifundamentalRepMomentMapEq := fun v k =>
  ⟨bifundamentalRep_momentMap_first_sp Fact.out v k, bifundamentalRep_momentMap_second_sp Fact.out v k, bifundamentalRep_momentMap_circle Fact.out v k⟩
instance instFactBifundamentalRepMomentMapEq [Fact BifundamentalRepInfinitesimalActionEq] : Fact BifundamentalRepMomentMapEq := ⟨bifundamentalRepMomentMapEq⟩

open MomentMapComponents in
theorem bifundamentalDoubletFirstRepMomentMapEq [Fact BifundamentalDoubletFirstRepInfinitesimalActionEq] : BifundamentalDoubletFirstRepMomentMapEq := by
  intro v k
  have h : BifundamentalDoubletFirstRepInfinitesimalActionEq := Fact.out
  have h1 := fun ξ v => (h ξ v).1
  have h2 := fun ξ v => (h ξ v).2
  refine ⟨fun j => ?_, fun j => ?_, ?_, ?_⟩ <;> rw [bifundamentalDoubletFirstRep_momentMap_apply, Fintype.sum_sum_type] <;>
    simp [h1, h2, spComponent_basisVector_inl, spComponent_basisVector_inr, basisVector_apply, sum_inner_bifundamentalAction_first, sum_inner_bifundamentalAction_second, sum_inner_bifundamentalAction_circle, inner_doubletAction_sp, inner_doubletAction_circle]
instance instFactBifundamentalDoubletFirstRepMomentMapEq [Fact BifundamentalDoubletFirstRepInfinitesimalActionEq] : Fact BifundamentalDoubletFirstRepMomentMapEq := ⟨bifundamentalDoubletFirstRepMomentMapEq⟩

open MomentMapComponents in
theorem bifundamentalDoubletSecondRepMomentMapEq [Fact BifundamentalDoubletSecondRepInfinitesimalActionEq] : BifundamentalDoubletSecondRepMomentMapEq := by
  intro v k
  have h : BifundamentalDoubletSecondRepInfinitesimalActionEq := Fact.out
  have h1 := fun ξ v => (h ξ v).1
  have h2 := fun ξ v => (h ξ v).2
  refine ⟨fun j => ?_, fun j => ?_, ?_, ?_⟩ <;> rw [bifundamentalDoubletSecondRep_momentMap_apply, Fintype.sum_sum_type] <;>
    simp [h1, h2, spComponent_basisVector_inl, spComponent_basisVector_inr, basisVector_apply, sum_inner_bifundamentalAction_first, sum_inner_bifundamentalAction_second, sum_inner_bifundamentalAction_circle, inner_doubletAction_sp, inner_doubletAction_circle]
instance instFactBifundamentalDoubletSecondRepMomentMapEq [Fact BifundamentalDoubletSecondRepInfinitesimalActionEq] : Fact BifundamentalDoubletSecondRepMomentMapEq := ⟨bifundamentalDoubletSecondRepMomentMapEq⟩

open MomentMapComponents in
theorem bifundamentalTrifundamentalRepMomentMapEq [Fact BifundamentalTrifundamentalRepInfinitesimalActionEq] : BifundamentalTrifundamentalRepMomentMapEq := by
  intro v k
  have h : BifundamentalTrifundamentalRepInfinitesimalActionEq := Fact.out
  have h1 := fun ξ v => (h ξ v).1
  have h2 := fun ξ v => (h ξ v).2
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩ <;> rw [bifundamentalTrifundamentalRep_momentMap_apply, Fintype.sum_sum_type] <;>
    simp [h1, h2, spComponent_basisVector_inl, spComponent_basisVector_inr, basisVector_apply, sum_inner_bifundamentalAction_first, sum_inner_bifundamentalAction_second, sum_inner_bifundamentalAction_circle, sum_inner_trifundamentalAction_first, sum_inner_trifundamentalAction_second, sum_inner_trifundamentalAction_third]
instance instFactBifundamentalTrifundamentalRepMomentMapEq [Fact BifundamentalTrifundamentalRepInfinitesimalActionEq] : Fact BifundamentalTrifundamentalRepMomentMapEq := ⟨bifundamentalTrifundamentalRepMomentMapEq⟩
end MonopoleEquations
