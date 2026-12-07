import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FirstRepOrbitMapInjectivity

def quaternionOfCoords (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) (α : GaugeAlgebraBasisIndex 2 2) : ℍ := ∑ m, ξ m α • quaternionBasis m

@[simp] theorem quaternionOfCoords_re (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) (α : GaugeAlgebraBasisIndex 2 2) : (quaternionOfCoords ξ α).re = ξ 0 α := by
  simp [quaternionOfCoords, quaternionBasis, Fin.sum_univ_four]
@[simp] theorem quaternionOfCoords_imI (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) (α : GaugeAlgebraBasisIndex 2 2) : (quaternionOfCoords ξ α).imI = ξ 1 α := by
  simp [quaternionOfCoords, quaternionBasis, Fin.sum_univ_four]
@[simp] theorem quaternionOfCoords_imJ (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) (α : GaugeAlgebraBasisIndex 2 2) : (quaternionOfCoords ξ α).imJ = ξ 2 α := by
  simp [quaternionOfCoords, quaternionBasis, Fin.sum_univ_four]
@[simp] theorem quaternionOfCoords_imK (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) (α : GaugeAlgebraBasisIndex 2 2) : (quaternionOfCoords ξ α).imK = ξ 3 α := by
  simp [quaternionOfCoords, quaternionBasis, Fin.sum_univ_four]

theorem eq_zero_of_quaternionOfCoords_eq_zero {ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2} (h : ∀ α, quaternionOfCoords ξ α = 0) : ξ = 0 := by
  funext m; ext α
  have h0 := congrArg (fun q : ℍ => q.re) (h α)
  have h1 := congrArg (fun q : ℍ => q.imI) (h α)
  have h2 := congrArg (fun q : ℍ => q.imJ) (h α)
  have h3 := congrArg (fun q : ℍ => q.imK) (h α)
  simp only [quaternionOfCoords_re, quaternionOfCoords_imI, quaternionOfCoords_imJ, quaternionOfCoords_imK] at h0 h1 h2 h3
  fin_cases m <;> simp_all

theorem quaternionicOrbitMap_firstRepBasePoint_apply (σ : ℝ) (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) (j : BifundamentalIndex ⊕ Fin 2) :
    bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint σ) ξ j = ∑ m, quaternionBasis m * bifundamentalDoubletFirstRep.infinitesimalAction (ξ m) (firstRepBasePoint σ) j := by
  simp [QuaternionicRepresentation.quaternionicOrbitMap, bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul]

section
variable [Fact BifundamentalDoubletFirstRepInfinitesimalActionEq]
theorem infinitesimalAction_inl (ξ : InfinitesimalGaugeAlgebra 2 2) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (i : BifundamentalIndex) :
    bifundamentalDoubletFirstRep.infinitesimalAction ξ v (.inl i) = bifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ (.inr 0)) (fun j => v (.inl j)) i :=
  ((Fact.out : BifundamentalDoubletFirstRepInfinitesimalActionEq) ξ v).1 i
theorem infinitesimalAction_inr (ξ : InfinitesimalGaugeAlgebra 2 2) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (a : Fin 2) :
    bifundamentalDoubletFirstRep.infinitesimalAction ξ v (.inr a) = doubletAction (ξ.spComponent 0) (ξ (.inr 1)) (fun b => v (.inr b)) a :=
  ((Fact.out : BifundamentalDoubletFirstRepInfinitesimalActionEq) ξ v).2 a

theorem quaternionicOrbitMap_firstRepBasePoint_inr_one (σ : ℝ) (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint σ) ξ (.inr 1) = quaternionOfCoords ξ (.inr 1) := by
  rw [quaternionicOrbitMap_firstRepBasePoint_apply]; simp only [infinitesimalAction_inl, infinitesimalAction_inr]; ext <;>
  simp [bifundamentalAction, doubletAction, quaternionOfCoords, firstRepBasePoint, InfinitesimalGaugeAlgebra.spComponent, complexMulMatrix, quaternionBasis, imaginaryUnits, imCoords, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
theorem quaternionicOrbitMap_firstRepBasePoint_inr_zero (σ : ℝ) (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint σ) ξ (.inr 0) =
      -(quaternionOfCoords ξ (.inl (0, 0)) * imaginaryUnits 0 + quaternionOfCoords ξ (.inl (0, 1)) * imaginaryUnits 1 + quaternionOfCoords ξ (.inl (0, 2)) * imaginaryUnits 2) := by
  rw [quaternionicOrbitMap_firstRepBasePoint_apply]; simp only [infinitesimalAction_inl, infinitesimalAction_inr]; ext <;>
  simp [bifundamentalAction, doubletAction, quaternionOfCoords, firstRepBasePoint, InfinitesimalGaugeAlgebra.spComponent, complexMulMatrix, quaternionBasis, imaginaryUnits, imCoords, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
theorem quaternionicOrbitMap_firstRepBasePoint_inl_zero_zero (σ : ℝ) (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint σ) ξ (.inl (0, 0)) =
      -(quaternionOfCoords ξ (.inl (0, 0)) * (imaginaryUnits 0 * imaginaryUnits 0) + quaternionOfCoords ξ (.inl (0, 1)) * (imaginaryUnits 0 * imaginaryUnits 1)
        + quaternionOfCoords ξ (.inl (0, 2)) * (imaginaryUnits 0 * imaginaryUnits 2)) := by
  rw [quaternionicOrbitMap_firstRepBasePoint_apply]; simp only [infinitesimalAction_inl, infinitesimalAction_inr]; ext <;>
  simp [bifundamentalAction, doubletAction, quaternionOfCoords, firstRepBasePoint, InfinitesimalGaugeAlgebra.spComponent, complexMulMatrix, quaternionBasis, imaginaryUnits, imCoords, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
theorem quaternionicOrbitMap_firstRepBasePoint_inl_zero_one (σ : ℝ) (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint σ) ξ (.inl (0, 1)) =
      (2 : ℝ) • (quaternionOfCoords ξ (.inl (1, 2)) * imaginaryUnits 0) - (σ / √2) • (quaternionOfCoords ξ (.inr 0) * imaginaryUnits 1) := by
  rw [quaternionicOrbitMap_firstRepBasePoint_apply]; simp only [infinitesimalAction_inl, infinitesimalAction_inr]; ext <;>
  simp [bifundamentalAction, doubletAction, quaternionOfCoords, firstRepBasePoint, InfinitesimalGaugeAlgebra.spComponent, complexMulMatrix, quaternionBasis, imaginaryUnits, imCoords, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
theorem quaternionicOrbitMap_firstRepBasePoint_inl_zero_two (σ : ℝ) (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint σ) ξ (.inl (0, 2)) =
      -((2 : ℝ) • (quaternionOfCoords ξ (.inl (1, 1)) * imaginaryUnits 0)) - (σ / √2) • (quaternionOfCoords ξ (.inr 0) * imaginaryUnits 2) := by
  rw [quaternionicOrbitMap_firstRepBasePoint_apply]; simp only [infinitesimalAction_inl, infinitesimalAction_inr]; ext <;>
  simp [bifundamentalAction, doubletAction, quaternionOfCoords, firstRepBasePoint, InfinitesimalGaugeAlgebra.spComponent, complexMulMatrix, quaternionBasis, imaginaryUnits, imCoords, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
theorem quaternionicOrbitMap_firstRepBasePoint_inl_one_zero (σ : ℝ) (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint σ) ξ (.inl (1, 0)) =
      (2 * (σ / √2)) • (quaternionOfCoords ξ (.inl (1, 1)) * imaginaryUnits 2) - (2 * (σ / √2)) • (quaternionOfCoords ξ (.inl (1, 2)) * imaginaryUnits 1)
        + quaternionOfCoords ξ (.inr 0) * imaginaryUnits 0 := by
  rw [quaternionicOrbitMap_firstRepBasePoint_apply]; simp only [infinitesimalAction_inl, infinitesimalAction_inr]; ext <;>
  simp [bifundamentalAction, doubletAction, quaternionOfCoords, firstRepBasePoint, InfinitesimalGaugeAlgebra.spComponent, complexMulMatrix, quaternionBasis, imaginaryUnits, imCoords, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
theorem quaternionicOrbitMap_firstRepBasePoint_inl_one_one (σ : ℝ) (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint σ) ξ (.inl (1, 1)) = (σ / √2) • (
      -(quaternionOfCoords ξ (.inl (0, 0)) * (imaginaryUnits 1 * imaginaryUnits 0) + quaternionOfCoords ξ (.inl (0, 1)) * (imaginaryUnits 1 * imaginaryUnits 1)
        + quaternionOfCoords ξ (.inl (0, 2)) * (imaginaryUnits 1 * imaginaryUnits 2)) - (2 : ℝ) • (quaternionOfCoords ξ (.inl (1, 0)) * imaginaryUnits 2)) := by
  rw [quaternionicOrbitMap_firstRepBasePoint_apply]; simp only [infinitesimalAction_inl, infinitesimalAction_inr]; ext <;>
  simp [bifundamentalAction, doubletAction, quaternionOfCoords, firstRepBasePoint, InfinitesimalGaugeAlgebra.spComponent, complexMulMatrix, quaternionBasis, imaginaryUnits, imCoords, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
theorem quaternionicOrbitMap_firstRepBasePoint_inl_one_two (σ : ℝ) (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint σ) ξ (.inl (1, 2)) = (σ / √2) • (
      -(quaternionOfCoords ξ (.inl (0, 0)) * (imaginaryUnits 2 * imaginaryUnits 0) + quaternionOfCoords ξ (.inl (0, 1)) * (imaginaryUnits 2 * imaginaryUnits 1)
        + quaternionOfCoords ξ (.inl (0, 2)) * (imaginaryUnits 2 * imaginaryUnits 2)) + (2 : ℝ) • (quaternionOfCoords ξ (.inl (1, 0)) * imaginaryUnits 1)) := by
  rw [quaternionicOrbitMap_firstRepBasePoint_apply]; simp only [infinitesimalAction_inl, infinitesimalAction_inr]; ext <;>
  simp [bifundamentalAction, doubletAction, quaternionOfCoords, firstRepBasePoint, InfinitesimalGaugeAlgebra.spComponent, complexMulMatrix, quaternionBasis, imaginaryUnits, imCoords, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
end

end FirstRepOrbitMapInjectivity
end MonopoleEquations
