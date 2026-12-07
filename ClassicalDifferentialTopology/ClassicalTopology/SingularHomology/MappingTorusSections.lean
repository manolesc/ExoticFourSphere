import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.TorusHomologyExteriorBasis
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.MappingTorusSemiconjugacy
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.MappingTorusMapSubIdKerCoker
import ClassicalDifferentialTopology.UnitriangularIntegerMatrix

noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace MappingTorusSections

open ClassicalDifferentialTopology.HomologyAndMappingTori (integralHomology integralSingularHomology mappingTorusRel)
open ClassicalDifferentialTopology.ClassicalTopology.LinearTorusMap (linearTorusMap linearTorusMap_apply)
open ClassicalDifferentialTopology.ClassicalTopology.TorusMonodromy (linearTorusMap_mul linearTorusMap_one linearTorusHomeomorph)
open MappingTorusIntegralExactSequence (IntModuleCat integerCoefficientModule homeomorphOrbitModel homologyIsoOrbitModel connectingHom mapSubIdLinearMap MapSubIdKer homologyToMapSubIdKer)
open TorusIntegralHomology (succHomeomorphProd succContinuousMapProd torusTopDegreeIso integralHomologyZeroIso prodAddCircleLinearEquiv)
open TorusHomologyBasis (fundamentalClass topHomologyEquivInt coordinateCircleBasis subtorusClass coordinateCircleEmbedding)
open LinearTorusMap (rectangularLinearTorusMap inclusionMatrix)
open CircleFirstHomology (circleFundamentalClass funFinOneHomeomorph)
open MappingTorusOpenCover (prodAddCircleHomeomorph mapOfSemiconj)
open ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy (integerCoefficients pathLoopHomologyClass)

attribute [local instance] TorusIntegralHomology.instModuleIntegralHomologyProd TorusIntegralHomology.free_integralHomology TorusIntegralHomology.finite_integralHomology

section

variable {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F)
variable {A : Type} [TopologicalSpace A] (a : C(A, F)) (ha : ∀ s, φ (a s) = a s)

def prodCircleMapOfFixed : C(A × AddCircle (1 : ℝ), ClassicalDifferentialTopology.HomologyAndMappingTori.TwistedProductQuotient φ) :=
  ((homeomorphOrbitModel φ).symm : C(ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace.TwistedProductQuotient φ, ClassicalDifferentialTopology.HomologyAndMappingTori.TwistedProductQuotient φ)).comp
    ((mapOfSemiconj (Homeomorph.refl A) φ a (fun s => (ha s).symm)).comp
      (prodAddCircleHomeomorph A : C(A × AddCircle (1 : ℝ), ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace.TwistedProductQuotient (Homeomorph.refl A))))

@[simp] lemma prodCircleMapOfFixed_apply_coe (s : A) (t : ℝ) :
    prodCircleMapOfFixed φ a ha (s, (t : AddCircle (1 : ℝ))) = Quot.mk (mappingTorusRel φ) (a s, t) := rfl

variable (x₀ : F) (hx : φ x₀ = x₀)

def basePoint : ClassicalDifferentialTopology.HomologyAndMappingTori.TwistedProductQuotient φ := Quot.mk (mappingTorusRel φ) (x₀, 0)

def baseLoop : Path (basePoint φ x₀) (basePoint φ x₀) where
  toFun t := Quot.mk (mappingTorusRel φ) (x₀, (t : ℝ))
  continuous_toFun := continuous_quot_mk.comp (by fun_prop)
  source' := rfl
  target' := by
    change Quot.mk (mappingTorusRel φ) (x₀, ((1 : unitInterval) : ℝ)) = Quot.mk _ (x₀, (0 : ℝ))
    rw [Set.Icc.coe_one, ClassicalDifferentialTopology.ClassicalTopology.TorusMonodromy.mappingTorus_mk_eq_mk_sub_one φ x₀ 1, hx, sub_self]

@[simp] lemma baseLoop_apply (t : unitInterval) : baseLoop φ x₀ hx t = Quot.mk (mappingTorusRel φ) (x₀, (t : ℝ)) := rfl

def baseCircle : C(AddCircle (1 : ℝ), ClassicalDifferentialTopology.HomologyAndMappingTori.TwistedProductQuotient φ) :=
  (prodCircleMapOfFixed φ (ContinuousMap.const (Fin 0 → AddCircle (1 : ℝ)) x₀) (fun _ => hx)).comp
    ((ContinuousMap.const (AddCircle (1 : ℝ)) (fun i => Fin.elim0 i : (Fin 0 → AddCircle (1 : ℝ)))).prodMk
      (ContinuousMap.id _))

@[simp] lemma baseCircle_apply_coe (t : ℝ) :
    baseCircle φ x₀ hx (t : AddCircle (1 : ℝ)) = Quot.mk (mappingTorusRel φ) (x₀, t) := rfl

def pointClass (x : F) : integralHomology F 0 :=
  ((integralSingularHomology 0).map (TopCat.ofHom (ContinuousMap.const (Fin 0 → AddCircle (1 : ℝ)) x))).hom (fundamentalClass 0)

end

section

def lowerUnitriangularMatrixInv : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, -1, 1, 0; 1, 0, 0, 1]

theorem lowerUnitriangularMatrixInv_mul_eq_one : lowerUnitriangularMatrixInv * ClassicalDifferentialTopology.FourByFourIntMatrices.lowerUnitriangularMatrix = 1 ∧ ClassicalDifferentialTopology.FourByFourIntMatrices.lowerUnitriangularMatrix * lowerUnitriangularMatrixInv = 1 := by decide

theorem lowerUnitriangularMatrixInv_sub_one_mulVec_eq_zero_iff (x : Fin 4 → ℤ) : (lowerUnitriangularMatrixInv - 1) *ᵥ x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  constructor
  · intro h
    have h2 := congrFun h 2; have h3 := congrFun h 3
    simp [lowerUnitriangularMatrixInv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.sub_apply, Matrix.one_apply] at h2 h3
    omega
  · rintro ⟨h0, h1⟩
    ext i; fin_cases i <;>
      simp [lowerUnitriangularMatrixInv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.sub_apply, Matrix.one_apply, h0, h1]

lemma lowerUnitriangularMatrixInv_mulVec_eq_self_iff (x : Fin 4 → ℤ) : lowerUnitriangularMatrixInv *ᵥ x = x ↔ x 0 = 0 ∧ x 1 = 0 := by
  rw [← lowerUnitriangularMatrixInv_sub_one_mulVec_eq_zero_iff, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

def unitriangularTorusHomeomorph : (Fin 4 → AddCircle (1 : ℝ)) ≃ₜ (Fin 4 → AddCircle (1 : ℝ)) :=
  linearTorusHomeomorph (Fin 4) lowerUnitriangularMatrixInv ClassicalDifferentialTopology.FourByFourIntMatrices.lowerUnitriangularMatrix ⟨lowerUnitriangularMatrixInv_mul_eq_one.2, lowerUnitriangularMatrixInv_mul_eq_one.1⟩

@[simp] theorem coe_unitriangularTorusHomeomorph : ⇑unitriangularTorusHomeomorph = linearTorusMap (Fin 4) lowerUnitriangularMatrixInv := rfl

variable (φ : (Fin 4 → AddCircle (1 : ℝ)) ≃ₜ (Fin 4 → AddCircle (1 : ℝ))) (hφ : ⇑φ = linearTorusMap (Fin 4) lowerUnitriangularMatrixInv)

include hφ in
theorem toContinuousMap_eq_linearTorusMap :
    (⟨φ, φ.continuous⟩ : C(Fin 4 → AddCircle (1 : ℝ), Fin 4 → AddCircle (1 : ℝ))) = linearTorusMap (Fin 4) lowerUnitriangularMatrixInv :=
  ContinuousMap.ext fun y => congrFun hφ y

def fixedCoord : Fin 2 → Fin 4 := ![2, 3]

lemma fixedCoord_injective : Function.Injective fixedCoord := by decide

include hφ in
theorem repr_map_eq_lowerUnitriangularMatrixInv_mulVec (y : integralHomology (Fin 4 → AddCircle (1 : ℝ)) 1) :
    ⇑((coordinateCircleBasis 4).repr (((integralSingularHomology 1).map (TopCat.ofHom ⟨φ, φ.continuous⟩)).hom y)) =
      lowerUnitriangularMatrixInv *ᵥ ⇑((coordinateCircleBasis 4).repr y) := by
  rw [toContinuousMap_eq_linearTorusMap φ hφ,
    ← LinearMap.toMatrix_mulVec_repr (coordinateCircleBasis 4) (coordinateCircleBasis 4)
      (((integralSingularHomology 1).map (TopCat.ofHom (linearTorusMap (Fin 4) lowerUnitriangularMatrixInv))).hom) y,
    TorusHomologyBasis.coordinateCircleBasis_toMatrix_linearTorusMap]

include hφ in
theorem mem_ker_mapSubIdLinearMap_one_iff (y : integralHomology (Fin 4 → AddCircle (1 : ℝ)) 1) :
    y ∈ LinearMap.ker (mapSubIdLinearMap φ 1) ↔ (coordinateCircleBasis 4).repr y 0 = 0 ∧ (coordinateCircleBasis 4).repr y 1 = 0 := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    ← (coordinateCircleBasis 4).repr.injective.eq_iff, ← DFunLike.coe_fn_eq, repr_map_eq_lowerUnitriangularMatrixInv_mulVec φ hφ, lowerUnitriangularMatrixInv_mulVec_eq_self_iff]

include hφ in
lemma coordinateCircleBasis_fixedCoord_mem_ker (i : Fin 2) : coordinateCircleBasis 4 (fixedCoord i) ∈ LinearMap.ker (mapSubIdLinearMap φ 1) := by
  rw [mem_ker_mapSubIdLinearMap_one_iff φ hφ, Module.Basis.repr_self]
  fin_cases i <;> simp [fixedCoord]

def fixedCircleClass (i : Fin 2) : MapSubIdKer φ 1 := ⟨coordinateCircleBasis 4 (fixedCoord i), coordinateCircleBasis_fixedCoord_mem_ker φ hφ i⟩

def mapSubIdKerOneBasis : Module.Basis (Fin 2) ℤ (MapSubIdKer φ 1) :=
  Module.Basis.mk (v := fixedCircleClass φ hφ)
    (LinearIndependent.of_comp (LinearMap.ker (mapSubIdLinearMap φ 1)).subtype
      ((coordinateCircleBasis 4).linearIndependent.comp fixedCoord fixedCoord_injective))
    (by
      rintro ⟨x, hx⟩ -
      have hx' := (mem_ker_mapSubIdLinearMap_one_iff φ hφ x).mp hx
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![(coordinateCircleBasis 4).repr x 2, (coordinateCircleBasis 4).repr x 3], Subtype.ext ?_⟩
      rw [AddSubmonoidClass.coe_finset_sum]
      refine (coordinateCircleBasis 4).ext_elem_iff.mpr fun j => ?_
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, fixedCircleClass, Submodule.coe_smul,
        map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
        smul_eq_mul]
      fin_cases j <;> simp [fixedCoord, hx'.1, hx'.2])

@[simp] theorem mapSubIdKerOneBasis_apply (i : Fin 2) :
    (mapSubIdKerOneBasis φ hφ i : integralHomology (Fin 4 → AddCircle (1 : ℝ)) 1) = coordinateCircleBasis 4 (fixedCoord i) := by
  rw [mapSubIdKerOneBasis, Module.Basis.coe_mk]; rfl

include hφ in
theorem ker_mapSubIdLinearMap_zero : LinearMap.ker (mapSubIdLinearMap φ 0) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  rw [toContinuousMap_eq_linearTorusMap φ hφ, TorusHomologyBasis.map_linearTorusMap_zero]
  rfl

theorem pointClass_zero_eq_subtorusClass (e : Fin 0 ↪ Fin 4) :
    pointClass (0 : Fin 4 → AddCircle (1 : ℝ)) = subtorusClass e := by
  have h : ContinuousMap.const (Fin 0 → AddCircle (1 : ℝ)) (0 : Fin 4 → AddCircle (1 : ℝ)) =
      rectangularLinearTorusMap (inclusionMatrix e) := by
    ext y i
    simp [LinearTorusMap.rectangularLinearTorusMap_apply]
  rw [pointClass, h]
  rfl

end

end MappingTorusSections

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
