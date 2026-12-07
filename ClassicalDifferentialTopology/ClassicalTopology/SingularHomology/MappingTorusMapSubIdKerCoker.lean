import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.MappingTorusIntegralExactSequence
import Mathlib.Algebra.Exact
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.PID

noncomputable section

open CategoryTheory

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace MappingTorusIntegralExactSequence

open ClassicalDifferentialTopology.HomologyAndMappingTori (integralHomology integralSingularHomology mappingTorusRel)

variable {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F)

abbrev mapSubIdLinearMap (k : ℕ) := ((integralSingularHomology k).map (TopCat.ofHom ⟨φ, φ.continuous⟩)).hom - LinearMap.id

abbrev fibreInclusionLinearMap (k : ℕ) := ((integralSingularHomology k).map (TopCat.ofHom (fibreInclusion φ))).hom

abbrev MapSubIdCoker (k : ℕ) : Type := integralHomology F k ⧸ LinearMap.range (mapSubIdLinearMap φ k)

abbrev MapSubIdKer (k : ℕ) : Type := ↥(LinearMap.ker (mapSubIdLinearMap φ k))

instance instModuleMapSubIdCoker (k : ℕ) : Module ℤ (MapSubIdCoker φ k) := Submodule.Quotient.module _
instance instModuleMapSubIdKer (k : ℕ) : Module ℤ (MapSubIdKer φ k) := (LinearMap.ker (mapSubIdLinearMap φ k)).module

def mapSubIdCokerToHomology (n : ℕ) : MapSubIdCoker φ n →ₗ[ℤ] integralHomology (ClassicalDifferentialTopology.HomologyAndMappingTori.TwistedProductQuotient φ) n :=
  (LinearMap.range (mapSubIdLinearMap φ n)).liftQ (fibreInclusionLinearMap φ n) (range_map_sub_id_eq_ker_map_fibreInclusion φ n).le

@[simp] lemma mapSubIdCokerToHomology_mk (n : ℕ) (x : integralHomology F n) :
    mapSubIdCokerToHomology φ n (Submodule.Quotient.mk x) = fibreInclusionLinearMap φ n x := rfl

def homologyToMapSubIdKer (n m : ℕ) (h : m + 1 = n) : integralHomology (ClassicalDifferentialTopology.HomologyAndMappingTori.TwistedProductQuotient φ) n →ₗ[ℤ] MapSubIdKer φ m :=
  LinearMap.codRestrict _ (connectingHom φ n m h).hom fun y =>
    (range_connectingHom_eq_ker_map_sub_id φ n m h).le (LinearMap.mem_range_self _ y)

@[simp] lemma homologyToMapSubIdKer_apply_coe (n m : ℕ) (h : m + 1 = n) (y : integralHomology (ClassicalDifferentialTopology.HomologyAndMappingTori.TwistedProductQuotient φ) n) :
    (homologyToMapSubIdKer φ n m h y : integralHomology F m) = (connectingHom φ n m h).hom y := rfl

end MappingTorusIntegralExactSequence

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
