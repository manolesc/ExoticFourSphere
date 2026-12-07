import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.MappingTorusExactSequence
import ClassicalDifferentialTopology.ClassicalTopology.CoveringSpace.MappingTorusQuotient
import ClassicalDifferentialTopology.HomologyAndMappingTori.IntegralHomology
import ClassicalDifferentialTopology.HomologyAndMappingTori.MappingTorus
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace MappingTorusIntegralExactSequence

open ClassicalDifferentialTopology.HomologyAndMappingTori (integralHomology integralSingularHomology mappingTorusRel)

variable {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F)

abbrev IntModuleCat : Type 1 := ModuleCat.{0} ℤ

abbrev integerCoefficientModule : IntModuleCat := ModuleCat.of ℤ ℤ

def homeomorphOrbitModel : ClassicalDifferentialTopology.HomologyAndMappingTori.TwistedProductQuotient φ ≃ₜ ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace.TwistedProductQuotient φ :=
  ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace.TwistedProductQuotient.quotHomeomorph φ

@[simp] lemma homeomorphOrbitModel_mk (p : F × ℝ) :
    homeomorphOrbitModel φ (Quot.mk (mappingTorusRel φ) p) =
      ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace.TwistedProductQuotient.mk φ (ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace.toCover φ p) := rfl

def fibreInclusion : C(F, ClassicalDifferentialTopology.HomologyAndMappingTori.TwistedProductQuotient φ) where
  toFun x := Quot.mk (mappingTorusRel φ) (x, 0)
  continuous_toFun := continuous_quot_mk.comp (Continuous.prodMk_left (0 : ℝ))

@[simp] lemma fibreInclusion_apply (x : F) : fibreInclusion φ x = Quot.mk (mappingTorusRel φ) (x, 0) := rfl

lemma homeomorphOrbitModel_comp_fibreInclusion :
    (homeomorphOrbitModel φ : C(ClassicalDifferentialTopology.HomologyAndMappingTori.TwistedProductQuotient φ, _)).comp (fibreInclusion φ) =
      ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace.fibreInclusion φ 0 := rfl

abbrev fibreHomologyMap (k : ℕ) : integralHomology F k ⟶ integralHomology F k := (integralSingularHomology k).map (TopCat.ofHom ⟨φ, φ.continuous⟩)

abbrev fibreHomologyMapSubOne (k : ℕ) : integralHomology F k ⟶ integralHomology F k := fibreHomologyMap φ k - 𝟙 (integralHomology F k)

abbrev fibreInclusionHomologyMap (k : ℕ) : integralHomology F k ⟶ integralHomology (ClassicalDifferentialTopology.HomologyAndMappingTori.TwistedProductQuotient φ) k :=
  (integralSingularHomology k).map (TopCat.ofHom (fibreInclusion φ))

def homologyIsoOrbitModel (k : ℕ) :
    integralHomology (ClassicalDifferentialTopology.HomologyAndMappingTori.TwistedProductQuotient φ) k ≅ integralHomology (ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace.TwistedProductQuotient φ) k :=
  singularHomologyIsoOfHomeomorph IntModuleCat integerCoefficientModule (homeomorphOrbitModel φ) k

def connectingHom (n m : ℕ) (h : m + 1 = n) : integralHomology (ClassicalDifferentialTopology.HomologyAndMappingTori.TwistedProductQuotient φ) n ⟶ integralHomology F m :=
  (homologyIsoOrbitModel φ n).hom ≫ MappingTorusExactSequence.connectingHom φ IntModuleCat integerCoefficientModule n m h

lemma fibreHomologyMap_eq_monodromyHomologyMap (k : ℕ) : fibreHomologyMap φ k = MappingTorusExactSequence.monodromyHomologyMap φ IntModuleCat integerCoefficientModule k := rfl

lemma fibreInclusionHomologyMap_comp_homologyIsoOrbitModel_hom (k : ℕ) :
    fibreInclusionHomologyMap φ k ≫ (homologyIsoOrbitModel φ k).hom = MappingTorusExactSequence.fibreInclusionHomologyMap φ IntModuleCat integerCoefficientModule 0 k := by
  rw [homologyIsoOrbitModel, singularHomologyIsoOfHomeomorph_hom]
  change singularHomologyMap IntModuleCat integerCoefficientModule _ k ≫ singularHomologyMap IntModuleCat integerCoefficientModule _ k = _
  rw [← singularHomologyMap_comp]
  rfl

lemma fibreHomologyMapSubOne_hom (k : ℕ) :
    (fibreHomologyMapSubOne φ k).hom = ((integralSingularHomology k).map (TopCat.ofHom ⟨φ, φ.continuous⟩)).hom - LinearMap.id := by
  rw [ModuleCat.hom_sub, ModuleCat.hom_id]

lemma fibreHomologyMapSubOne_comp_fibreInclusionHomologyMap (k : ℕ) : fibreHomologyMapSubOne φ k ≫ fibreInclusionHomologyMap φ k = 0 := by
  rw [← cancel_mono (homologyIsoOrbitModel φ k).hom, Category.assoc, fibreInclusionHomologyMap_comp_homologyIsoOrbitModel_hom, zero_comp]
  exact MappingTorusExactSequence.monodromy_sub_id_comp_fibreInclusion_eq_zero φ IntModuleCat integerCoefficientModule 0 k

lemma connectingHom_comp_fibreHomologyMapSubOne (n m : ℕ) (h : m + 1 = n) : connectingHom φ n m h ≫ fibreHomologyMapSubOne φ m = 0 := by
  rw [connectingHom, Category.assoc]
  change _ ≫ MappingTorusExactSequence.connectingHom φ IntModuleCat integerCoefficientModule n m h ≫ (MappingTorusExactSequence.monodromyHomologyMap φ IntModuleCat integerCoefficientModule m - 𝟙 _) = 0
  rw [MappingTorusExactSequence.connectingHom_comp_monodromy_sub_id_eq_zero, comp_zero]

theorem exact_fibreHomologyMapSubOne_fibreInclusionHomologyMap (k : ℕ) :
    (ShortComplex.mk (fibreHomologyMapSubOne φ k) (fibreInclusionHomologyMap φ k) (fibreHomologyMapSubOne_comp_fibreInclusionHomologyMap φ k)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (MappingTorusExactSequence.exact_monodromy_sub_id_fibreInclusion φ IntModuleCat integerCoefficientModule 0 k)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (homologyIsoOrbitModel φ k).symm
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
    (by
      simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
      rw [← fibreInclusionHomologyMap_comp_homologyIsoOrbitModel_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id])

theorem exact_connectingHom_fibreHomologyMapSubOne (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk (connectingHom φ n m h) (fibreHomologyMapSubOne φ m) (connectingHom_comp_fibreHomologyMapSubOne φ n m h)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (MappingTorusExactSequence.exact_connectingHom_monodromy_sub_id φ IntModuleCat integerCoefficientModule n m h)
  exact ShortComplex.isoMk (homologyIsoOrbitModel φ n).symm (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, connectingHom, Iso.inv_hom_id_assoc])
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])

theorem range_map_sub_id_eq_ker_map_fibreInclusion (k : ℕ) :
    LinearMap.range (((integralSingularHomology k).map (TopCat.ofHom ⟨φ, φ.continuous⟩)).hom - LinearMap.id) =
      LinearMap.ker ((integralSingularHomology k).map (TopCat.ofHom (fibreInclusion φ))).hom := by
  rw [← fibreHomologyMapSubOne_hom]
  exact (exact_fibreHomologyMapSubOne_fibreInclusionHomologyMap φ k).moduleCat_range_eq_ker

theorem range_connectingHom_eq_ker_map_sub_id (n m : ℕ) (h : m + 1 = n) :
    LinearMap.range (connectingHom φ n m h).hom =
      LinearMap.ker (((integralSingularHomology m).map (TopCat.ofHom ⟨φ, φ.continuous⟩)).hom - LinearMap.id) := by
  rw [← fibreHomologyMapSubOne_hom]
  exact (exact_connectingHom_fibreHomologyMapSubOne φ n m h).moduleCat_range_eq_ker

end MappingTorusIntegralExactSequence

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
