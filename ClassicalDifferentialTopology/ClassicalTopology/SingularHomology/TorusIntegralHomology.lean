import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.FibrewiseMapHomologyId
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.MappingTorusIntegralExactSequence
import ClassicalDifferentialTopology.ClassicalTopology.MappingTorusMonodromy.LinearTorusMonodromy
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits ContinuousMap

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace TorusIntegralHomology

open ClassicalDifferentialTopology.HomologyAndMappingTori (integralHomology integralSingularHomology)
open ClassicalDifferentialTopology.ClassicalTopology.LinearTorusMap (linearTorusMap linearTorusMap_apply)
open ClassicalDifferentialTopology.ClassicalTopology.TorusMonodromy (linearTorusMap_mul linearTorusMap_one)
open MappingTorusIntegralExactSequence (IntModuleCat integerCoefficientModule)
open MappingTorusOpenCover (prodAddCircleHomeomorph)

theorem pathConnectedSpace_torus (n : ℕ) : PathConnectedSpace (Fin n → AddCircle (1 : ℝ)) :=
  ⟨⟨fun _ => 0⟩, fun x y => ⟨Path.pi fun i => PathConnectedSpace.somePath (x i) (y i)⟩⟩

attribute [local instance] pathConnectedSpace_torus

variable (n : ℕ)

def succHomeomorphProd : (Fin (n + 1) → AddCircle (1 : ℝ)) ≃ₜ (Fin n → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ) where
  toFun y := (fun i => y i.castSucc, y (Fin.last n))
  invFun q := Fin.snoc q.1 q.2
  left_inv y := Fin.snoc_init_self y
  right_inv q := Prod.ext (funext fun i => by simp) (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := Continuous.finSnoc continuous_fst continuous_snd

@[simp] lemma succHomeomorphProd_apply (y : Fin (n + 1) → AddCircle (1 : ℝ)) :
    succHomeomorphProd n y = (fun i => y i.castSucc, y (Fin.last n)) := rfl
@[simp] lemma succHomeomorphProd_symm_apply (q : (Fin n → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ)) :
    (succHomeomorphProd n).symm q = Fin.snoc q.1 q.2 := rfl

abbrev succContinuousMapProd : C((Fin (n + 1) → AddCircle (1 : ℝ)), (Fin n → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ)) :=
  succHomeomorphProd n

structure IsBlockDiagonalWithOneLast (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : Prop where
  apply_castSucc_last_eq_zero : ∀ i : Fin n, A i.castSucc (Fin.last n) = 0
  apply_last_castSucc_eq_zero : ∀ j : Fin n, A (Fin.last n) j.castSucc = 0
  apply_last_last_eq_one : A (Fin.last n) (Fin.last n) = 1

abbrev upperLeftBlock (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  A.submatrix Fin.castSucc Fin.castSucc

theorem succHomeomorphProd_linearTorusMap_of_isBlockDiagonalWithOneLast {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hA : IsBlockDiagonalWithOneLast n A)
    (y : Fin (n + 1) → AddCircle (1 : ℝ)) :
    succHomeomorphProd n (linearTorusMap (Fin (n + 1)) A y) = (linearTorusMap (Fin n) (upperLeftBlock n A) (succHomeomorphProd n y).1, (succHomeomorphProd n y).2) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · simp only [succHomeomorphProd_apply, linearTorusMap_apply, Fin.sum_univ_castSucc, hA.apply_castSucc_last_eq_zero, zero_smul, add_zero]
    rfl
  · simp only [succHomeomorphProd_apply, linearTorusMap_apply, Fin.sum_univ_castSucc, hA.apply_last_castSucc_eq_zero, hA.apply_last_last_eq_one, zero_smul,
      Finset.sum_const_zero, one_smul, zero_add]

theorem succContinuousMapProd_comp_linearTorusMap_of_isBlockDiagonalWithOneLast {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hA : IsBlockDiagonalWithOneLast n A) :
    (succContinuousMapProd n).comp (linearTorusMap (Fin (n + 1)) A) =
      ((linearTorusMap (Fin n) (upperLeftBlock n A)).prodMap (ContinuousMap.id _)).comp (succContinuousMapProd n) := by
  ext1 y; exact succHomeomorphProd_linearTorusMap_of_isBlockDiagonalWithOneLast n hA y

def translationFamily (i : Fin n) (c : ℤ) :
    C(AddCircle (1 : ℝ) × (Fin n → AddCircle (1 : ℝ)), (Fin n → AddCircle (1 : ℝ))) :=
  ⟨fun q => q.2 + Pi.single i (c • q.1), by
    refine continuous_snd.add ?_
    exact (continuous_single (A := fun _ : Fin n => AddCircle (1 : ℝ)) i).comp (continuous_fst.const_smul c)⟩

@[simp] lemma translationFamily_apply (i : Fin n) (c : ℤ) (τ : AddCircle (1 : ℝ)) (x : Fin n → AddCircle (1 : ℝ)) :
    translationFamily n i c (τ, x) = x + Pi.single i (c • τ) := rfl

lemma translationFamily_zero (i : Fin n) (c : ℤ) (x : Fin n → AddCircle (1 : ℝ)) :
    translationFamily n i c (0, x) = x := by
  simp

lemma linearTorusMap_transvection_apply (i : Fin n) (c : ℤ) (y : Fin (n + 1) → AddCircle (1 : ℝ)) (k : Fin (n + 1)) :
    linearTorusMap (Fin (n + 1)) (Matrix.transvection i.castSucc (Fin.last n) c) y k =
      y k + if k = i.castSucc then c • y (Fin.last n) else 0 := by
  have h1 := congrFun (linearTorusMap_one (Fin (n + 1)) y) k
  rw [linearTorusMap_apply] at h1
  rw [linearTorusMap_apply, Matrix.transvection]
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, h1, Matrix.single_apply]
  congr 1
  by_cases hk : k = i.castSucc
  · subst hk
    rw [if_pos rfl, Finset.sum_eq_single (Fin.last n)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (fun h => hk h.1.symm), zero_smul]

theorem succHomeomorphProd_linearTorusMap_transvection (i : Fin n) (c : ℤ) (y : Fin (n + 1) → AddCircle (1 : ℝ)) :
    succHomeomorphProd n (linearTorusMap (Fin (n + 1)) (Matrix.transvection i.castSucc (Fin.last n) c) y) =
      ((succHomeomorphProd n y).1 + Pi.single i (c • (succHomeomorphProd n y).2), (succHomeomorphProd n y).2) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · simp only [succHomeomorphProd_apply, linearTorusMap_transvection_apply, Pi.add_apply, Pi.single_apply, Fin.castSucc_inj]
  · simp only [succHomeomorphProd_apply, linearTorusMap_transvection_apply, if_neg (Fin.castSucc_lt_last i).ne', add_zero]

@[reducible] def instModuleIntegralHomologyProd (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (j k : ℕ) :
    Module ℤ (integralHomology X j × integralHomology Y k) := Prod.instModule

attribute [local instance] instModuleIntegralHomologyProd

section

variable {F F' : Type} [TopologicalSpace F] [TopologicalSpace F'] (f : C(F, F'))

variable (F) in
abbrev prodAddCircleIso (k : ℕ) : integralHomology (F × AddCircle (1 : ℝ)) (k + 1) ≅ integralHomology F (k + 1) ⊞ integralHomology F k :=
  MappingTorusExactSequence.singularHomologyProdAddCircleIso F IntModuleCat integerCoefficientModule (k + 1) k rfl

variable (F) in
def prodAddCircleLinearEquiv (k : ℕ) : integralHomology (F × AddCircle (1 : ℝ)) (k + 1) ≃ₗ[ℤ] integralHomology F (k + 1) × integralHomology F k :=
  (prodAddCircleIso F k ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv

lemma prodAddCircleLinearEquiv_apply (k : ℕ) (y : integralHomology (F × AddCircle (1 : ℝ)) (k + 1)) :
    prodAddCircleLinearEquiv F k y = (ModuleCat.biprodIsoProd _ _).hom ((prodAddCircleIso F k).hom y) := rfl

end

def torusSuccIso (k : ℕ) :
    integralHomology (Fin (n + 1) → AddCircle (1 : ℝ)) (k + 1) ≅
      integralHomology (Fin n → AddCircle (1 : ℝ)) (k + 1) ⊞ integralHomology (Fin n → AddCircle (1 : ℝ)) k :=
  singularHomologyIsoOfHomeomorph IntModuleCat integerCoefficientModule (succHomeomorphProd n) (k + 1) ≪≫ prodAddCircleIso (Fin n → AddCircle (1 : ℝ)) k

lemma torusSuccIso_hom (k : ℕ) : (torusSuccIso n k).hom =
    (integralSingularHomology (k + 1)).map (TopCat.ofHom (succContinuousMapProd n)) ≫ (prodAddCircleIso (Fin n → AddCircle (1 : ℝ)) k).hom := rfl

theorem torusSuccIso_naturality {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hA : IsBlockDiagonalWithOneLast n A) (k : ℕ) :
    (integralSingularHomology (k + 1)).map (TopCat.ofHom (linearTorusMap (Fin (n + 1)) A)) ≫ (torusSuccIso n k).hom =
      (torusSuccIso n k).hom ≫
        biprod.map ((integralSingularHomology (k + 1)).map (TopCat.ofHom (linearTorusMap (Fin n) (upperLeftBlock n A))))
          ((integralSingularHomology k).map (TopCat.ofHom (linearTorusMap (Fin n) (upperLeftBlock n A)))) := by
  rw [torusSuccIso_hom]
  change singularHomologyMap IntModuleCat integerCoefficientModule _ (k + 1) ≫ singularHomologyMap IntModuleCat integerCoefficientModule _ (k + 1) ≫ _ = (singularHomologyMap IntModuleCat integerCoefficientModule _ (k + 1) ≫ _) ≫ _
  rw [← singularHomologyMap_comp_assoc, ← TopCat.ofHom_comp, succContinuousMapProd_comp_linearTorusMap_of_isBlockDiagonalWithOneLast n hA, TopCat.ofHom_comp,
    singularHomologyMap_comp_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (MappingTorusExactSequence.singularHomologyProdAddCircleIso_naturality (linearTorusMap (Fin n) (upperLeftBlock n A)) IntModuleCat integerCoefficientModule (k + 1) k rfl)

def integralHomologyZeroIso : integralHomology (Fin n → AddCircle (1 : ℝ)) 0 ≅ ModuleCat.of ℤ ℤ :=
  singularHomologyZeroIsoOfPathConnected IntModuleCat integerCoefficientModule (TopCat.of (Fin n → AddCircle (1 : ℝ)))

theorem isZero_integralHomology_of_lt : ∀ {n k : ℕ}, n < k → IsZero (integralHomology (Fin n → AddCircle (1 : ℝ)) k)
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, k + 1, _ => isZero_singularHomology_of_contractibleSpace IntModuleCat integerCoefficientModule (Fin 0 → AddCircle (1 : ℝ)) (Nat.succ_ne_zero k)
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h =>
    ((biprod_isZero_iff _ _).mpr ⟨isZero_integralHomology_of_lt (Nat.lt_of_succ_lt h), isZero_integralHomology_of_lt (Nat.lt_of_succ_lt_succ h)⟩).of_iso
      (torusSuccIso n k)

theorem free_finite_finrank_integralHomology : ∀ n k : ℕ,
    Module.Free ℤ (integralHomology (Fin n → AddCircle (1 : ℝ)) k) ∧ Module.Finite ℤ (integralHomology (Fin n → AddCircle (1 : ℝ)) k) ∧
      Module.finrank ℤ (integralHomology (Fin n → AddCircle (1 : ℝ)) k) = n.choose k
  | n, 0 => by
    let e := (integralHomologyZeroIso n).toLinearEquiv
    exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm,
      by rw [e.finrank_eq, Module.finrank_self, Nat.choose_zero_right]⟩
  | 0, k + 1 => by
    haveI : Subsingleton (integralHomology (Fin 0 → AddCircle (1 : ℝ)) (k + 1)) :=
      ModuleCat.subsingleton_of_isZero (isZero_integralHomology_of_lt (Nat.succ_pos k))
    exact ⟨inferInstance, inferInstance, by rw [Module.finrank_zero_of_subsingleton, Nat.choose_zero_succ]⟩
  | n + 1, k + 1 => by
    obtain ⟨hf₁, hfin₁, hr₁⟩ := free_finite_finrank_integralHomology n (k + 1)
    obtain ⟨hf₀, hfin₀, hr₀⟩ := free_finite_finrank_integralHomology n k
    haveI := hf₁; haveI := hfin₁; haveI := hf₀; haveI := hfin₀
    let e : integralHomology (Fin (n + 1) → AddCircle (1 : ℝ)) (k + 1) ≃ₗ[ℤ]
        integralHomology (Fin n → AddCircle (1 : ℝ)) (k + 1) × integralHomology (Fin n → AddCircle (1 : ℝ)) k :=
      (torusSuccIso n k ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv
    exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm,
      by rw [e.finrank_eq, Module.finrank_prod, hr₁, hr₀, Nat.choose_succ_succ', add_comm]⟩

theorem free_integralHomology (n k : ℕ) : Module.Free ℤ (integralHomology (Fin n → AddCircle (1 : ℝ)) k) :=
  (free_finite_finrank_integralHomology n k).1
theorem finite_integralHomology (n k : ℕ) : Module.Finite ℤ (integralHomology (Fin n → AddCircle (1 : ℝ)) k) :=
  (free_finite_finrank_integralHomology n k).2.1
theorem finrank_integralHomology (n k : ℕ) : Module.finrank ℤ (integralHomology (Fin n → AddCircle (1 : ℝ)) k) = n.choose k :=
  (free_finite_finrank_integralHomology n k).2.2

theorem finrank_integralHomology_self (n : ℕ) : Module.finrank ℤ (integralHomology (Fin n → AddCircle (1 : ℝ)) n) = 1 := by
  rw [finrank_integralHomology, Nat.choose_self]

def torusTopDegreeIso : integralHomology (Fin (n + 1) → AddCircle (1 : ℝ)) (n + 1) ≅ integralHomology (Fin n → AddCircle (1 : ℝ)) n :=
  torusSuccIso n n ≪≫ (isoZeroBiprod (isZero_integralHomology_of_lt (Nat.lt_succ_self n))).symm

lemma torusTopDegreeIso_hom : (torusTopDegreeIso n).hom = (torusSuccIso n n).hom ≫ biprod.snd := rfl

theorem torusTopDegreeIso_naturality {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hA : IsBlockDiagonalWithOneLast n A) :
    (integralSingularHomology (n + 1)).map (TopCat.ofHom (linearTorusMap (Fin (n + 1)) A)) ≫ (torusTopDegreeIso n).hom =
      (torusTopDegreeIso n).hom ≫ (integralSingularHomology n).map (TopCat.ofHom (linearTorusMap (Fin n) (upperLeftBlock n A))) := by
  rw [torusTopDegreeIso_hom, ← Category.assoc, torusSuccIso_naturality n hA n, Category.assoc, Category.assoc,
    biprod.map_snd]

theorem map_linearTorusMap_transvection_eq_id (i : Fin n) (c : ℤ) :
    (integralSingularHomology (n + 1)).map (TopCat.ofHom (linearTorusMap (Fin (n + 1)) (Matrix.transvection i.castSucc (Fin.last n) c))) =
      𝟙 (integralHomology (Fin (n + 1) → AddCircle (1 : ℝ)) (n + 1)) := by
  have e : TopCat.ofHom (linearTorusMap (Fin (n + 1)) (Matrix.transvection i.castSucc (Fin.last n) c)) =
      (TopCat.isoOfHomeo (succHomeomorphProd n)).hom ≫ TopCat.ofHom (MappingTorusExactSequence.shear (translationFamily n i c)) ≫
        (TopCat.isoOfHomeo (succHomeomorphProd n)).inv := by
    apply TopCat.ext; intro y
    change _ = (succHomeomorphProd n).symm (MappingTorusExactSequence.shear (translationFamily n i c) (succHomeomorphProd n y))
    rw [eq_comm, Homeomorph.symm_apply_eq]
    exact (succHomeomorphProd_linearTorusMap_transvection n i c y).symm
  change singularHomologyMap IntModuleCat integerCoefficientModule _ (n + 1) = _
  rw [e, singularHomologyMap_comp, singularHomologyMap_comp, MappingTorusExactSequence.singularHomologyMap_shear_eq_id _ (translationFamily_zero n i c) IntModuleCat integerCoefficientModule (n + 1) n rfl
    (isZero_integralHomology_of_lt (Nat.lt_succ_self n)), Category.id_comp, ← singularHomologyMap_comp, Iso.hom_inv_id, singularHomologyMap_id]

end TorusIntegralHomology

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
