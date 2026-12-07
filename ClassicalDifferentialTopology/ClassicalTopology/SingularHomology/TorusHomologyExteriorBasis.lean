import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.TorusTopHomologyDegree
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace TorusHomologyBasis

open ClassicalDifferentialTopology.HomologyAndMappingTori (integralHomology integralSingularHomology)
open ClassicalDifferentialTopology.ClassicalTopology.LinearTorusMap (linearTorusMap linearTorusMap_apply)
open ClassicalDifferentialTopology.ClassicalTopology.TorusMonodromy (linearTorusMap_mul linearTorusMap_one)
open TorusIntegralHomology (torusTopDegreeIso integralHomologyZeroIso finrank_integralHomology_self free_integralHomology finite_integralHomology finrank_integralHomology)
open LinearTorusMap (rectangularLinearTorusMap inclusionMatrix projectionMatrix)
open TorusTopHomologyDegree (topHomologyDegree)
open CircleFirstHomology (IntModuleCategory funFinOneHomeomorph circleFundamentalClass firstHomologyLinearEquivInt)
open ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy (integerCoefficients)

attribute [local instance] TorusIntegralHomology.free_integralHomology TorusIntegralHomology.finite_integralHomology

noncomputable def topHomologyEquivInt : (k : ℕ) → (integralHomology (Fin k → AddCircle (1 : ℝ)) k ≃ₗ[ℤ] ℤ)
  | 0 => (integralHomologyZeroIso 0).toLinearEquiv
  | 1 => (singularHomologyIsoOfHomeomorph IntModuleCategory integerCoefficients funFinOneHomeomorph 1).toLinearEquiv.trans firstHomologyLinearEquivInt
  | k + 2 => (torusTopDegreeIso (k + 1)).toLinearEquiv.trans (topHomologyEquivInt (k + 1))

def fundamentalClass (k : ℕ) : integralHomology (Fin k → AddCircle (1 : ℝ)) k := (topHomologyEquivInt k).symm 1

@[simp] theorem topHomologyEquivInt_fundamentalClass (k : ℕ) : topHomologyEquivInt k (fundamentalClass k) = 1 :=
  (topHomologyEquivInt k).apply_symm_apply 1

theorem fundamentalClass_zero : fundamentalClass 0 = (integralHomologyZeroIso 0).inv.hom 1 := rfl

theorem topHomologyEquivInt_add_two (k : ℕ) (y : integralHomology (Fin (k + 2) → AddCircle (1 : ℝ)) (k + 2)) :
    topHomologyEquivInt (k + 2) y = topHomologyEquivInt (k + 1) ((torusTopDegreeIso (k + 1)).hom.hom y) := rfl

theorem topHomologyEquivInt_map_linearTorusMap (k : ℕ) (C : Matrix (Fin k) (Fin k) ℤ)
    (y : integralHomology (Fin k → AddCircle (1 : ℝ)) k) :
    topHomologyEquivInt k (((integralSingularHomology k).map (TopCat.ofHom (linearTorusMap (Fin k) C))).hom y) = C.det * topHomologyEquivInt k y := by
  rw [TorusTopHomologyDegree.map_linearTorusMap_topHomology_eq_det_smul, map_zsmul, smul_eq_mul]

section

variable {n k : ℕ}

def subtorusClass (e : Fin k ↪ Fin n) : integralHomology (Fin n → AddCircle (1 : ℝ)) k :=
  ((integralSingularHomology k).map (TopCat.ofHom (rectangularLinearTorusMap (inclusionMatrix e)))).hom (fundamentalClass k)

def subtorusCoefficient (e : Fin k ↪ Fin n) : integralHomology (Fin n → AddCircle (1 : ℝ)) k →ₗ[ℤ] ℤ :=
  (topHomologyEquivInt k).toLinearMap ∘ₗ ((integralSingularHomology k).map (TopCat.ofHom (rectangularLinearTorusMap (projectionMatrix e)))).hom

theorem subtorusCoefficient_map_linearTorusMap_subtorusClass (e' e : Fin k ↪ Fin n) (B : Matrix (Fin n) (Fin n) ℤ) :
    subtorusCoefficient e' (((integralSingularHomology k).map (TopCat.ofHom (linearTorusMap (Fin n) B))).hom (subtorusClass e)) =
      (B.submatrix e' e).det := by
  have hmaps : (rectangularLinearTorusMap (projectionMatrix e')).comp ((linearTorusMap (Fin n) B).comp (rectangularLinearTorusMap (inclusionMatrix e))) =
      linearTorusMap (Fin k) (B.submatrix e' e) := by
    rw [← LinearTorusMap.linearTorusMap_eq_linearTorusMap_of_square (B.submatrix e' e), ← LinearTorusMap.projectionMatrix_mul_mul_inclusionMatrix,
      LinearTorusMap.linearTorusMap_mul_comp, LinearTorusMap.linearTorusMap_mul_comp]
    rfl
  have H : (integralSingularHomology k).map (TopCat.ofHom (rectangularLinearTorusMap (inclusionMatrix e))) ≫
      (integralSingularHomology k).map (TopCat.ofHom (linearTorusMap (Fin n) B)) ≫ (integralSingularHomology k).map (TopCat.ofHom (rectangularLinearTorusMap (projectionMatrix e'))) =
      (integralSingularHomology k).map (TopCat.ofHom (linearTorusMap (Fin k) (B.submatrix e' e))) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← hmaps]
    rfl
  have H' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom H) (fundamentalClass k)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at H'
  unfold subtorusCoefficient subtorusClass
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, H', topHomologyEquivInt_map_linearTorusMap, topHomologyEquivInt_fundamentalClass,
    mul_one]

theorem subtorusCoefficient_subtorusClass (e' e : Fin k ↪ Fin n) :
    subtorusCoefficient e' (subtorusClass e) = ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix e' e).det := by
  have h := subtorusCoefficient_map_linearTorusMap_subtorusClass e' e 1
  have h1 : linearTorusMap (Fin n) (1 : Matrix (Fin n) (Fin n) ℤ) = ContinuousMap.id _ := by
    ext y i; rw [linearTorusMap_one]; rfl
  rw [h1, show TopCat.ofHom (ContinuousMap.id (Fin n → AddCircle (1 : ℝ)))
      = 𝟙 (TopCat.of (Fin n → AddCircle (1 : ℝ))) from rfl,
    CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply] at h
  exact h

theorem det_one_submatrix_of_strictMono {e e' : Fin k → Fin n} (he : StrictMono e) (he' : StrictMono e') :
    ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix e' e).det = if e' = e then 1 else 0 := by
  classical
  by_cases h : e' = e
  · subst h
    rw [if_pos rfl, submatrix_one _ he.injective, det_one]
  rw [if_neg h]
  have hsub : ¬ (Finset.univ.image e' ⊆ Finset.univ.image e) := by
    intro hle
    have heq : Finset.univ.image e' = Finset.univ.image e :=
      Finset.eq_of_subset_of_card_le hle (by
        rw [Finset.card_image_of_injective _ he.injective, Finset.card_image_of_injective _ he'.injective])
    have hrange : Set.range e' = Set.range e := by
      have := congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) heq
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using this
    exact h ((he'.range_inj he).mp hrange)
  obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp hsub
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
  refine det_eq_zero_of_row_eq_zero a fun b => ?_
  rw [submatrix_apply, Matrix.one_apply_ne]
  intro hab
  exact hx' (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hab.symm⟩)

theorem subtorusCoefficient_subtorusClass_self (S : Fin k ↪o Fin n) :
    subtorusCoefficient S.toEmbedding (subtorusClass S.toEmbedding) = 1 := by
  rw [subtorusCoefficient_subtorusClass, det_one_submatrix_of_strictMono (e := S.toEmbedding) (e' := S.toEmbedding)
    S.strictMono S.strictMono, if_pos rfl]

theorem subtorusCoefficient_subtorusClass_of_ne {S S' : Fin k ↪o Fin n} (h : S' ≠ S) :
    subtorusCoefficient S'.toEmbedding (subtorusClass S.toEmbedding) = 0 := by
  rw [subtorusCoefficient_subtorusClass, det_one_submatrix_of_strictMono (e := S.toEmbedding) (e' := S'.toEmbedding)
    S.strictMono S'.strictMono, if_neg]
  intro h'
  exact h (DFunLike.coe_injective (F := Fin k ↪o Fin n) h')

end

section

variable {n k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (S : ι → (Fin k ↪o Fin n)) (hS : Function.Injective S) (hcard : Fintype.card ι = n.choose k)

def subtorusCoefficients : integralHomology (Fin n → AddCircle (1 : ℝ)) k →ₗ[ℤ] (ι → ℤ) :=
  LinearMap.pi fun i => subtorusCoefficient (S i).toEmbedding

omit [Fintype ι] in
include hS in
theorem subtorusCoefficients_subtorusClass (i j : ι) :
    subtorusCoefficients S (subtorusClass (S j).toEmbedding) i = if i = j then 1 else 0 := by
  rw [subtorusCoefficients, LinearMap.pi_apply]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    exact subtorusCoefficient_subtorusClass_self _
  · rw [if_neg h]
    exact subtorusCoefficient_subtorusClass_of_ne fun h' => h (hS h')

include hS hcard in
theorem subtorusCoefficients_bijective : Function.Bijective (subtorusCoefficients S) := by
  classical
  let X : (ι → ℤ) →ₗ[ℤ] integralHomology (Fin n → AddCircle (1 : ℝ)) k :=
    Fintype.linearCombination ℤ fun j => subtorusClass (S j).toEmbedding
  have hPX : subtorusCoefficients S ∘ₗ X = LinearMap.id := by
    apply LinearMap.pi_ext'
    intro j
    apply LinearMap.ext_ring
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.coe_single, Fintype.linearCombination_apply_single, (subtorusCoefficients S).map_smul]
    funext i
    simp [subtorusCoefficients_subtorusClass S hS, Pi.single_apply]
  have hRI : Function.RightInverse X (subtorusCoefficients S) := fun c => LinearMap.congr_fun hPX c
  have hsurj : Function.Surjective (subtorusCoefficients S) := hRI.surjective
  let b := Module.Free.chooseBasis ℤ (integralHomology (Fin n → AddCircle (1 : ℝ)) k)
  let eι : Module.Free.ChooseBasisIndex ℤ (integralHomology (Fin n → AddCircle (1 : ℝ)) k) ≃ ι :=
    Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, finrank_integralHomology, hcard])
  let E : integralHomology (Fin n → AddCircle (1 : ℝ)) k ≃ₗ[ℤ] (ι → ℤ) := (b.reindex eι).equivFun
  have hinj : Function.Injective (subtorusCoefficients S ∘ₗ E.symm.toLinearMap) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (hsurj.comp E.symm.surjective)
  refine ⟨fun x y hxy => ?_, hsurj⟩
  have h := @hinj (E x) (E y) (by simpa using hxy)
  exact E.injective h

def exteriorBasis : Module.Basis ι ℤ (integralHomology (Fin n → AddCircle (1 : ℝ)) k) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective (subtorusCoefficients S) (subtorusCoefficients_bijective S hS hcard))

@[simp] theorem exteriorBasis_apply (i : ι) :
    exteriorBasis S hS hcard i = subtorusClass (S i).toEmbedding := by
  rw [exteriorBasis, congrFun (Module.Basis.coe_ofEquivFun _) i, LinearEquiv.symm_apply_eq,
    LinearEquiv.ofBijective_apply]
  funext j
  rw [subtorusCoefficients_subtorusClass S hS, Pi.single_apply]

@[simp] theorem exteriorBasis_repr (y : integralHomology (Fin n → AddCircle (1 : ℝ)) k) (i : ι) :
    (exteriorBasis S hS hcard).repr y i = subtorusCoefficient (S i).toEmbedding y := by
  rw [exteriorBasis, Module.Basis.ofEquivFun_repr_apply, LinearEquiv.ofBijective_apply, subtorusCoefficients,
    LinearMap.pi_apply]

theorem exteriorBasis_toMatrix_linearTorusMap (B : Matrix (Fin n) (Fin n) ℤ) :
    LinearMap.toMatrix (exteriorBasis S hS hcard) (exteriorBasis S hS hcard)
        ((integralSingularHomology k).map (TopCat.ofHom (linearTorusMap (Fin n) B))).hom =
      Matrix.of fun i j => (B.submatrix (S i) (S j)).det := by
  ext i j
  rw [LinearMap.toMatrix_apply, exteriorBasis_apply, exteriorBasis_repr, Matrix.of_apply,
    subtorusCoefficient_map_linearTorusMap_subtorusClass]
  rfl

end

section

variable {n k N : ℕ} (sub : Fin N → Fin k → Fin n) (hmono : ∀ i, StrictMono (sub i))
  (hinj : Function.Injective sub) (hN : N = n.choose k)

def strictMonoOrderEmbedding (i : Fin N) : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono (sub i) (hmono i)

@[simp] theorem coe_strictMonoOrderEmbedding (i : Fin N) : ⇑(strictMonoOrderEmbedding sub hmono i) = sub i := rfl

end

section

variable (n : ℕ)

def coordinateCircleEmbedding (i : Fin n) : Fin 1 ↪o Fin n := OrderEmbedding.ofStrictMono (fun _ => i) (fun a b h => by
  exact absurd h (by omega))

theorem coordinateCircleEmbedding_injective : Function.Injective (coordinateCircleEmbedding n) :=
  fun _ _ h => congrArg (fun f : Fin 1 ↪o Fin n => f 0) h

def coordinateCircleBasis : Module.Basis (Fin n) ℤ (integralHomology (Fin n → AddCircle (1 : ℝ)) 1) :=
  exteriorBasis (coordinateCircleEmbedding n) (coordinateCircleEmbedding_injective n) (by simp)

theorem coordinateCircleBasis_toMatrix_linearTorusMap (B : Matrix (Fin n) (Fin n) ℤ) :
    LinearMap.toMatrix (coordinateCircleBasis n) (coordinateCircleBasis n)
        ((integralSingularHomology 1).map (TopCat.ofHom (linearTorusMap (Fin n) B))).hom = B := by
  rw [coordinateCircleBasis, exteriorBasis_toMatrix_linearTorusMap]
  ext i j
  rw [Matrix.of_apply, Matrix.det_fin_one]
  rfl

theorem map_linearTorusMap_zero (B : Matrix (Fin n) (Fin n) ℤ) :
    (integralSingularHomology 0).map (TopCat.ofHom (linearTorusMap (Fin n) B)) = 𝟙 (integralHomology (Fin n → AddCircle (1 : ℝ)) 0) := by
  let S : Fin 1 → (Fin 0 ↪o Fin n) := fun _ => OrderEmbedding.ofIsEmpty
  have hS : Function.Injective S := fun a b _ => Subsingleton.elim a b
  have hcard : Fintype.card (Fin 1) = n.choose 0 := by simp
  have hmat := exteriorBasis_toMatrix_linearTorusMap S hS hcard B
  have hone : LinearMap.toMatrix (exteriorBasis S hS hcard) (exteriorBasis S hS hcard)
      ((integralSingularHomology 0).map (TopCat.ofHom (linearTorusMap (Fin n) B))).hom = 1 := by
    rw [hmat]
    ext i j
    rw [Matrix.of_apply, Matrix.det_isEmpty, Subsingleton.elim i j, Matrix.one_apply_eq]
  have hid : ((integralSingularHomology 0).map (TopCat.ofHom (linearTorusMap (Fin n) B))).hom = LinearMap.id :=
    (LinearMap.toMatrix (exteriorBasis S hS hcard) (exteriorBasis S hS hcard)).injective
      (by rw [hone, LinearMap.toMatrix_id])
  exact ModuleCat.hom_ext (by rw [ModuleCat.hom_id]; exact hid)

end

end TorusHomologyBasis

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
