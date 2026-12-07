import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
variable {S T U : Type w}

abbrev freeObject (S : Type w) : C := ∐ fun _ : S => R

def linearCombinationHom (T : Type w) : (T →₀ ℤ) →ₗ[ℤ] (R ⟶ freeObject R T) :=
  Finsupp.lift _ ℤ T fun t => Sigma.ι (fun _ : T => R) t

@[simp]
lemma linearCombinationHom_single (t : T) (k : ℤ) : linearCombinationHom R T (Finsupp.single t k) = k • Sigma.ι (fun _ : T => R) t := by
  simp [linearCombinationHom]

lemma linearCombinationHom_single_one (t : T) : linearCombinationHom R T (Finsupp.single t 1) = Sigma.ι (fun _ : T => R) t := by
  simp

def freeObjectMap (φ : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) : freeObject R S ⟶ freeObject R T :=
  Sigma.desc fun s => linearCombinationHom R T (φ (Finsupp.single s 1))

@[reassoc (attr := simp)]
lemma sigmaInclusion_freeObjectMap (φ : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) (s : S) :
    Sigma.ι (fun _ : S => R) s ≫ freeObjectMap R φ = linearCombinationHom R T (φ (Finsupp.single s 1)) :=
  Sigma.ι_desc _ _

@[reassoc (attr := simp)]
lemma linearCombinationHom_comp_freeObjectMap (c : S →₀ ℤ) (ψ : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) :
    linearCombinationHom R S c ≫ freeObjectMap R ψ = linearCombinationHom R T (ψ c) := by
  have h : (Preadditive.rightComp R (freeObjectMap R ψ)).comp (linearCombinationHom R S).toAddMonoidHom =
      (linearCombinationHom R T).toAddMonoidHom.comp ψ.toAddMonoidHom := by
    apply Finsupp.addHom_ext
    intro s k
    change linearCombinationHom R S (Finsupp.single s k) ≫ freeObjectMap R ψ = linearCombinationHom R T (ψ (Finsupp.single s k))
    rw [← Finsupp.smul_single_one s k, map_zsmul, map_zsmul, map_zsmul, linearCombinationHom_single_one,
      Preadditive.zsmul_comp, sigmaInclusion_freeObjectMap]
  exact DFunLike.congr_fun h c

lemma freeObjectMap_comp (φ : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) (ψ : (T →₀ ℤ) →ₗ[ℤ] (U →₀ ℤ)) :
    freeObjectMap R φ ≫ freeObjectMap R ψ = freeObjectMap R (ψ ∘ₗ φ) := by
  apply Sigma.hom_ext
  intro s
  rw [sigmaInclusion_freeObjectMap_assoc, linearCombinationHom_comp_freeObjectMap, sigmaInclusion_freeObjectMap, LinearMap.comp_apply]

@[simp]
lemma freeObjectMap_id : freeObjectMap R (LinearMap.id : (S →₀ ℤ) →ₗ[ℤ] (S →₀ ℤ)) = 𝟙 (freeObject R S) := by
  apply Sigma.hom_ext
  intro s
  rw [sigmaInclusion_freeObjectMap, LinearMap.id_apply, linearCombinationHom_single_one, Category.comp_id]

def freeMapAddHom (S T : Type w) : ((S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) →+ (freeObject R S ⟶ freeObject R T) where
  toFun := freeObjectMap R
  map_zero' := by
    apply Sigma.hom_ext; intro s; simp
  map_add' φ ψ := by
    apply Sigma.hom_ext; intro s; simp [Preadditive.comp_add]

@[simp] lemma freeMapAddHom_apply (φ : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) : freeMapAddHom R S T φ = freeObjectMap R φ := rfl

@[simp] lemma freeObjectMap_zero : freeObjectMap R (0 : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) = 0 :=
  (freeMapAddHom R S T).map_zero

lemma freeObjectMap_add (φ ψ : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) :
    freeObjectMap R (φ + ψ) = freeObjectMap R φ + freeObjectMap R ψ := (freeMapAddHom R S T).map_add φ ψ

lemma freeObjectMap_zsmul (k : ℤ) (φ : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) : freeObjectMap R (k • φ) = k • freeObjectMap R φ :=
  map_zsmul (freeMapAddHom R S T) k φ

lemma freeObjectMap_sum {ι : Type*} (s : Finset ι) (φ : ι → (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) :
    freeObjectMap R (∑ i ∈ s, φ i) = ∑ i ∈ s, freeObjectMap R (φ i) :=
  map_sum (freeMapAddHom R S T) φ s

lemma freeObjectMap_lmapDomain (f : S → T) :
    freeObjectMap R (Finsupp.lmapDomain ℤ ℤ f) = Sigma.map' f (fun _ => 𝟙 R) := by
  apply Sigma.hom_ext
  intro s
  rw [sigmaInclusion_freeObjectMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, linearCombinationHom_single_one,
    Sigma.ι_comp_map', Category.id_comp]

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
