import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.FreeObjectMap
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularChainComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.Homotopy

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex

variable {X Y Z : TopCat.{w}}

namespace SingularSimplex

abbrev Simplex.hom {n : ℕ} (σ : Simplex X n) : SimplexCategory.toTop.{w}.obj ⦋n⦌ ⟶ X := σ.down

lemma Simplex.toContinuousMap_apply {n : ℕ} (σ : Simplex X n) (p : stdSimplex ℝ (Fin (n + 1))) :
    σ.toContinuousMap p = σ.hom (ULift.up p) := rfl

@[simp] lemma Simplex.hom_toSSet_map_app {n : ℕ} (g : X ⟶ Y) (σ : Simplex X n) :
    Simplex.hom ((TopCat.toSSet.map g).app (op ⦋n⦌) σ) = σ.hom ≫ g := rfl

lemma Simplex.hom_face {n : ℕ} (σ : Simplex X (n + 1)) (i : Fin (n + 2)) :
    Simplex.hom ((TopCat.toSSet.obj X).δ i σ) = SimplexCategory.toTop.{w}.map (SimplexCategory.δ i) ≫ σ.hom := rfl

lemma Simplex.hom_map {n k : ℕ} (σ : Simplex X n) (f : ⦋k⦌ ⟶ ⦋n⦌) :
    Simplex.hom ((TopCat.toSSet.obj X).map f.op σ) = SimplexCategory.toTop.{w}.map f ≫ σ.hom := rfl

abbrev Simplex.tautological (n : ℕ) : Simplex (SimplexCategory.toTop.{w}.obj ⦋n⦌) n := ULift.up (𝟙 _)

@[simp] lemma Simplex.app_tautological {n : ℕ} (σ : Simplex X n) :
    (TopCat.toSSet.map σ.hom).app (op ⦋n⦌) (Simplex.tautological n) = σ := by
  apply ULift.ext; exact Category.id_comp σ.hom

end SingularSimplex

variable (X) in
abbrev Chain (n : ℕ) : Type w := Simplex X n →₀ ℤ

abbrev single {n : ℕ} (σ : Simplex X n) : Chain X n := Finsupp.single σ 1

abbrev face (n : ℕ) (i : Fin (n + 2)) : Chain X (n + 1) →ₗ[ℤ] Chain X n :=
  Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.obj X).δ i)

variable (X) in
def boundary (n : ℕ) : Chain X (n + 1) →ₗ[ℤ] Chain X n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • face n i

lemma boundary_single (n : ℕ) (σ : Simplex X (n + 1)) (k : ℤ) :
    boundary X n (Finsupp.single σ k) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single ((TopCat.toSSet.obj X).δ i σ) k := by
  simp [boundary, LinearMap.sum_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

def freeIntModuleFunctor : Type w ⥤ ModuleCat.{w} ℤ where
  obj S := ModuleCat.of ℤ (S →₀ ℤ)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ f)
  map_id S := by ext : 1; exact Finsupp.lmapDomain_id _ _
  map_comp f g := by ext : 1; exact Finsupp.lmapDomain_comp _ _ f g

variable (X) in
def singularFreeSimplicialModule : SimplicialObject (ModuleCat.{w} ℤ) := TopCat.toSSet.obj X ⋙ freeIntModuleFunctor

lemma objD_singularFreeSimplicialModule_hom (n : ℕ) : (AlternatingFaceMapComplex.objD (singularFreeSimplicialModule X) n).hom = boundary X n := by
  simp only [AlternatingFaceMapComplex.objD, boundary]
  erw [ModuleCat.hom_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [ModuleCat.hom_zsmul]
  rfl

@[simp] lemma boundary_comp_boundary (n : ℕ) : boundary X n ∘ₗ boundary X (n + 1) = 0 := by
  have h := congrArg ModuleCat.Hom.hom (AlternatingFaceMapComplex.d_squared (singularFreeSimplicialModule X) n)
  rw [ModuleCat.hom_comp, objD_singularFreeSimplicialModule_hom, objD_singularFreeSimplicialModule_hom] at h
  exact h

@[simp] lemma boundary_boundary (n : ℕ) (c : Chain X (n + 2)) : boundary X n (boundary X (n + 1) c) = 0 := by
  have := LinearMap.congr_fun (boundary_comp_boundary (X := X) n) c
  rwa [LinearMap.comp_apply, LinearMap.zero_apply] at this

abbrev pushforward (f : X ⟶ Y) (n : ℕ) : Chain X n →ₗ[ℤ] Chain Y n :=
  Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map f).app (op ⦋n⦌))

lemma pushforward_single (f : X ⟶ Y) (n : ℕ) (σ : Simplex X n) (k : ℤ) :
    pushforward f n (Finsupp.single σ k) = Finsupp.single ((TopCat.toSSet.map f).app (op ⦋n⦌) σ) k := by
  simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma pushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) : pushforward (f ≫ g) n = pushforward g n ∘ₗ pushforward f n := by
  ext σ : 2; simp

lemma boundary_comp_pushforward (f : X ⟶ Y) (n : ℕ) : boundary Y n ∘ₗ pushforward f (n + 1) = pushforward f n ∘ₗ boundary X n := by
  ext σ : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, pushforward_single, boundary_single, map_sum,
    map_zsmul, SSet.δ_naturality_apply]

lemma boundary_pushforward (f : X ⟶ Y) (n : ℕ) (c : Chain X (n + 1)) : boundary Y n (pushforward f (n + 1) c) = pushforward f n (boundary X n c) :=
  LinearMap.congr_fun (boundary_comp_pushforward f n) c

variable (X Y) in
structure ChainMap where
  component : ∀ n, Chain X n →ₗ[ℤ] Chain Y n
  comm_boundary : ∀ n, boundary Y n ∘ₗ component (n + 1) = component n ∘ₗ boundary X n

namespace ChainMap

def id : ChainMap X X := ⟨fun _ => LinearMap.id, fun _ => rfl⟩

def comp (φ : ChainMap X Y) (ψ : ChainMap Y Z) : ChainMap X Z :=
  ⟨fun n => ψ.component n ∘ₗ φ.component n, fun n => by
    rw [← LinearMap.comp_assoc, ψ.comm_boundary, LinearMap.comp_assoc, φ.comm_boundary, LinearMap.comp_assoc]⟩

instance instAddIntegralChainMap : Add (ChainMap X Y) := ⟨fun φ ψ => ⟨fun n => φ.component n + ψ.component n, fun n => by
  rw [LinearMap.comp_add, LinearMap.add_comp, φ.comm_boundary, ψ.comm_boundary]⟩⟩

instance instSubIntegralChainMap : Sub (ChainMap X Y) := ⟨fun φ ψ => ⟨fun n => φ.component n - ψ.component n, fun n => by
  rw [LinearMap.comp_sub, LinearMap.sub_comp, φ.comm_boundary, ψ.comm_boundary]⟩⟩

instance instZeroIntegralChainMap : Zero (ChainMap X Y) := ⟨⟨fun _ => 0, fun _ => by simp⟩⟩

@[simp] lemma id_component (n : ℕ) : (ChainMap.id : ChainMap X X).component n = LinearMap.id := rfl
@[simp] lemma comp_component (φ : ChainMap X Y) (ψ : ChainMap Y Z) (n : ℕ) : (φ.comp ψ).component n = ψ.component n ∘ₗ φ.component n := rfl
@[simp] lemma add_component (φ ψ : ChainMap X Y) (n : ℕ) : (φ + ψ).component n = φ.component n + ψ.component n := rfl
@[simp] lemma sub_component (φ ψ : ChainMap X Y) (n : ℕ) : (φ - ψ).component n = φ.component n - ψ.component n := rfl
@[simp] lemma zero_component (n : ℕ) : (0 : ChainMap X Y).component n = 0 := rfl

def ofHom (f : X ⟶ Y) : ChainMap X Y := ⟨pushforward f, boundary_comp_pushforward f⟩
@[simp] lemma ofHom_component (f : X ⟶ Y) (n : ℕ) : (ofHom f).component n = pushforward f n := rfl

def pow (φ : ChainMap X X) (k : ℕ) : ChainMap X X :=
  Nat.rec ChainMap.id (fun _ ψ => ψ.comp φ) k
@[simp] lemma pow_zero_eq_id (φ : ChainMap X X) : φ.pow 0 = ChainMap.id := rfl
@[simp] lemma pow_succ_eq_comp (φ : ChainMap X X) (k : ℕ) : φ.pow (k + 1) = (φ.pow k).comp φ := rfl

end ChainMap

variable (X Y) in
structure IntegralChainHomotopy (φ ψ : ChainMap X Y) where
  component : ∀ n, Chain X n →ₗ[ℤ] Chain Y (n + 1)
  sub_zero_eq_boundary_comp : φ.component 0 - ψ.component 0 = boundary Y 0 ∘ₗ component 0
  sub_succ_eq_boundary_comp_add_comp_boundary : ∀ n, φ.component (n + 1) - ψ.component (n + 1) = boundary Y (n + 1) ∘ₗ component (n + 1) + component n ∘ₗ boundary X n

section

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)

def singularChainsObjMapOfLinearMap {n m : ℕ} (φ : Chain X n →ₗ[ℤ] Chain Y m) :
    (singularChains C R X).X n ⟶ (singularChains C R Y).X m :=
  freeObjectMap R φ

variable {C R}

@[reassoc (attr := simp)]
lemma simplexInclusion_singularChainsObjMapOfLinearMap {n m : ℕ} (φ : Chain X n →ₗ[ℤ] Chain Y m) (σ : Simplex X n) :
    singularSimplexInclusion C R X n σ ≫ singularChainsObjMapOfLinearMap C R φ = linearCombinationHom R (Simplex Y m) (φ (single σ)) :=
  sigmaInclusion_freeObjectMap R φ σ

abbrev integralChainHom {n : ℕ} (c : Chain X n) : R ⟶ (singularChains C R X).X n := linearCombinationHom R (Simplex X n) c

@[reassoc (attr := simp)]
lemma integralChainHom_singularChainsObjMapOfLinearMap {n m : ℕ} (c : Chain X n) (φ : Chain X n →ₗ[ℤ] Chain Y m) :
    integralChainHom (C := C) (R := R) c ≫ singularChainsObjMapOfLinearMap C R φ = integralChainHom (φ c) :=
  linearCombinationHom_comp_freeObjectMap R c φ

lemma singularChainsObjMapOfLinearMap_comp {n m k : ℕ} (φ : Chain X n →ₗ[ℤ] Chain Y m) (ψ : Chain Y m →ₗ[ℤ] Chain Z k) :
    singularChainsObjMapOfLinearMap C R φ ≫ singularChainsObjMapOfLinearMap C R ψ = singularChainsObjMapOfLinearMap C R (ψ ∘ₗ φ) :=
  freeObjectMap_comp R φ ψ

@[simp] lemma singularChainsObjMapOfLinearMap_id {n : ℕ} :
    singularChainsObjMapOfLinearMap C R (LinearMap.id : Chain X n →ₗ[ℤ] Chain X n) = 𝟙 _ := freeObjectMap_id R

@[simp] lemma singularChainsObjMapOfLinearMap_zero {n m : ℕ} : singularChainsObjMapOfLinearMap C R (0 : Chain X n →ₗ[ℤ] Chain Y m) = 0 :=
  freeObjectMap_zero R

lemma singularChainsObjMapOfLinearMap_zsmul {n m : ℕ} (k : ℤ) (φ : Chain X n →ₗ[ℤ] Chain Y m) :
    singularChainsObjMapOfLinearMap C R (k • φ) = k • singularChainsObjMapOfLinearMap C R φ := freeObjectMap_zsmul R k φ

lemma singularChainsObjMapOfLinearMap_sum {n m : ℕ} {ι : Type*} (s : Finset ι) (φ : ι → Chain X n →ₗ[ℤ] Chain Y m) :
    singularChainsObjMapOfLinearMap C R (∑ i ∈ s, φ i) = ∑ i ∈ s, singularChainsObjMapOfLinearMap C R (φ i) := freeObjectMap_sum R s φ

lemma singularChainsObjMapOfLinearMap_lmapDomain {n m : ℕ} (f : Simplex X n → Simplex Y m) :
    singularChainsObjMapOfLinearMap C R (Finsupp.lmapDomain ℤ ℤ f) = Sigma.map' f (fun _ => 𝟙 R) :=
  freeObjectMap_lmapDomain R f

variable (C R X)

lemma singularChains_d_eq_singularChainsObjMapOfLinearMap (n : ℕ) :
    (singularChains C R X).d (n + 1) n = singularChainsObjMapOfLinearMap C R (boundary X n) := by
  rw [boundary, singularChainsObjMapOfLinearMap_sum]
  change (AlternatingFaceMapComplex.obj _).d (n + 1) n = _
  rw [AlternatingFaceMapComplex.obj_d_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [singularChainsObjMapOfLinearMap_zsmul, singularChainsObjMapOfLinearMap_lmapDomain]
  rfl

variable {C R X}

def singularChainsMapOfIntegralChainMap (φ : ChainMap X Y) : singularChains C R X ⟶ singularChains C R Y where
  f n := singularChainsObjMapOfLinearMap C R (φ.component n)
  comm' i j hij := by
    obtain rfl : j + 1 = i := by simpa [ComplexShape.down_Rel] using hij
    rw [singularChains_d_eq_singularChainsObjMapOfLinearMap, singularChains_d_eq_singularChainsObjMapOfLinearMap, singularChainsObjMapOfLinearMap_comp,
      singularChainsObjMapOfLinearMap_comp, φ.comm_boundary]

@[simp] lemma singularChainsMapOfIntegralChainMap_f (φ : ChainMap X Y) (n : ℕ) :
    (singularChainsMapOfIntegralChainMap (C := C) (R := R) φ).f n = singularChainsObjMapOfLinearMap C R (φ.component n) := rfl

@[simp] lemma singularChainsMapOfIntegralChainMap_id : singularChainsMapOfIntegralChainMap (C := C) (R := R) (ChainMap.id : ChainMap X X) = 𝟙 _ := by
  ext n; exact singularChainsObjMapOfLinearMap_id

lemma singularChainsMapOfIntegralChainMap_ofHom (f : X ⟶ Y) :
    singularChainsMapOfIntegralChainMap (C := C) (R := R) (ChainMap.ofHom f) = ((singularChainComplexFunctor C).obj R).map f := by
  ext n
  rw [singularChainsMapOfIntegralChainMap_f, ChainMap.ofHom_component, singularChainsObjMapOfLinearMap_lmapDomain]
  rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
