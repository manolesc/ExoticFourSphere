import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.IntegerChainMaps

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

variable {S T U : SSet.{w}}

variable (S) in
abbrev IntegralChain (n : ℕ) : Type w := S.obj (op ⦋n⦌) →₀ ℤ

abbrev chainFace (n : ℕ) (i : Fin (n + 2)) : IntegralChain S (n + 1) →ₗ[ℤ] IntegralChain S n :=
  Finsupp.lmapDomain ℤ ℤ (S.δ i)

variable (S) in
def simplicialBoundary (n : ℕ) : IntegralChain S (n + 1) →ₗ[ℤ] IntegralChain S n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • chainFace n i

lemma simplicialBoundary_single (n : ℕ) (σ : S.obj (op ⦋n + 1⦌)) (k : ℤ) :
    simplicialBoundary S n (Finsupp.single σ k) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (S.δ i σ) k := by
  simp [simplicialBoundary, LinearMap.sum_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

variable (S) in
def freeSimplicialIntModule : SimplicialObject (ModuleCat.{w} ℤ) := S ⋙ freeIntModuleFunctor

lemma objD_freeSimplicialIntModule_hom (n : ℕ) : (AlternatingFaceMapComplex.objD (freeSimplicialIntModule S) n).hom = simplicialBoundary S n := by
  simp only [AlternatingFaceMapComplex.objD, simplicialBoundary]
  erw [ModuleCat.hom_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [ModuleCat.hom_zsmul]
  rfl

@[simp] lemma simplicialBoundary_comp_simplicialBoundary (n : ℕ) : simplicialBoundary S n ∘ₗ simplicialBoundary S (n + 1) = 0 := by
  have h := congrArg ModuleCat.Hom.hom (AlternatingFaceMapComplex.d_squared (freeSimplicialIntModule S) n)
  rw [ModuleCat.hom_comp, objD_freeSimplicialIntModule_hom, objD_freeSimplicialIntModule_hom] at h
  exact h

@[simp] lemma simplicialBoundary_simplicialBoundary_apply (n : ℕ) (c : IntegralChain S (n + 2)) : simplicialBoundary S n (simplicialBoundary S (n + 1) c) = 0 := by
  have := LinearMap.congr_fun (simplicialBoundary_comp_simplicialBoundary (S := S) n) c
  rwa [LinearMap.comp_apply, LinearMap.zero_apply] at this

abbrev simplicialChainPushforward (φ : S ⟶ T) (n : ℕ) : IntegralChain S n →ₗ[ℤ] IntegralChain T n :=
  Finsupp.lmapDomain ℤ ℤ (φ.app (op ⦋n⦌))

lemma simplicialChainPushforward_single (φ : S ⟶ T) (n : ℕ) (σ : S.obj (op ⦋n⦌)) (k : ℤ) :
    simplicialChainPushforward φ n (Finsupp.single σ k) = Finsupp.single (φ.app (op ⦋n⦌) σ) k := by
  simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma simplicialBoundary_comp_simplicialChainPushforward (φ : S ⟶ T) (n : ℕ) :
    simplicialBoundary T n ∘ₗ simplicialChainPushforward φ (n + 1) = simplicialChainPushforward φ n ∘ₗ simplicialBoundary S n := by
  ext σ : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, simplicialChainPushforward_single, simplicialBoundary_single, map_sum,
    map_zsmul, SSet.δ_naturality_apply]

section

variable {X Y : TopCat.{w}}

lemma integralChain_toSSet (n : ℕ) : IntegralChain (TopCat.toSSet.obj X) n = Chain X n := rfl

lemma chainFace_toSSet (n : ℕ) (i : Fin (n + 2)) :
    chainFace (S := TopCat.toSSet.obj X) n i = face n i := rfl

lemma simplicialBoundary_toSSet (n : ℕ) : simplicialBoundary (TopCat.toSSet.obj X) n = boundary X n := rfl

lemma simplicialChainPushforward_toSSet (f : X ⟶ Y) (n : ℕ) : simplicialChainPushforward (TopCat.toSSet.map f) n = pushforward f n := rfl

end

variable (S T) in
structure SimplicialChainMap where
  component : ∀ n, IntegralChain S n →ₗ[ℤ] IntegralChain T n
  comm_boundary : ∀ n, simplicialBoundary T n ∘ₗ component (n + 1) = component n ∘ₗ simplicialBoundary S n

namespace SimplicialChainMap

@[ext] lemma ext {φ ψ : SimplicialChainMap S T} (h : ∀ n, φ.component n = ψ.component n) : φ = ψ := by
  cases φ; cases ψ; simp only [mk.injEq]; funext n; exact h n

def id : SimplicialChainMap S S := ⟨fun _ => LinearMap.id, fun _ => rfl⟩

def comp (φ : SimplicialChainMap S T) (ψ : SimplicialChainMap T U) : SimplicialChainMap S U :=
  ⟨fun n => ψ.component n ∘ₗ φ.component n, fun n => by
    rw [← LinearMap.comp_assoc, ψ.comm_boundary, LinearMap.comp_assoc, φ.comm_boundary, LinearMap.comp_assoc]⟩

instance instAddSimplicialChainMap : Add (SimplicialChainMap S T) := ⟨fun φ ψ => ⟨fun n => φ.component n + ψ.component n, fun n => by
  rw [LinearMap.comp_add, LinearMap.add_comp, φ.comm_boundary, ψ.comm_boundary]⟩⟩

instance instSubSimplicialChainMap : Sub (SimplicialChainMap S T) := ⟨fun φ ψ => ⟨fun n => φ.component n - ψ.component n, fun n => by
  rw [LinearMap.comp_sub, LinearMap.sub_comp, φ.comm_boundary, ψ.comm_boundary]⟩⟩

instance instZeroSimplicialChainMap : Zero (SimplicialChainMap S T) := ⟨⟨fun _ => 0, fun _ => by simp⟩⟩

instance instNegSimplicialChainMap : Neg (SimplicialChainMap S T) := ⟨fun φ => ⟨fun n => -φ.component n, fun n => by
  rw [LinearMap.comp_neg, LinearMap.neg_comp, φ.comm_boundary]⟩⟩

@[simp] lemma id_component (n : ℕ) : (SimplicialChainMap.id : SimplicialChainMap S S).component n = LinearMap.id := rfl
@[simp] lemma comp_component (φ : SimplicialChainMap S T) (ψ : SimplicialChainMap T U) (n : ℕ) :
    (φ.comp ψ).component n = ψ.component n ∘ₗ φ.component n := rfl
@[simp] lemma add_component (φ ψ : SimplicialChainMap S T) (n : ℕ) : (φ + ψ).component n = φ.component n + ψ.component n := rfl
@[simp] lemma sub_component (φ ψ : SimplicialChainMap S T) (n : ℕ) : (φ - ψ).component n = φ.component n - ψ.component n := rfl
@[simp] lemma zero_component (n : ℕ) : (0 : SimplicialChainMap S T).component n = 0 := rfl
@[simp] lemma neg_component (φ : SimplicialChainMap S T) (n : ℕ) : (-φ).component n = -φ.component n := rfl

def ofHom (φ : S ⟶ T) : SimplicialChainMap S T := ⟨simplicialChainPushforward φ, simplicialBoundary_comp_simplicialChainPushforward φ⟩
@[simp] lemma ofHom_component (φ : S ⟶ T) (n : ℕ) : (ofHom φ).component n = simplicialChainPushforward φ n := rfl

def iterate (φ : SimplicialChainMap S S) (k : ℕ) : SimplicialChainMap S S :=
  Nat.rec SimplicialChainMap.id (fun _ ψ => ψ.comp φ) k
@[simp] lemma iterate_zero (φ : SimplicialChainMap S S) : φ.iterate 0 = SimplicialChainMap.id := rfl
@[simp] lemma iterate_succ (φ : SimplicialChainMap S S) (k : ℕ) : φ.iterate (k + 1) = (φ.iterate k).comp φ := rfl

def toChainMap {X Y : TopCat.{w}} (φ : SimplicialChainMap (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)) :
    ChainMap X Y := ⟨φ.component, φ.comm_boundary⟩

def ofChainMap {X Y : TopCat.{w}} (φ : ChainMap X Y) : SimplicialChainMap (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y) :=
  ⟨φ.component, φ.comm_boundary⟩

@[simp] lemma toChainMap_component {X Y : TopCat.{w}} (φ : SimplicialChainMap (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y))
    (n : ℕ) : φ.toChainMap.component n = φ.component n := rfl
@[simp] lemma ofChainMap_component {X Y : TopCat.{w}} (φ : ChainMap X Y) (n : ℕ) : (ofChainMap φ).component n = φ.component n := rfl

end SimplicialChainMap

variable (S T) in
structure SimplicialChainHomotopy (φ ψ : SimplicialChainMap S T) where
  hom : ∀ n, IntegralChain S n →ₗ[ℤ] IntegralChain T (n + 1)
  sub_zero_eq_boundary_comp_hom : φ.component 0 - ψ.component 0 = simplicialBoundary T 0 ∘ₗ hom 0
  sub_succ_eq_boundary_comp_hom_add_hom_comp_boundary : ∀ n, φ.component (n + 1) - ψ.component (n + 1) = simplicialBoundary T (n + 1) ∘ₗ hom (n + 1) + hom n ∘ₗ simplicialBoundary S n

namespace SimplicialChainHomotopy

def refl (φ : SimplicialChainMap S T) : SimplicialChainHomotopy S T φ φ := ⟨fun _ => 0, by simp, fun _ => by simp⟩

def symm {φ ψ : SimplicialChainMap S T} (H : SimplicialChainHomotopy S T φ ψ) : SimplicialChainHomotopy S T ψ φ :=
  ⟨fun n => -H.hom n, by rw [← neg_sub, H.sub_zero_eq_boundary_comp_hom, LinearMap.comp_neg],
    fun n => by rw [← neg_sub, H.sub_succ_eq_boundary_comp_hom_add_hom_comp_boundary, LinearMap.comp_neg, LinearMap.neg_comp, neg_add]⟩

def trans {φ ψ χ : SimplicialChainMap S T} (H : SimplicialChainHomotopy S T φ ψ) (K : SimplicialChainHomotopy S T ψ χ) : SimplicialChainHomotopy S T φ χ :=
  ⟨fun n => H.hom n + K.hom n,
    by rw [← sub_add_sub_cancel, H.sub_zero_eq_boundary_comp_hom, K.sub_zero_eq_boundary_comp_hom, LinearMap.comp_add],
    fun n => by
      rw [← sub_add_sub_cancel, H.sub_succ_eq_boundary_comp_hom_add_hom_comp_boundary, K.sub_succ_eq_boundary_comp_hom_add_hom_comp_boundary, LinearMap.comp_add, LinearMap.add_comp]
      abel⟩

@[simp] lemma refl_hom (φ : SimplicialChainMap S T) (n : ℕ) : (refl φ).hom n = 0 := rfl
@[simp] lemma symm_hom {φ ψ : SimplicialChainMap S T} (H : SimplicialChainHomotopy S T φ ψ) (n : ℕ) : H.symm.hom n = -H.hom n := rfl
@[simp] lemma trans_hom {φ ψ χ : SimplicialChainMap S T} (H : SimplicialChainHomotopy S T φ ψ) (K : SimplicialChainHomotopy S T ψ χ) (n : ℕ) :
    (H.trans K).hom n = H.hom n + K.hom n := rfl

end SimplicialChainHomotopy

section

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)

abbrev simplicialChainComplex (K : SSet.{w}) : ChainComplex C ℕ :=
  ((SSet.singularChainComplexFunctor C).obj R).obj K

lemma simplicialChainComplex_X (K : SSet.{w}) (n : ℕ) :
    (simplicialChainComplex C R K).X n = ∐ fun _ : K.obj (op ⦋n⦌) => R := rfl

lemma singularChains_eq_simplicialChainComplex (X : TopCat.{w}) :
    singularChains C R X = simplicialChainComplex C R (TopCat.toSSet.obj X) := rfl

def simplicialSetSimplexInclusion (K : SSet.{w}) (n : ℕ) (σ : K.obj (op ⦋n⦌)) : R ⟶ (simplicialChainComplex C R K).X n :=
  Sigma.ι (fun _ : K.obj (op ⦋n⦌) => R) σ

lemma simplexInclusion_toSSet (X : TopCat.{w}) (n : ℕ) (σ : SingularSimplex.Simplex X n) :
    simplicialSetSimplexInclusion C R (TopCat.toSSet.obj X) n σ = singularSimplexInclusion C R X n σ := rfl

def simplicialChainObjectMap {n m : ℕ} (φ : IntegralChain S n →ₗ[ℤ] IntegralChain T m) :
    (simplicialChainComplex C R S).X n ⟶ (simplicialChainComplex C R T).X m :=
  freeObjectMap R φ

lemma simplicialChainObjectMap_toSSet {X Y : TopCat.{w}} {n m : ℕ} (φ : Chain X n →ₗ[ℤ] Chain Y m) :
    simplicialChainObjectMap C R (S := TopCat.toSSet.obj X) (T := TopCat.toSSet.obj Y) φ = singularChainsObjMapOfLinearMap C R φ := rfl

variable {C R}

@[reassoc (attr := simp)]
lemma simplexInclusion_simplicialChainObjectMap {n m : ℕ} (φ : IntegralChain S n →ₗ[ℤ] IntegralChain T m) (σ : S.obj (op ⦋n⦌)) :
    simplicialSetSimplexInclusion C R S n σ ≫ simplicialChainObjectMap C R φ = linearCombinationHom R (T.obj (op ⦋m⦌)) (φ (Finsupp.single σ 1)) :=
  sigmaInclusion_freeObjectMap R φ σ

abbrev simplicialChainHom {n : ℕ} (c : IntegralChain S n) : R ⟶ (simplicialChainComplex C R S).X n :=
  linearCombinationHom R (S.obj (op ⦋n⦌)) c

@[reassoc (attr := simp)]
lemma simplicialChainHom_simplicialChainObjectMap {n m : ℕ} (c : IntegralChain S n) (φ : IntegralChain S n →ₗ[ℤ] IntegralChain T m) :
    simplicialChainHom (C := C) (R := R) c ≫ simplicialChainObjectMap C R φ = simplicialChainHom (φ c) :=
  linearCombinationHom_comp_freeObjectMap R c φ

lemma simplicialChainObjectMap_comp {n m k : ℕ} (φ : IntegralChain S n →ₗ[ℤ] IntegralChain T m)
    (ψ : IntegralChain T m →ₗ[ℤ] IntegralChain U k) :
    simplicialChainObjectMap C R φ ≫ simplicialChainObjectMap C R ψ = simplicialChainObjectMap C R (ψ ∘ₗ φ) :=
  freeObjectMap_comp R φ ψ

@[simp] lemma simplicialChainObjectMap_id {n : ℕ} :
    simplicialChainObjectMap C R (LinearMap.id : IntegralChain S n →ₗ[ℤ] IntegralChain S n) = 𝟙 _ := freeObjectMap_id R

@[simp] lemma simplicialChainObjectMap_zero {n m : ℕ} :
    simplicialChainObjectMap C R (0 : IntegralChain S n →ₗ[ℤ] IntegralChain T m) = 0 := freeObjectMap_zero R

lemma simplicialChainObjectMap_add {n m : ℕ} (φ ψ : IntegralChain S n →ₗ[ℤ] IntegralChain T m) :
    simplicialChainObjectMap C R (φ + ψ) = simplicialChainObjectMap C R φ + simplicialChainObjectMap C R ψ := freeObjectMap_add R φ ψ

lemma simplicialChainObjectMap_zsmul {n m : ℕ} (k : ℤ) (φ : IntegralChain S n →ₗ[ℤ] IntegralChain T m) :
    simplicialChainObjectMap C R (k • φ) = k • simplicialChainObjectMap C R φ := freeObjectMap_zsmul R k φ

lemma simplicialChainObjectMap_sum {n m : ℕ} {ι : Type*} (s : Finset ι) (φ : ι → IntegralChain S n →ₗ[ℤ] IntegralChain T m) :
    simplicialChainObjectMap C R (∑ i ∈ s, φ i) = ∑ i ∈ s, simplicialChainObjectMap C R (φ i) := freeObjectMap_sum R s φ

lemma simplicialChainObjectMap_lmapDomain {n m : ℕ} (f : S.obj (op ⦋n⦌) → T.obj (op ⦋m⦌)) :
    simplicialChainObjectMap C R (Finsupp.lmapDomain ℤ ℤ f) = Sigma.map' f (fun _ => 𝟙 R) :=
  freeObjectMap_lmapDomain R f

variable (C R)

lemma simplicialChainComplex_d_eq_simplicialChainObjectMap (K : SSet.{w}) (n : ℕ) :
    (simplicialChainComplex C R K).d (n + 1) n = simplicialChainObjectMap C R (simplicialBoundary K n) := by
  rw [simplicialBoundary, simplicialChainObjectMap_sum]
  change (AlternatingFaceMapComplex.obj _).d (n + 1) n = _
  rw [AlternatingFaceMapComplex.obj_d_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [simplicialChainObjectMap_zsmul, simplicialChainObjectMap_lmapDomain]
  rfl

variable {C R}

def chainComplexHomOfSimplicialChainMap (φ : SimplicialChainMap S T) : simplicialChainComplex C R S ⟶ simplicialChainComplex C R T where
  f n := simplicialChainObjectMap C R (φ.component n)
  comm' i j hij := by
    obtain rfl : j + 1 = i := by simpa [ComplexShape.down_Rel] using hij
    rw [simplicialChainComplex_d_eq_simplicialChainObjectMap, simplicialChainComplex_d_eq_simplicialChainObjectMap, simplicialChainObjectMap_comp,
      simplicialChainObjectMap_comp, φ.comm_boundary]

@[simp] lemma chainComplexHomOfSimplicialChainMap_f (φ : SimplicialChainMap S T) (n : ℕ) :
    (chainComplexHomOfSimplicialChainMap (C := C) (R := R) φ).f n = simplicialChainObjectMap C R (φ.component n) := rfl

@[simp] lemma chainComplexHomOfSimplicialChainMap_id :
    chainComplexHomOfSimplicialChainMap (C := C) (R := R) (SimplicialChainMap.id : SimplicialChainMap S S) = 𝟙 _ := by
  ext n; exact simplicialChainObjectMap_id

lemma chainComplexHomOfSimplicialChainMap_comp (φ : SimplicialChainMap S T) (ψ : SimplicialChainMap T U) :
    chainComplexHomOfSimplicialChainMap (C := C) (R := R) (φ.comp ψ) =
      chainComplexHomOfSimplicialChainMap φ ≫ chainComplexHomOfSimplicialChainMap ψ := by
  ext n
  simp only [chainComplexHomOfSimplicialChainMap_f, HomologicalComplex.comp_f, SimplicialChainMap.comp_component]
  rw [simplicialChainObjectMap_comp]

@[simp] lemma chainComplexHomOfSimplicialChainMap_zero :
    chainComplexHomOfSimplicialChainMap (C := C) (R := R) (0 : SimplicialChainMap S T) = 0 := by
  ext n; simp

lemma chainComplexHomOfSimplicialChainMap_ofHom (φ : S ⟶ T) :
    chainComplexHomOfSimplicialChainMap (C := C) (R := R) (SimplicialChainMap.ofHom φ) =
      ((SSet.singularChainComplexFunctor C).obj R).map φ := by
  ext n
  rw [chainComplexHomOfSimplicialChainMap_f, SimplicialChainMap.ofHom_component, simplicialChainObjectMap_lmapDomain]
  rfl

lemma chainComplexHomOfSimplicialChainMap_ofChainMap {X Y : TopCat.{w}} (φ : ChainMap X Y) :
    chainComplexHomOfSimplicialChainMap (C := C) (R := R) (SimplicialChainMap.ofChainMap φ) = singularChainsMapOfIntegralChainMap φ := rfl

def homotopyOfSimplicialChainHomotopy {φ ψ : SimplicialChainMap S T} (H : SimplicialChainHomotopy S T φ ψ) :
    Homotopy (chainComplexHomOfSimplicialChainMap (C := C) (R := R) φ) (chainComplexHomOfSimplicialChainMap ψ) where
  hom i j := if h : i + 1 = j then h ▸ simplicialChainObjectMap C R (H.hom i) else 0
  zero i j hij := by
    have : ¬ i + 1 = j := by simpa [ComplexShape.down_Rel] using hij
    simp [this]
  comm n := by
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add,
        chainComplexHomOfSimplicialChainMap_f, chainComplexHomOfSimplicialChainMap_f, dif_pos rfl, simplicialChainComplex_d_eq_simplicialChainObjectMap,
        simplicialChainObjectMap_comp, ← simplicialChainObjectMap_add, ← H.sub_zero_eq_boundary_comp_hom, sub_add_cancel]
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, chainComplexHomOfSimplicialChainMap_f,
        chainComplexHomOfSimplicialChainMap_f, dif_pos rfl, dif_pos rfl, simplicialChainComplex_d_eq_simplicialChainObjectMap,
        simplicialChainComplex_d_eq_simplicialChainObjectMap, simplicialChainObjectMap_comp, simplicialChainObjectMap_comp, ← simplicialChainObjectMap_add,
        ← simplicialChainObjectMap_add, add_comm (H.hom n ∘ₗ simplicialBoundary S n), ← H.sub_succ_eq_boundary_comp_hom_add_hom_comp_boundary, sub_add_cancel]

@[simp] lemma homotopyOfSimplicialChainHomotopy_hom_succ {φ ψ : SimplicialChainMap S T} (H : SimplicialChainHomotopy S T φ ψ) (i : ℕ) :
    (homotopyOfSimplicialChainHomotopy (C := C) (R := R) H).hom i (i + 1) = simplicialChainObjectMap C R (H.hom i) :=
  dif_pos rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
