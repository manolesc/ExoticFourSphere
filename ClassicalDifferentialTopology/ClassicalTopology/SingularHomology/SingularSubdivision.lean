import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.BarycentricSubdivisionChains

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex AffineSingularSimplices LinearChain
open scoped Simplicial

variable {X Y : TopCat.{w}} {n k : ℕ}

abbrev standardVertexTuple (n : ℕ) : VertexTuple n n := fun i => stdSimplex.vertex i

lemma affineSimplex_standardVertexTuple (n : ℕ) : affineSimplex.{w} (standardVertexTuple n) = Simplex.tautological n := by
  apply Simplex.ext; ext p : 1
  rw [affineSimplex_toContinuousMap_apply, affineCombinationMap_vertex]
  rfl

lemma single_eq_pushforward_realization (σ : Simplex X n) :
    single σ = pushforward σ.hom n (realization n n (Finsupp.single (standardVertexTuple n) 1)) := by
  rw [realization_single, affineSimplex_standardVertexTuple, pushforward_single, Simplex.app_tautological]

lemma boundary_single_eq_pushforward_realization (σ : Simplex X (n + 1)) :
    boundary X n (single σ) = pushforward σ.hom n (realization (n + 1) n (linearBoundary (n + 1) n (Finsupp.single (standardVertexTuple (n + 1)) 1))) := by
  rw [single_eq_pushforward_realization, boundary_pushforward, boundary_realization]

def inducedOperator (Φ : (m : ℕ) → LinearChain m n →ₗ[ℤ] LinearChain m k) (X : TopCat.{w}) :
    Chain X n →ₗ[ℤ] Chain X k :=
  Finsupp.lift _ ℤ _ fun σ : Simplex X n =>
    pushforward σ.hom k (realization n k (Φ n (Finsupp.single (standardVertexTuple n) 1)))

variable (Φ : (m : ℕ) → LinearChain m n →ₗ[ℤ] LinearChain m k)

lemma inducedOperator_single (σ : Simplex X n) :
    inducedOperator Φ X (single σ) = pushforward σ.hom k (realization n k (Φ n (Finsupp.single (standardVertexTuple n) 1))) := by
  simp [inducedOperator, Finsupp.lift_apply]

lemma chain_linearMap_ext {M : Type*} [AddCommGroup M] [Module ℤ M] {φ ψ : Chain X n →ₗ[ℤ] M}
    (h : ∀ σ : Simplex X n, φ (single σ) = ψ (single σ)) : φ = ψ :=
  Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (h σ)

def IsNaturalUnderPushforward : Prop := ∀ (m m' : ℕ) (u : VertexTuple m' m), affinePushforward u k ∘ₗ Φ m = Φ m' ∘ₗ affinePushforward u n

variable {Φ}

theorem inducedOperator_pushforward_realization (hΦ : IsNaturalUnderPushforward Φ) {m : ℕ} (τ : Simplex X m) (c : LinearChain m n) :
    inducedOperator Φ X (pushforward τ.hom n (realization m n c)) = pushforward τ.hom k (realization m k (Φ m c)) := by
  suffices h : inducedOperator Φ X ∘ₗ pushforward τ.hom n ∘ₗ realization m n = pushforward τ.hom k ∘ₗ realization m k ∘ₗ Φ m from
    LinearMap.congr_fun h c
  apply LinearChain.linearMap_ext; intro v
  simp only [LinearMap.comp_apply, realization_single, pushforward_single]
  rw [← single_eq_finsuppSingle, inducedOperator_single, Simplex.hom_toSSet_map_app, pushforward_comp, LinearMap.comp_apply,
    pushforward_affineSimplex_realization, ← LinearMap.comp_apply (affinePushforward v k), hΦ, LinearMap.comp_apply, affinePushforward_single,
    affineCombinationMap_comp_vertex]
where
  single_eq_finsuppSingle {ρ : Simplex X n} : single ρ = Finsupp.single ρ 1 := rfl

lemma isNaturalUnderPushforward_subdivision (n : ℕ) : IsNaturalUnderPushforward (k := n) (fun m => subdivision m n) := fun _ _ u => pushforward_comp_subdivision u n
lemma isNaturalUnderPushforward_subdivisionHomotopy (n : ℕ) : IsNaturalUnderPushforward (k := n + 1) (fun m => linearSubdivisionHomotopy m n) := fun _ _ u => pushforward_comp_subdivisionHomotopy u n

variable (X)

def singularSubdivision (n : ℕ) : Chain X n →ₗ[ℤ] Chain X n := inducedOperator (fun m => subdivision m n) X

def singularSubdivisionHomotopy (n : ℕ) : Chain X n →ₗ[ℤ] Chain X (n + 1) := inducedOperator (fun m => linearSubdivisionHomotopy m n) X

lemma singularSubdivision_single (σ : Simplex X n) :
    singularSubdivision X n (single σ) = pushforward σ.hom n (realization n n (subdivision n n (Finsupp.single (standardVertexTuple n) 1))) :=
  inducedOperator_single _ σ

lemma singularSubdivisionHomotopy_single (σ : Simplex X n) :
    singularSubdivisionHomotopy X n (single σ) = pushforward σ.hom (n + 1) (realization n (n + 1) (linearSubdivisionHomotopy n n (Finsupp.single (standardVertexTuple n) 1))) :=
  inducedOperator_single _ σ

@[simp] lemma singularSubdivision_zero : singularSubdivision X 0 = LinearMap.id := by
  apply chain_linearMap_ext; intro σ
  rw [singularSubdivision_single, subdivision_zero, LinearMap.id_apply, LinearMap.id_apply, ← single_eq_pushforward_realization]

theorem boundary_comp_singularSubdivision (n : ℕ) : boundary X n ∘ₗ singularSubdivision X (n + 1) = singularSubdivision X n ∘ₗ boundary X n := by
  apply chain_linearMap_ext; intro σ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, singularSubdivision_single, boundary_pushforward, boundary_realization, boundary_subdivision,
    boundary_single_eq_pushforward_realization, singularSubdivision, inducedOperator_pushforward_realization (isNaturalUnderPushforward_subdivision n)]

theorem boundary_comp_singularSubdivisionHomotopy_zero : boundary X 0 ∘ₗ singularSubdivisionHomotopy X 0 = 0 := by
  apply chain_linearMap_ext; intro σ
  rw [LinearMap.comp_apply, singularSubdivisionHomotopy_single, boundary_pushforward, boundary_realization, boundary_subdivisionHomotopy_zero, map_zero, map_zero,
    LinearMap.zero_apply]

theorem boundary_comp_singularSubdivisionHomotopy_succ (n : ℕ) :
    boundary X (n + 1) ∘ₗ singularSubdivisionHomotopy X (n + 1) + singularSubdivisionHomotopy X n ∘ₗ boundary X n = LinearMap.id - singularSubdivision X (n + 1) := by
  apply chain_linearMap_ext; intro σ
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, singularSubdivisionHomotopy_single, boundary_pushforward, boundary_realization, boundary_single_eq_pushforward_realization, singularSubdivisionHomotopy,
    inducedOperator_pushforward_realization (isNaturalUnderPushforward_subdivisionHomotopy n), ← map_add, ← map_add, boundary_subdivisionHomotopy_succ, map_sub, map_sub,
    ← single_eq_pushforward_realization, singularSubdivision_single]

def barycentricSubdivisionChainMap : ChainMap X X := ⟨singularSubdivision X, boundary_comp_singularSubdivision X⟩

@[simp] lemma subdivisionChainMap_component (n : ℕ) : (barycentricSubdivisionChainMap X).component n = singularSubdivision X n := rfl

def iteratedSubdivision (k n : ℕ) : Chain X n →ₗ[ℤ] Chain X n := ((barycentricSubdivisionChainMap X).pow k).component n

@[simp] lemma iteratedSubdivision_zero (n : ℕ) : iteratedSubdivision X 0 n = LinearMap.id := rfl
lemma iteratedSubdivision_succ (k n : ℕ) : iteratedSubdivision X (k + 1) n = singularSubdivision X n ∘ₗ iteratedSubdivision X k n := rfl

lemma boundary_comp_iteratedSubdivision (k n : ℕ) : boundary X n ∘ₗ iteratedSubdivision X k (n + 1) = iteratedSubdivision X k n ∘ₗ boundary X n :=
  ((barycentricSubdivisionChainMap X).pow k).comm_boundary n

def subdivisionHomotopy (k n : ℕ) : Chain X n →ₗ[ℤ] Chain X (n + 1) :=
  ∑ i ∈ Finset.range k, singularSubdivisionHomotopy X n ∘ₗ iteratedSubdivision X i n

@[simp] lemma subdivisionHomotopy_zero (n : ℕ) : subdivisionHomotopy X 0 n = 0 := by simp [subdivisionHomotopy]
lemma subdivisionHomotopy_succ (k n : ℕ) : subdivisionHomotopy X (k + 1) n = subdivisionHomotopy X k n + singularSubdivisionHomotopy X n ∘ₗ iteratedSubdivision X k n := by
  simp [subdivisionHomotopy, Finset.sum_range_succ]

theorem boundary_comp_subdivisionHomotopy_zero (k : ℕ) : boundary X 0 ∘ₗ subdivisionHomotopy X k 0 = LinearMap.id - iteratedSubdivision X k 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [subdivisionHomotopy_succ, LinearMap.comp_add, ih, ← LinearMap.comp_assoc, boundary_comp_singularSubdivisionHomotopy_zero, LinearMap.zero_comp,
      add_zero, iteratedSubdivision_succ, singularSubdivision_zero, LinearMap.id_comp]

theorem boundary_comp_subdivisionHomotopy_succ (k n : ℕ) :
    boundary X (n + 1) ∘ₗ subdivisionHomotopy X k (n + 1) + subdivisionHomotopy X k n ∘ₗ boundary X n = LinearMap.id - iteratedSubdivision X k (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [subdivisionHomotopy_succ, subdivisionHomotopy_succ, LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm, ih,
      LinearMap.comp_assoc, ← boundary_comp_iteratedSubdivision, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      ← LinearMap.add_comp, boundary_comp_singularSubdivisionHomotopy_succ, LinearMap.sub_comp, LinearMap.id_comp, iteratedSubdivision_succ]
    abel

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
