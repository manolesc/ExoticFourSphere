import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.BigOperators.Finprod

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

universe u v w

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H') (J : ModelWithCorners 𝕜 E'' H'')
  {M M' N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
  [ChartedSpace H' M'] [TopologicalSpace N] [ChartedSpace H'' N]

def IsTransverse (f : M → N) (g : M' → N) : Prop :=
  ∀ x x', f x = g x' →
    LinearMap.range (mfderiv I J f x).toLinearMap ⊔ LinearMap.range (mfderiv I' J g x').toLinearMap = ⊤

end

structure SmoothIdentityIsotopy (n : ℕ) (V : Type*) [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) V] where
  toFun : ℝ → V ≃ₘ⟮𝓡 n, 𝓡 n⟯ V
  map_zero : toFun 0 = Diffeomorph.refl (𝓡 n) V ∞
  contMDiff : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞ fun p : V × ℝ => toFun p.2 p.1
  contMDiff_symm : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞ fun p : V × ℝ => (toFun p.2).symm p.1

namespace SmoothIdentityIsotopy

variable {n : ℕ} {V : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]

@[simp] lemma apply_zero (H : SmoothIdentityIsotopy n V) (x : V) : H.toFun 0 x = x := by
  rw [H.map_zero]; rfl

protected def refl : SmoothIdentityIsotopy n V where
  toFun _ := Diffeomorph.refl (𝓡 n) V ∞
  map_zero := rfl
  contMDiff := contMDiff_fst
  contMDiff_symm := contMDiff_fst

end SmoothIdentityIsotopy

structure EmbeddingIsotopy (r n : ℕ) (P V : Type*) [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin r)) P] [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) V] where
  toFun : ℝ → P → V
  contMDiff : ContMDiff ((𝓡 r).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞ fun x : P × ℝ => toFun x.2 x.1
  isSmoothEmbedding : ∀ t, Manifold.IsSmoothEmbedding (𝓡 r) (𝓡 n) ∞ (toFun t)

def TransversePositionByIsotopy (r s n : ℕ) : Prop :=
  ∀ (P : Type u) [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin r)) P] [IsManifold (𝓡 r) ∞ P]
    (Q : Type v) [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin s)) Q] [IsManifold (𝓡 s) ∞ Q]
    (V : Type w) [TopologicalSpace V] [T2Space V] [CompactSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) V] [IsManifold (𝓡 n) ∞ V]
    (φ : P → V) (ψ : Q → V),
    ContMDiff (𝓡 r) (𝓡 n) ∞ φ → Manifold.IsSmoothEmbedding (𝓡 r) (𝓡 n) ∞ φ →
    ContMDiff (𝓡 s) (𝓡 n) ∞ ψ → Manifold.IsSmoothEmbedding (𝓡 s) (𝓡 n) ∞ ψ →
      ∃ H : SmoothIdentityIsotopy n V, IsTransverse (𝓡 r) (𝓡 s) (𝓡 n) (H.toFun 1 ∘ φ) ψ

section

variable (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

instance instFiniteDimensionalTangentSpace (x : M) : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))

lemma finrank_tangentSpace (x : M) : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n :=
  finrank_euclideanSpace_fin

variable [IsManifold (𝓡 n) ∞ M]

structure ContinuousTangentOrientation where
  toFun : (x : M) → Orientation ℝ (TangentSpace (𝓡 n) x) (Fin n)
  eventually_eq : ∀ x : M, ∀ᶠ y in 𝓝 x,
    ∃ hy : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).baseSet,
      Orientation.map (Fin n)
          ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).continuousLinearEquivAt
            ℝ y hy).toLinearEquiv (toFun y) =
        Orientation.map (Fin n)
          ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).continuousLinearEquivAt
            ℝ x (FiberBundle.mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin n))
              (TangentSpace (𝓡 n)) x)).toLinearEquiv (toFun x)

variable {n M}

def tangentBasis (x : M) : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x) :=
  Module.finBasisOfFinrankEq ℝ (TangentSpace (𝓡 n) x) (finrank_tangentSpace n M x)

end

def basisSign {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis ι ℝ W) (o : Orientation ℝ W ι) : ℤ := by
  classical exact if b.orientation = o then 1 else -1

def realSign (d : ℝ) : ℤ := if 0 < d then 1 else if d < 0 then -1 else 0

section

variable {r s n : ℕ} {P Q V : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin r)) P]
  [IsManifold (𝓡 r) ∞ P] [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin s)) Q]
  [IsManifold (𝓡 s) ∞ Q] [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]
  [IsManifold (𝓡 n) ∞ V]

def intersectionSign (oP : ContinuousTangentOrientation r P) (oQ : ContinuousTangentOrientation s Q)
    (oV : ContinuousTangentOrientation n V) (φ : P → V) (ψ : Q → V) (hn : r + s = n) (p : P) (q : Q) : ℤ :=
  basisSign (tangentBasis p) (oP.toFun p) * basisSign (tangentBasis q) (oQ.toFun q) *
    basisSign (tangentBasis (φ p)) (oV.toFun (φ p)) *
    realSign ((tangentBasis (φ p)).det fun i =>
      Fin.append (fun i => mfderiv (𝓡 r) (𝓡 n) φ p (tangentBasis p i))
        (fun j => mfderiv (𝓡 s) (𝓡 n) ψ q (tangentBasis q j)) (Fin.cast hn.symm i))

def intersectionNumber (oP : ContinuousTangentOrientation r P) (oQ : ContinuousTangentOrientation s Q)
    (oV : ContinuousTangentOrientation n V) (φ : P → V) (ψ : Q → V) (hn : r + s = n) : ℤ :=
  ∑ᶠ c : {c : P × Q // φ c.1 = ψ c.2}, intersectionSign oP oQ oV φ ψ hn c.1.1 c.1.2

end

def FiniteCoincidencesOfTransverse (r s n : ℕ) : Prop :=
  ∀ (P : Type u) [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin r)) P] [IsManifold (𝓡 r) ∞ P]
    (Q : Type v) [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin s)) Q] [IsManifold (𝓡 s) ∞ Q]
    (V : Type w) [TopologicalSpace V] [T2Space V]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) V] [IsManifold (𝓡 n) ∞ V]
    (φ : P → V) (ψ : Q → V),
    r + s = n → ContMDiff (𝓡 r) (𝓡 n) ∞ φ → ContMDiff (𝓡 s) (𝓡 n) ∞ ψ →
    IsTransverse (𝓡 r) (𝓡 s) (𝓡 n) φ ψ → Set.Finite {c : P × Q | φ c.1 = ψ c.2}

section

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} {J : ModelWithCorners 𝕜 E'' H''}
  {M M' N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
  [ChartedSpace H' M'] [TopologicalSpace N] [ChartedSpace H'' N]

lemma IsTransverse.swap_maps {f : M → N} {g : M' → N} (h : IsTransverse I I' J f g) :
    IsTransverse I' I J g f := by
  intro x' x hx
  rw [sup_comm]
  exact h x x' hx.symm

theorem IsTransverse.disjoint_range [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E']
    [FiniteDimensional 𝕜 E''] {f : M → N} {g : M' → N} (h : IsTransverse I I' J f g)
    (hdim : Module.finrank 𝕜 E + Module.finrank 𝕜 E' < Module.finrank 𝕜 E'') :
    Disjoint (range f) (range g) := by
  rw [Set.disjoint_iff_forall_ne]
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ hxx
  have htop := h x x' hxx
  haveI : FiniteDimensional 𝕜 (TangentSpace I x) := inferInstanceAs (FiniteDimensional 𝕜 E)
  haveI : FiniteDimensional 𝕜 (TangentSpace I' x') := inferInstanceAs (FiniteDimensional 𝕜 E')
  haveI : FiniteDimensional 𝕜 (TangentSpace J (f x)) := inferInstanceAs (FiniteDimensional 𝕜 E'')
  set A : Submodule 𝕜 (TangentSpace J (f x)) := LinearMap.range (mfderiv I J f x).toLinearMap
  set B : Submodule 𝕜 (TangentSpace J (f x)) := LinearMap.range (mfderiv I' J g x').toLinearMap
  have h1 : Module.finrank 𝕜 A ≤ Module.finrank 𝕜 (TangentSpace I x) :=
    LinearMap.finrank_range_le (mfderiv I J f x).toLinearMap
  have h2 : Module.finrank 𝕜 B ≤ Module.finrank 𝕜 (TangentSpace I' x') :=
    LinearMap.finrank_range_le (mfderiv I' J g x').toLinearMap
  have h3 := Submodule.finrank_add_le_finrank_add_finrank A B
  rw [htop, finrank_top] at h3
  have e1 : Module.finrank 𝕜 (TangentSpace I x) = Module.finrank 𝕜 E := rfl
  have e2 : Module.finrank 𝕜 (TangentSpace I' x') = Module.finrank 𝕜 E' := rfl
  have e3 : Module.finrank 𝕜 (TangentSpace J (f x)) = Module.finrank 𝕜 E'' := rfl
  omega

end

theorem exists_diffeotopy_disjoint_range {r s n : ℕ} (hT : TransversePositionByIsotopy.{u, v, w} r s n) (hdim : r + s < n)
    (P : Type u) [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin r)) P] [IsManifold (𝓡 r) ∞ P]
    (Q : Type v) [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin s)) Q] [IsManifold (𝓡 s) ∞ Q]
    (V : Type w) [TopologicalSpace V] [T2Space V] [CompactSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) V] [IsManifold (𝓡 n) ∞ V]
    (φ : P → V) (ψ : Q → V) (hφ : ContMDiff (𝓡 r) (𝓡 n) ∞ φ)
    (hφe : Manifold.IsSmoothEmbedding (𝓡 r) (𝓡 n) ∞ φ) (hψ : ContMDiff (𝓡 s) (𝓡 n) ∞ ψ)
    (hψe : Manifold.IsSmoothEmbedding (𝓡 s) (𝓡 n) ∞ ψ) :
    ∃ H : SmoothIdentityIsotopy n V, Disjoint (range (H.toFun 1 ∘ φ)) (range ψ) := by
  obtain ⟨H, hH⟩ := hT P Q V φ ψ hφ hφe hψ hψe
  refine ⟨H, hH.disjoint_range ?_⟩
  simpa only [finrank_euclideanSpace_fin] using hdim

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
