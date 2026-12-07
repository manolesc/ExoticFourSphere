import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace KernelComplementBasis
open ContinuousLinearMap

variable {X Y L L' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']

def IsKernelComplementBasis {r : ℕ} (D : X →L[ℝ] Y) (d : L →L[ℝ] X) (v : RealCoordinateSpace r →L[ℝ] X) : Prop :=
  Function.Injective (v.coprod d) ∧ (v.coprod d).range = D.ker

def IsAdmissibleProjection {r : ℕ} (d : L →L[ℝ] X) (v : RealCoordinateSpace r →L[ℝ] X) (P : X →L[ℝ] RealCoordinateSpace r) : Prop :=
  P ∘L v = 1 ∧ P ∘L d = 0

lemma inverse_apply_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A : E →L[ℝ] F} (h : A.IsInvertible) (x : E) : A.inverse (A x) = x :=
  (h.inverse_apply_eq).2 rfl

lemma apply_inverse_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A : E →L[ℝ] F} (h : A.IsInvertible) (y : F) : A (A.inverse y) = y :=
  ((h.inverse_apply_eq).1 rfl).symm

def kerProjection (δ : X →L[ℝ] L') (d : L →L[ℝ] X) : X →L[ℝ] X := 1 - d ∘L (δ ∘L d).inverse ∘L δ

lemma kerProjection_apply (δ : X →L[ℝ] L') (d : L →L[ℝ] X) (x : X) :
    kerProjection δ d x = x - d ((δ ∘L d).inverse (δ x)) := rfl

variable {D : X →L[ℝ] Y} {δ : X →L[ℝ] L'} {d : L →L[ℝ] X} {r : ℕ}

lemma kerProjection_apply_map_eq_zero (h : (δ ∘L d).IsInvertible) (ξ : L) : kerProjection δ d (d ξ) = 0 := by
  rw [kerProjection_apply]
  have : (δ ∘L d).inverse (δ (d ξ)) = ξ := inverse_apply_apply h ξ
  rw [this, sub_self]

lemma apply_kerProjection_eq_zero (h : (δ ∘L d).IsInvertible) (x : X) : δ (kerProjection δ d x) = 0 := by
  rw [kerProjection_apply, map_sub]
  have := apply_inverse_apply h (δ x)
  simp only [comp_apply] at this
  rw [this, sub_self]

lemma apply_apply_eq_zero_of_comp_eq_zero (hDd : D ∘L d = 0) (ξ : L) : D (d ξ) = 0 := by
  have := congrArg (fun f => f ξ) hDd
  simpa using this

lemma apply_kerProjection_eq_of_comp_eq_zero (hDd : D ∘L d = 0) (x : X) : D (kerProjection δ d x) = D x := by
  rw [kerProjection_apply, map_sub, apply_apply_eq_zero_of_comp_eq_zero hDd, sub_zero]

lemma injective_of_isInvertible_comp (h : (δ ∘L d).IsInvertible) : Function.Injective d := by
  intro a b hab
  rw [← inverse_apply_apply h a, ← inverse_apply_apply h b]
  simp [hab]

lemma IsKernelComplementBasis.eq_zero_of_add_eq_zero {v : RealCoordinateSpace r →L[ℝ] X} (hv : IsKernelComplementBasis D d v) {a : RealCoordinateSpace r} {ξ : L} (h : v a + d ξ = 0) :
    a = 0 ∧ ξ = 0 := by
  have h2 : (v.coprod d) (a, ξ) = (v.coprod d) 0 := by rw [coprod_apply, map_zero]; exact h
  have := hv.1 h2
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

lemma IsKernelComplementBasis.exists_eq_add_of_apply_eq_zero {v : RealCoordinateSpace r →L[ℝ] X} (hv : IsKernelComplementBasis D d v) {u : X} (hu : D u = 0) :
    ∃ a ξ, u = v a + d ξ := by
  have : u ∈ (v.coprod d).range := by rw [hv.2]; exact hu
  obtain ⟨⟨a, ξ⟩, h⟩ := LinearMap.mem_range.1 this
  exact ⟨a, ξ, by rw [← h]; rfl⟩

lemma IsKernelComplementBasis.apply_basis_eq_zero {v : RealCoordinateSpace r →L[ℝ] X} (hv : IsKernelComplementBasis D d v) (a : RealCoordinateSpace r) : D (v a) = 0 := by
  have : v a ∈ (v.coprod d).range := ⟨(a, 0), by simp⟩
  rw [hv.2] at this
  exact this

lemma IsAdmissibleProjection.apply_basis_eq {v : RealCoordinateSpace r →L[ℝ] X} {P : X →L[ℝ] RealCoordinateSpace r} (hP : IsAdmissibleProjection d v P) (a : RealCoordinateSpace r) : P (v a) = a := by
  have := congrArg (fun f => f a) hP.1
  simpa using this

lemma IsAdmissibleProjection.apply_orbit_eq_zero {v : RealCoordinateSpace r →L[ℝ] X} {P : X →L[ℝ] RealCoordinateSpace r} (hP : IsAdmissibleProjection d v P) (ξ : L) : P (d ξ) = 0 := by
  have := congrArg (fun f => f ξ) hP.2
  simpa using this

lemma injective_prod_prod (hlap : (δ ∘L d).IsInvertible) {v : RealCoordinateSpace r →L[ℝ] X} (hv : IsKernelComplementBasis D d v)
    {P : X →L[ℝ] RealCoordinateSpace r} (hP : IsAdmissibleProjection d v P) : Function.Injective ((D.prod δ).prod P) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  simp only [prod_apply, Prod.mk_eq_zero] at hu
  obtain ⟨⟨h1, h2⟩, h3⟩ := hu
  obtain ⟨a, ξ, rfl⟩ := hv.exists_eq_add_of_apply_eq_zero h1
  rw [map_add, hP.apply_basis_eq, hP.apply_orbit_eq_zero, add_zero] at h3
  subst h3
  rw [map_zero, zero_add] at h2 ⊢
  have : ξ = 0 := by
    rw [← inverse_apply_apply hlap ξ]
    simp [h2]
  rw [this, map_zero]

lemma surjective_prod_of_surjective (hDd : D ∘L d = 0) (hlap : (δ ∘L d).IsInvertible) (hD : Function.Surjective D) :
    Function.Surjective (D.prod δ) := by
  rintro ⟨y, l⟩
  obtain ⟨u, rfl⟩ := hD y
  refine ⟨u + d ((δ ∘L d).inverse (l - δ u)), ?_⟩
  have := apply_inverse_apply hlap (l - δ u)
  simp only [comp_apply] at this
  simp only [prod_apply, map_add, apply_apply_eq_zero_of_comp_eq_zero hDd, add_zero, this]
  congr 1
  abel
