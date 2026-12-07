import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

noncomputable section

open Set Module

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace AffineSubspaceAvoidance

section

theorem ne_top_of_finrank_direction_lt {W : Type*} [AddCommGroup W] [Module ℝ W]
    (E : AffineSubspace ℝ W) (h : finrank ℝ E.direction < finrank ℝ W) : E ≠ ⊤ := by
  rintro rfl
  rw [AffineSubspace.direction_top, finrank_top] at h
  exact lt_irrefl _ h

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem interior_coe_eq_empty_of_ne_top (E : AffineSubspace ℝ W) (hE : E ≠ ⊤) :
    interior (E : Set W) = ∅ := by
  by_contra h
  apply hE
  have hne : (interior (E : Set W)).Nonempty := Set.nonempty_iff_ne_empty.mpr h
  have h2 := E.convex.interior_nonempty_iff_affineSpan_eq_top.mp hne
  rwa [AffineSubspace.affineSpan_coe] at h2

theorem isClosed_coe (E : AffineSubspace ℝ W) : IsClosed (E : Set W) :=
  E.closed_of_finiteDimensional

theorem dense_compl_coe_of_ne_top (E : AffineSubspace ℝ W) (hE : E ≠ ⊤) :
    Dense (E : Set W)ᶜ :=
  interior_eq_empty_iff_dense_compl.mp (interior_coe_eq_empty_of_ne_top E hE)

theorem exists_mem_open_forall_notMem {ι : Type*} [Finite ι] (E : ι → AffineSubspace ℝ W)
    (hE : ∀ i, E i ≠ ⊤) {O : Set W} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ p ∈ O, ∀ i, p ∉ E i := by
  haveI : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hd : Dense (⋂ i, (E i : Set W)ᶜ) :=
    dense_iInter_of_isOpen (fun i => (isClosed_coe (E i)).isOpen_compl)
      (fun i => dense_compl_coe_of_ne_top (E i) (hE i))
  obtain ⟨p, hp, hpO⟩ := hd.exists_mem_open hO hne
  exact ⟨p, hpO, fun i => Set.mem_iInter.mp hp i⟩

end

section

variable {V V' W₁ W₂ : Type*}
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup V'] [Module ℝ V']
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [FiniteDimensional ℝ W₂]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W₁] in
theorem exists_ne_top_surjective_of_notMem (A : V →ᵃ[ℝ] W₁) :
    ∃ E : AffineSubspace ℝ W₁, E ≠ ⊤ ∧
      ∀ p, p ∉ E → ∀ x, A x = p → Function.Surjective A.linear := by
  by_cases hA : Function.Surjective A.linear
  · exact ⟨⊥, bot_ne_top, fun _ _ _ _ => hA⟩
  · refine ⟨(⊤ : AffineSubspace ℝ V).map A, ?_, ?_⟩
    · intro h
      apply hA
      have hd := congrArg AffineSubspace.direction h
      rw [AffineSubspace.map_direction, AffineSubspace.direction_top,
        AffineSubspace.direction_top, Submodule.map_top] at hd
      exact LinearMap.range_eq_top.mp hd
    · intro p hp x hx
      exact absurd (AffineSubspace.mem_map.mpr ⟨x, AffineSubspace.mem_top ℝ V x, hx⟩) hp

omit [FiniteDimensional ℝ W₁] [FiniteDimensional ℝ W₂] in
theorem exists_ne_top_forall_fibre_mem (π : V →ₗ[ℝ] V') (A : V →ᵃ[ℝ] W₁) (B : V →ᵃ[ℝ] W₂)
    (hdim : finrank ℝ V + finrank ℝ (LinearMap.ker π) < finrank ℝ W₁ + finrank ℝ W₂)
    (p : W₁) (hp : ∀ x, A x = p → Function.Surjective A.linear) :
    ∃ F : AffineSubspace ℝ W₂, F ≠ ⊤ ∧
      ∀ x x', A x = p → π x = π x' → B x' ∈ F := by
  by_cases hx₀ : ∃ x₀, A x₀ = p
  · obtain ⟨x₀, hx₀⟩ := hx₀
    have hsurj : Function.Surjective A.linear := hp x₀ hx₀
    set K : Submodule ℝ V := LinearMap.ker A.linear ⊔ LinearMap.ker π with hK
    refine ⟨(AffineSubspace.mk' x₀ K).map B, ?_, ?_⟩
    · apply ne_top_of_finrank_direction_lt
      rw [AffineSubspace.map_direction, AffineSubspace.direction_mk']
      have h1 : finrank ℝ (K.map B.linear) ≤ finrank ℝ K := Submodule.finrank_map_le _ _
      have h2 : finrank ℝ K ≤
          finrank ℝ (LinearMap.ker A.linear) + finrank ℝ (LinearMap.ker π) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
      have h3 : finrank ℝ (LinearMap.range A.linear) + finrank ℝ (LinearMap.ker A.linear) =
          finrank ℝ V :=
        LinearMap.finrank_range_add_finrank_ker _
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h3
      omega
    · intro x x' hx hπ
      refine AffineSubspace.mem_map.mpr ⟨x', ?_, rfl⟩
      rw [AffineSubspace.mem_mk']
      have e : x' -ᵥ x₀ = (x' - x) + (x - x₀) := by rw [vsub_eq_sub]; abel
      rw [e]
      refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
      · rw [LinearMap.mem_ker, map_sub, hπ, sub_self]
      · rw [LinearMap.mem_ker, ← vsub_eq_sub, A.linearMap_vsub, hx, hx₀, vsub_self]
  · exact ⟨⊥, bot_ne_top, fun x _ hx _ => absurd ⟨x, hx⟩ hx₀⟩

theorem exists_points_fibres_disjoint (π : V →ₗ[ℝ] V')
    (hdim : finrank ℝ V + finrank ℝ (LinearMap.ker π) < finrank ℝ W₁ + finrank ℝ W₂)
    {α β : Type*} [Finite α] [Finite β] (A : α → V →ᵃ[ℝ] W₁) (B : β → V →ᵃ[ℝ] W₂)
    {O₁ : Set W₁} {O₂ : Set W₂} (hO₁ : IsOpen O₁) (hO₁ne : O₁.Nonempty)
    (hO₂ : IsOpen O₂) (hO₂ne : O₂.Nonempty) :
    ∃ p ∈ O₁, ∃ q ∈ O₂,
      ∀ a b (x x' : V), A a x = p → B b x' = q → π x ≠ π x' := by
  choose E hE hEsurj using fun a => exists_ne_top_surjective_of_notMem (W₁ := W₁) (A a)
  obtain ⟨p, hpO, hpE⟩ := exists_mem_open_forall_notMem E hE hO₁ hO₁ne
  choose F hF hFmem using fun ab : α × β =>
    exists_ne_top_forall_fibre_mem π (A ab.1) (B ab.2) hdim p (hEsurj ab.1 p (hpE ab.1))
  obtain ⟨q, hqO, hqF⟩ := exists_mem_open_forall_notMem F hF hO₂ hO₂ne
  refine ⟨p, hpO, q, hqO, fun a b x x' hx hx' hπ => hqF (a, b) ?_⟩
  rw [← hx']
  exact hFmem (a, b) x x' hx hπ

end

section

def projInit (i : ℕ) : (Fin (i + 1) → ℝ) →ₗ[ℝ] (Fin i → ℝ) :=
  LinearMap.funLeft ℝ ℝ Fin.castSucc

@[simp] theorem projInit_apply (i : ℕ) (z : Fin (i + 1) → ℝ) (j : Fin i) :
    projInit i z j = z j.castSucc := rfl

theorem projInit_eq_fun (i : ℕ) (z : Fin (i + 1) → ℝ) :
    projInit i z = fun j => z j.castSucc := rfl

theorem projInit_surjective (i : ℕ) : Function.Surjective (projInit i) :=
  LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castSucc_injective i)

theorem finrank_ker_projInit (i : ℕ) : finrank ℝ (LinearMap.ker (projInit i)) = 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (projInit i)
  rw [LinearMap.range_eq_top.mpr (projInit_surjective i), finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at h
  omega

theorem exists_points_fibres_disjoint_projInit (i m n : ℕ) (himn : i + 1 ≤ m + n)
    {α β : Type*} [Finite α] [Finite β]
    (A : α → (Fin (i + 1) → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (B : β → (Fin (i + 1) → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {O₁ : Set (EuclideanSpace ℝ (Fin (m + 1)))} {O₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hO₁ : IsOpen O₁) (hO₁ne : O₁.Nonempty) (hO₂ : IsOpen O₂) (hO₂ne : O₂.Nonempty) :
    ∃ p ∈ O₁, ∃ q ∈ O₂, ∀ a b (x x' : Fin (i + 1) → ℝ), A a x = p → B b x' = q →
      projInit i x ≠ projInit i x' := by
  have hdim : finrank ℝ (Fin (i + 1) → ℝ) + finrank ℝ (LinearMap.ker (projInit i)) <
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) + finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_ker_projInit, Module.finrank_fin_fun, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  exact exists_points_fibres_disjoint (projInit i) hdim A B hO₁ hO₁ne hO₂ hO₂ne

theorem exists_points_fibres_disjoint_castSucc (i m n : ℕ) (himn : i + 1 ≤ m + n)
    {α β : Type*} [Finite α] [Finite β]
    (A : α → (Fin (i + 1) → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (B : β → (Fin (i + 1) → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {O₁ : Set (EuclideanSpace ℝ (Fin (m + 1)))} {O₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hO₁ : IsOpen O₁) (hO₁ne : O₁.Nonempty) (hO₂ : IsOpen O₂) (hO₂ne : O₂.Nonempty) :
    ∃ p ∈ O₁, ∃ q ∈ O₂, ∀ a b (x x' : Fin (i + 1) → ℝ), A a x = p → B b x' = q →
      (fun j : Fin i => x j.castSucc) ≠ (fun j : Fin i => x' j.castSucc) :=
  exists_points_fibres_disjoint_projInit i m n himn A B hO₁ hO₁ne hO₂ hO₂ne

end

end AffineSubspaceAvoidance

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
