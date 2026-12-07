import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

open Module LinearMap

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.ExactSequenceRank

universe u v

variable {R : Type u} [CommRing R]

section

variable {M P Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

theorem finrank_range_add_finrank_ker [IsDomain R] [Module.Finite R M] (f : M →ₗ[R] P) :
    finrank R (range f) + finrank R (ker f) = finrank R M := by
  rw [← (quotKerEquivRange f).finrank_eq]
  exact (ker f).finrank_quotient_add_finrank

theorem finrank_prod_eq [IsDomain R] [Module.Finite R M] [Module.Finite R P] :
    finrank R (M × P) = finrank R M + finrank R P := by
  have h := finrank_range_add_finrank_ker (R := R) (LinearMap.snd R M P)
  rw [range_eq_top.mpr snd_surjective, finrank_top, ker_snd,
    ← (LinearEquiv.ofInjective (inl R M P) inl_injective).finrank_eq] at h
  omega

theorem finrank_range_of_surjective {f : M →ₗ[R] P} (hf : Function.Surjective f) :
    finrank R (range f) = finrank R P := by
  rw [range_eq_top.mpr hf, finrank_top]

theorem finrank_eq_finrank_range_add_finrank_range_of_exact [IsDomain R] [Module.Finite R P] (f : M →ₗ[R] P) (g : P →ₗ[R] Q) (h : range f = ker g) :
    finrank R P = finrank R (range f) + finrank R (range g) := by
  rw [h, add_comm]; exact (finrank_range_add_finrank_ker g).symm

theorem finite_of_exact_of_finite_range [Module.Finite R M] (f : M →ₗ[R] P) (g : P →ₗ[R] Q) (h : range f = ker g)
    [hg : Module.Finite R (range g)] : Module.Finite R P := by
  refine Module.Finite.of_fg_top (Submodule.fg_of_fg_map_of_fg_inf_ker g ?_ ?_)
  · rw [Submodule.map_top]; exact Module.Finite.iff_fg.mp hg
  · rw [top_inf_eq, ← h]; exact Module.Finite.iff_fg.mp inferInstance

theorem finite_middle_of_exact_of_wellFoundedSubmodules [IsNoetherianRing R] [Module.Finite R M] [Module.Finite R Q]
    (f : M →ₗ[R] P) (g : P →ₗ[R] Q) (h : range f = ker g) : Module.Finite R P :=
  haveI : Module.Finite R (range g) := Module.Finite.of_injective (range g).subtype Subtype.val_injective
  finite_of_exact_of_finite_range f g h

theorem subsingleton_of_exact [Subsingleton M] [Subsingleton Q] (f : M →ₗ[R] P) (g : P →ₗ[R] Q)
    (h : range f = ker g) : Subsingleton P := by
  refine ⟨fun x y => ?_⟩
  have hx : ∀ z : P, z ∈ ker g := fun z => by simp [mem_ker, Subsingleton.elim (g z) 0]
  have hr : ∀ z : P, z = 0 := fun z => by
    obtain ⟨a, ha⟩ := (h ▸ hx z : z ∈ range f); rw [← ha, Subsingleton.elim a 0, map_zero]
  rw [hr x, hr y]

end

section

variable (A B C : ℕ → Type v)
  [∀ k, AddCommGroup (A k)] [∀ k, Module R (A k)] [∀ k, AddCommGroup (B k)] [∀ k, Module R (B k)]
  [∀ k, AddCommGroup (C k)] [∀ k, Module R (C k)]

variable (R) in
def truncatedAlternatingRankSum (M : ℕ → Type v) [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] (N : ℕ) : ℤ :=
  (Finset.range N).sum fun k => (-1 : ℤ) ^ k * (finrank R (M k) : ℤ)

variable (f : ∀ k, A k →ₗ[R] B k) (g : ∀ k, B k →ₗ[R] C k) (d : ∀ k, C (k + 1) →ₗ[R] A k)

theorem truncatedAlternatingRankSum_sub_add_eq_zero_of_exact [IsDomain R] (N : ℕ)
    (hfg : ∀ k, k < N → range (f k) = ker (g k))
    (hdf : ∀ k, k < N → range (d k) = ker (f k))
    (hgd : ∀ k, k + 1 < N → range (g (k + 1)) = ker (d k))
    (hg0 : 0 < N → Function.Surjective (g 0))
    (finA : ∀ k, k < N → Module.Finite R (A k)) (finB : ∀ k, k < N → Module.Finite R (B k))
    (finC : ∀ k, k ≤ N → Module.Finite R (C k)) (hCN : finrank R (C N) = 0) :
    truncatedAlternatingRankSum R A N - truncatedAlternatingRankSum R B N + truncatedAlternatingRankSum R C N = 0 := by
  let e : ℕ → ℤ := fun k => match k with
    | 0 => 0
    | j + 1 => (finrank R (range (d j)) : ℤ)
  have key : ∀ k, k < N →
      (finrank R (A k) : ℤ) - finrank R (B k) + finrank R (C k) = e k + e (k + 1) := by
    intro k hk
    haveI := finA k hk; haveI := finB k hk; haveI := finC k hk.le
    have hA : finrank R (A k) = finrank R (range (f k)) + finrank R (range (d k)) := by
      have h := finrank_range_add_finrank_ker (f k)
      rw [← hdf k hk] at h
      omega
    have hB : finrank R (B k) = finrank R (range (f k)) + finrank R (range (g k)) :=
      finrank_eq_finrank_range_add_finrank_range_of_exact (f k) (g k) (hfg k hk)
    have hC : (finrank R (C k) : ℤ) = finrank R (range (g k)) + e k := by
      cases k with
      | zero => simp [e, finrank_range_of_surjective (hg0 hk)]
      | succ j =>
        have h := finrank_range_add_finrank_ker (d j)
        rw [← hgd j hk] at h
        simp only [e]; omega
    simp only [e] at hC ⊢
    omega
  have hsum : truncatedAlternatingRankSum R A N - truncatedAlternatingRankSum R B N + truncatedAlternatingRankSum R C N =
      (Finset.range N).sum (fun k => (-1 : ℤ) ^ k * e k - (-1 : ℤ) ^ (k + 1) * e (k + 1)) := by
    simp only [truncatedAlternatingRankSum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [pow_succ, ← mul_sub, ← mul_add, key k (Finset.mem_range.1 hk)]
    ring
  rw [hsum, Finset.sum_range_sub']
  cases N with
  | zero => simp
  | succ j =>
    haveI := finC (j + 1) le_rfl
    have h0 : finrank R (range (d j)) = 0 :=
      Nat.eq_zero_of_le_zero ((LinearMap.finrank_range_le (d j)).trans hCN.le)
    simp [e, h0]

end

section

open CategoryTheory CategoryTheory.Limits

theorem finrank_biprod [IsDomain R] (M N : ModuleCat.{v} R) [Module.Finite R M] [Module.Finite R N] :
    finrank R ((M ⊞ N : ModuleCat.{v} R) : Type v) = finrank R M + finrank R N := by
  rw [(ModuleCat.biprodIsoProd M N).toLinearEquiv.finrank_eq]
  exact finrank_prod_eq

theorem finite_biprod (M N : ModuleCat.{v} R) [Module.Finite R M] [Module.Finite R N] :
    Module.Finite R ((M ⊞ N : ModuleCat.{v} R) : Type v) :=
  Module.Finite.equiv (ModuleCat.biprodIsoProd M N).toLinearEquiv.symm

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.ExactSequenceRank

end
