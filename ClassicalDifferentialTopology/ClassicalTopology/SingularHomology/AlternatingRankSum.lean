import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.HomotopyInvariance
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.ExactSequenceRank
import ClassicalDifferentialTopology.HomologyAndMappingTori.IntegralHomology

open CategoryTheory ClassicalDifferentialTopology.HomologyAndMappingTori

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']

def truncatedAlternatingRankSum (Y : Type) [TopologicalSpace Y] (N : ℕ) : ℤ :=
  (Finset.range N).sum fun k => (-1 : ℤ) ^ k * Module.finrank ℤ (integralHomology Y k)

structure FiniteHomologyVanishingAbove (Y : Type) [TopologicalSpace Y] (d : ℕ) : Prop where
  module_finite : ∀ k, Module.Finite ℤ (integralHomology Y k)
  subsingleton_of_lt : ∀ k, d < k → Subsingleton (integralHomology Y k)

theorem truncatedAlternatingRankSum_succ (Y : Type) [TopologicalSpace Y] (N : ℕ) :
    truncatedAlternatingRankSum Y (N + 1) = truncatedAlternatingRankSum Y N + (-1 : ℤ) ^ N * (Module.finrank ℤ (integralHomology Y N) : ℤ) := by
  simp [truncatedAlternatingRankSum, Finset.sum_range_succ]

theorem truncatedAlternatingRankSum_eq_algebraicSum (Y : Type) [TopologicalSpace Y] (N : ℕ) :
    truncatedAlternatingRankSum Y N = ExactSequenceRank.truncatedAlternatingRankSum ℤ (fun k => integralHomology Y k) N := rfl

theorem integralHomology_eq (Y : Type) [TopologicalSpace Y] (k : ℕ) :
    integralHomology Y k = singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of Y) k := rfl

theorem FiniteHomologyVanishingAbove.of_iso {d : ℕ} (h : FiniteHomologyVanishingAbove Y d) (e : ∀ k, integralHomology Y k ≅ integralHomology Y' k) : FiniteHomologyVanishingAbove Y' d where
  module_finite k := haveI := h.module_finite k; Module.Finite.equiv (e k).toLinearEquiv
  subsingleton_of_lt k hk := haveI := h.subsingleton_of_lt k hk; (e k).toLinearEquiv.symm.injective.subsingleton

theorem truncatedAlternatingRankSum_congr_of_iso (e : ∀ k, integralHomology Y k ≅ integralHomology Y' k) (N : ℕ) : truncatedAlternatingRankSum Y N = truncatedAlternatingRankSum Y' N := by
  simp only [truncatedAlternatingRankSum, fun k => (e k).toLinearEquiv.finrank_eq]

theorem FiniteHomologyVanishingAbove.of_homeomorph {d : ℕ} (h : FiniteHomologyVanishingAbove Y d) (e : Y ≃ₜ Y') : FiniteHomologyVanishingAbove Y' d :=
  h.of_iso fun k => singularHomologyIsoOfHomeomorph (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) e k

theorem FiniteHomologyVanishingAbove.of_homotopyEquiv {d : ℕ} (h : FiniteHomologyVanishingAbove Y d) (e : ContinuousMap.HomotopyEquiv Y Y') :
    FiniteHomologyVanishingAbove Y' d :=
  h.of_iso fun k => singularHomologyIsoOfHomotopyEquiv (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) e k

theorem truncatedAlternatingRankSum_congr_homeomorph (e : Y ≃ₜ Y') (N : ℕ) : truncatedAlternatingRankSum Y N = truncatedAlternatingRankSum Y' N :=
  truncatedAlternatingRankSum_congr_of_iso (fun k => singularHomologyIsoOfHomeomorph (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) e k) N

theorem truncatedAlternatingRankSum_congr_homotopyEquiv (e : ContinuousMap.HomotopyEquiv Y Y') (N : ℕ) :
    truncatedAlternatingRankSum Y N = truncatedAlternatingRankSum Y' N :=
  truncatedAlternatingRankSum_congr_of_iso (fun k => singularHomologyIsoOfHomotopyEquiv (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) e k) N

namespace FiniteHomologyVanishingAbove

variable {d : ℕ}

theorem mono (h : FiniteHomologyVanishingAbove Y d) {d' : ℕ} (hd : d ≤ d') : FiniteHomologyVanishingAbove Y d' :=
  ⟨h.module_finite, fun k hk => h.subsingleton_of_lt k (lt_of_le_of_lt hd hk)⟩

theorem finrank_eq_zero (h : FiniteHomologyVanishingAbove Y d) {k : ℕ} (hk : d < k) : Module.finrank ℤ (integralHomology Y k) = 0 :=
  haveI := h.subsingleton_of_lt k hk; Module.finrank_zero_of_subsingleton

theorem truncatedAlternatingRankSum_eq_of_lt (h : FiniteHomologyVanishingAbove Y d) {N M : ℕ} (hN : d < N) (hM : d < M) : truncatedAlternatingRankSum Y N = truncatedAlternatingRankSum Y M := by
  suffices key : ∀ n, truncatedAlternatingRankSum Y (d + 1 + n) = truncatedAlternatingRankSum Y (d + 1) by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hN)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hM)
    rw [key a, key b]
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, truncatedAlternatingRankSum_succ, ih, h.finrank_eq_zero (by omega)]; simp

end FiniteHomologyVanishingAbove

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

end
