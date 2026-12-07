import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToHomologyHom
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ExactLadder
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section

open CategoryTheory
open scoped Topology Topology.Homotopy unitInterval

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

abbrev intModuleCat : Type 1 := ModuleCat.{0} ℤ
abbrev intCoefficients : intModuleCat := ModuleCat.of ℤ ℤ

theorem bijective_homotopyGroupToIntegralHomology_of_pair {Y : Type} [TopologicalSpace Y] (A : Set Y) (y₀ : Y) (hy : y₀ ∈ A)
    (m : ℕ)
    (hrel0 : ∀ b : RelativeHomotopyGroup (m + 1) Y A y₀ hy, b = ⟦GenLoop.const⟧)
    (hH0 : Limits.IsZero (relativeSingularHomology intModuleCat intCoefficients (subspaceInclusion (TopCat.of Y) A) (m + 2)))
    (hA : Function.Bijective
      (homotopyGroupToIntegralHomology (m + 2) (Nat.succ_pos _) : π_ (m + 2) (↥A) ⟨y₀, hy⟩ → singularHomology intModuleCat intCoefficients (TopCat.of ↥A) (m + 2)))
    (h1 : Function.Surjective
      (relativeHomotopyToIntegralHomology hy (m + 2) : RelativeHomotopyGroup (m + 2) Y A y₀ hy →
        relativeSingularHomology intModuleCat intCoefficients (subspaceInclusion (TopCat.of Y) A) (m + 3))) :
    Function.Bijective
      (homotopyGroupToIntegralHomology (m + 2) (Nat.succ_pos _) : π_ (m + 2) Y y₀ → singularHomology intModuleCat intCoefficients (TopCat.of Y) (m + 2)) := by
  have hi := subspaceInclusion_injective (TopCat.of Y) A
  refine bijective_of_exact_ladder
    (P₁ := RelativeHomotopyGroup (m + 2) Y A y₀ hy) (PA := π_ (m + 2) (↥A) ⟨y₀, hy⟩) (PY := π_ (m + 2) Y y₀)
    (d := RelativeHomotopyGroup.boundaryMap) (i := RelativeHomotopyGroup.inclusionMap hy)
    (d' := fun s => (pairConnectingHom intModuleCat intCoefficients (subspaceInclusion (TopCat.of Y) A) hi (m + 3) (m + 2) rfl).hom s)
    (i' := fun c => (singularHomologyMap intModuleCat intCoefficients (subspaceInclusion (TopCat.of Y) A) (m + 2)).hom c)
    (h₁ := relativeHomotopyToIntegralHomology hy (m + 2))
    (hA := homotopyGroupToIntegralHomology (m + 2) (Nat.succ_pos _)) (hY := homotopyGroupToIntegralHomology (m + 2) (Nat.succ_pos _))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h1 hA
  · exact fun a b => homotopyGroupToIntegralHomology_mul (m + 1) a b
  · exact fun a b => homotopyGroupToIntegralHomology_mul (m + 1) a b
  · intro r
    rw [HomotopyGroup.one_def]
    exact RelativeHomotopyGroup.inclusionMap_boundaryMap r
  · intro a
    have : RelativeHomotopyGroup.absoluteToRelative hy a = ⟦GenLoop.const⟧ := hrel0 _
    exact (RelativeHomotopyGroup.absoluteToRelative_eq_const_iff_exists_inclusionMap_eq a).mp this
  · intro c hc
    have hex := (exact_pairConnectingHom_singularHomologyMap intModuleCat intCoefficients (subspaceInclusion (TopCat.of Y) A) hi (m + 3) (m + 2) rfl)
    rw [ShortComplex.moduleCat_exact_iff] at hex
    exact hex c hc
  · intro w
    have hex := (exact_singularHomologyMap_toRelativeSingularHomology intModuleCat intCoefficients (subspaceInclusion (TopCat.of Y) A) hi (m + 2))
    rw [ShortComplex.moduleCat_exact_iff] at hex
    have hz : toRelativeSingularHomology intModuleCat intCoefficients (subspaceInclusion (TopCat.of Y) A) (m + 2) = 0 := hH0.eq_of_tgt _ _
    exact hex w (by change (toRelativeSingularHomology intModuleCat intCoefficients (subspaceInclusion (TopCat.of Y) A) (m + 2)).hom w = 0; rw [hz]; rfl)
  · intro r
    exact (pairConnectingHom_relativeHomotopyToIntegralHomology hy (m + 1) r).symm
  · intro a
    exact homotopyGroupToIntegralHomology_map (m + 2) (Nat.succ_pos _) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, Y)) a

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
