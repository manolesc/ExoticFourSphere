import FourManifoldQuotient.CellHolonomy.FourSphereRecognitionHypotheses
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ConnectedHomotopyHomologyIsoStatement
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CofiberWeakHomotopyEquiv
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CellAttachmentCofiberHomology
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.WeakEquivalenceHomotopyEquivalence
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SphereCWComplex
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToCellularMap
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SphereMapOfHomologyGenerator
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToHomologyInvariance
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SkeletalHomotopyHomologyComparison

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open scoped Topology Topology.Homotopy

namespace FourManifoldQuotient

namespace FourSphereHomotopyType

open ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy ClassicalDifferentialTopology.ClassicalTopology.SingularHomology RelCWComplex

def CofiberReducedHomologyVanishes : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)]
    [RelCWComplex.Finite (univ : Set W)] (n : ℕ) (g : C(unitSphere n, W)),
    IsIso (singularHomologyMap (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.ofHom g) n) → 1 ≤ n →
    (∀ k, k ≠ 0 → k ≠ n → IsZero (singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of W) k)) →
    ∀ k, k ≠ 0 → IsZero (singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of (CellAttachmentCofiber.Cofiber g)) k)

lemma subsingleton_of_isZero (M : ModuleCat.{0} ℤ) (h : IsZero M) : Subsingleton M := by
  refine ⟨fun a b => ?_⟩
  have h1 : (𝟙 M : M ⟶ M) = 0 := h.eq_of_src _ _
  have ha : a = 0 := by simpa using congrArg (fun f : M ⟶ M => f.hom a) h1
  have hb : b = 0 := by simpa using congrArg (fun f : M ⟶ M => f.hom b) h1
  rw [ha, hb]

lemma subsingleton_pi_of_pathConnected {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (n : ℕ)
    {x : X} (h : Subsingleton (π_ (n + 1) X x)) (x' : X) : Subsingleton (π_ (n + 1) X x') :=
  (homotopyGroupTransport n (PathConnectedSpace.somePath x x')).toEquiv.symm.subsingleton

theorem isNConnected_add_two_of_isZero_homology (hAH : HomotopyGroupHomologyIsoOfConnected) (X : Type) [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)] (m : ℕ) (h : IsNConnected X (m + 1))
    (hH : IsZero (singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of X) (m + 2))) :
    IsNConnected X (m + 2) := by
  haveI := h.pathConnectedSpace
  obtain ⟨x, hbij⟩ := (hAH X m h).1
  haveI := subsingleton_of_isZero _ hH
  have hx : Subsingleton (π_ (m + 2) X x) := hbij.1.subsingleton
  refine ⟨inferInstance, fun k hk x' => ?_⟩
  rcases Nat.lt_or_ge k (m + 1) with hk' | hk'
  · exact h.subsingleton_homotopyGroup_of_lt hk' x'
  · obtain rfl : k = m + 1 := by omega
    exact subsingleton_pi_of_pathConnected (m + 1) hx x'

theorem subsingleton_pi_of_acyclic (hAH : HomotopyGroupHomologyIsoOfConnected) (X : Type) [TopologicalSpace X]
    [T2Space X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)] [SimplyConnectedSpace X]
    (hH : ∀ k, k ≠ 0 → IsZero (singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of X) k))
    (k : ℕ) (x : X) : Subsingleton (π_ (k + 1) X x) := by
  have hconn : ∀ m, IsNConnected X (m + 1) := by
    intro m
    induction m with
    | zero => exact isNConnected_one_iff.mpr ⟨inferInstance, inferInstance⟩
    | succ m ih => exact isNConnected_add_two_of_isZero_homology hAH X m ih (hH (m + 2) (by omega))
  exact (hconn k).subsingleton_homotopyGroup_of_lt (Nat.lt_succ_self k) x

lemma mem_skeletonLT_unitSphere (n : ℕ) (y : unitSphere n) :
    y ∈ (skeletonLT (univ : Set (unitSphere n)) ((n + 1 : ℕ) : ℕ∞) : Set (unitSphere n)) := by
  have hy : y ∈ ⋃ (m : ℕ) (j : cell (univ : Set (unitSphere n)) m), closedCell m j := by
    rw [CWComplex.union]; exact mem_univ y
  obtain ⟨m, j, hj⟩ := by simpa only [mem_iUnion] using hy
  have hm := eq_zero_or_eq_of_cell_unitSphere n j
  have h1 := RelCWComplex.closedCell_subset_skeletonLT m j hj
  refine RelCWComplex.skeletonLT_mono ?_ h1
  rcases hm with rfl | rfl
  · exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  · exact le_rfl

theorem cofiberReducedHomologyVanishes : CofiberReducedHomologyVanishes :=
  fun W _ _ _ _ n g hg hn hC k hk => by
    haveI := hg
    exact CellAttachmentCofiber.isZero_singularHomology_cofiber g _ _ hn hC k hk

end FourSphereHomotopyType

end FourManifoldQuotient
