import FourManifoldQuotient.CellHolonomy.FourSphereRecognitionHypotheses
import FourManifoldQuotient.CellHolonomy.CofiberHomologyConnectivity

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open scoped Topology Topology.Homotopy

namespace FourManifoldQuotient

namespace FourSphereHomotopyType

open ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy ClassicalDifferentialTopology.ClassicalTopology.SingularHomology RelCWComplex

theorem homotopyEquiv_unitSphere_four_of_homology (X : Type) [TopologicalSpace X] (C : Type) [TopologicalSpace C] [T2Space C]
    [Topology.CWComplex (Set.univ : Set C)] [Topology.RelCWComplex.Finite (Set.univ : Set C)]
    (hXC : Nonempty (ContinuousMap.HomotopyEquiv X C)) (hsc : SimplyConnectedSpace X)
    (hvan : ∀ k, 1 ≤ k → k ≤ 3 → Subsingleton (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology X k))
    (h4 : Nonempty (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology X 4 ≅ ModuleCat.of ℤ ℤ))
    (hhigh : ∀ k, 5 ≤ k → Subsingleton (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology X k)) :
    Nonempty (ContinuousMap.HomotopyEquiv X (unitSphere 4)) := by
  have hAH := bijective_homotopyGroupToIntegralHomology_of_connected
  have hCH := cofiberReducedHomologyVanishes
  obtain ⟨e⟩ := hXC
  obtain ⟨e4⟩ := h4
  haveI : SimplyConnectedSpace C := CellAttachmentCofiber.simplyConnectedSpace_of_homotopyEquiv e
  have hHC : ∀ k, singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of C) k ≅ ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology X k :=
    fun k => (singularHomologyIsoOfHomotopyEquiv (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) e k).symm
  have hCvan : ∀ k, 1 ≤ k → k ≤ 3 →
      IsZero (singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of C) k) := fun k h1 h3 =>
    (@ModuleCat.isZero_of_subsingleton _ _ _ (hvan k h1 h3)).of_iso (hHC k)
  have hChigh : ∀ k, 5 ≤ k → IsZero (singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of C) k) :=
    fun k hk => (@ModuleCat.isZero_of_subsingleton _ _ _ (hhigh k hk)).of_iso (hHC k)
  have h1 : IsNConnected C 1 := isNConnected_one_iff.mpr ⟨inferInstance, inferInstance⟩
  have h2 : IsNConnected C 2 := isNConnected_add_two_of_isZero_homology hAH C 0 h1 (hCvan 2 (by norm_num) (by norm_num))
  have h3 : IsNConnected C 3 := isNConnected_add_two_of_isZero_homology hAH C 1 h2 (hCvan 3 (by norm_num) (by norm_num))
  haveI : PathConnectedSpace C := h1.pathConnectedSpace
  haveI : CompactSpace C := compactSpace_of_finite
  obtain ⟨c, hbij⟩ := (hAH C 2 h3).1
  have e4C : ModuleCat.of ℤ ℤ ≅ singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of C) 4 :=
    e4.symm ≪≫ (hHC 4).symm
  obtain ⟨g, -, hgiso⟩ := exists_sphereMap_isIso_singularHomologyMap 3 c hbij.2 e4C
  obtain ⟨g', hcell, hgg'⟩ := exists_isCellular_homotopic g
  have hg'iso : IsIso (singularHomologyMap (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.ofHom g') 4) := by
    rw [← singularHomologyMap_eq_of_homotopic (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) hgg' 4]; exact hgiso
  have hfact : ∀ y, g' y ∈ (skeletonLT (univ : Set C) ((4 + 1 : ℕ) : ℕ∞) : Set C) := fun y =>
    hcell 5 ⟨y, mem_skeletonLT_unitSphere 4 y, rfl⟩
  haveI : Fact (∀ y, g' y ∈ (skeletonLT (univ : Set C) ((4 + 1 : ℕ) : ℕ∞) : Set C)) := ⟨hfact⟩
  have hQH : ∀ k, k ≠ 0 →
      IsZero (singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of (CellAttachmentCofiber.Cofiber g')) k) :=
    hCH C 4 g' hg'iso (by norm_num) (fun k hk0 hk4 => by
      rcases Nat.lt_or_ge k 5 with hk | hk
      · exact hCvan k (by omega) (by omega)
      · exact hChigh k hk)
  haveI : SimplyConnectedSpace (CellAttachmentCofiber.Cofiber g') := CellAttachmentCofiber.simplyConnectedSpace_cofiber g' (by norm_num)
  have hQπ : ∀ (k : ℕ) (q : CellAttachmentCofiber.Cofiber g'), Subsingleton (π_ (k + 1) (CellAttachmentCofiber.Cofiber g') q) :=
    subsingleton_pi_of_acyclic hAH (CellAttachmentCofiber.Cofiber g') hQH
  have hwe' : IsWeakHomotopyEquiv g' := CofiberWeakHomotopyEquiv.isWeakHomotopyEquiv_of_subsingleton_homotopyGroup_cofiber g' (by norm_num) hQπ
  have hwe : IsWeakHomotopyEquiv g := hwe'.of_homotopic hgg'.symm
  obtain ⟨E, -⟩ := exists_homotopyEquiv_toFun_eq g hwe
  exact ⟨e.trans E.symm⟩

end FourSphereHomotopyType

theorem homotopyEquivFourSphereOfHomology : HomotopyEquivFourSphereOfHomology := by
  intro X _ C _ _ _ _ hXC hsc hvan h4 hhigh
  exact FourSphereHomotopyType.homotopyEquiv_unitSphere_four_of_homology X C hXC hsc hvan h4 hhigh

end FourManifoldQuotient
