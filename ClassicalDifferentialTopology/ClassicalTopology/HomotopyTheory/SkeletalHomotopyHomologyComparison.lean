import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.PairHomotopyHomologyComparison
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CellularHomologyGenerators
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SkeletonPairConnectivity
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeGenLoopOfBoundaryMap
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SkeletonHomology
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SkeletonCellCollapse
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SphereHomotopyToHomology
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeGenLoopConstructions
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.AdjunctionSpaceCWStructure
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ConnectedHomotopyHomologyIsoStatement
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToHomologyInvariance
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HemisphereWeakHomotopyEquiv
import Mathlib.Analysis.Normed.Module.Connected
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology RelCWComplex
open scoped Topology Topology.Homotopy unitInterval

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

attribute [local instance] Abelian.hasFiniteBiproducts

namespace SkeletonHomotopyHomology

variable (Z : Type) [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)]
  [RelCWComplex.Finite (univ : Set Z)] (m : ℕ)

abbrev topSkeleton : Type := ↥(cellularSkeleton Z (m + 3 + 1))
abbrev penultimateSkeleton : Set (topSkeleton Z m) := lowerSkeleton Z (m + 3)

theorem surjective_relativeHomotopyToIntegralHomology_skeleton (d : ℕ) {y₀ : ↥(cellularSkeleton Z (d + 2 + 1))} (hy₀ : y₀ ∈ lowerSkeleton Z (d + 2))
    (hApc : IsPathConnected (lowerSkeleton Z (d + 2))) :
    Function.Surjective (relativeHomotopyToIntegralHomology hy₀ (d + 1) :
      RelativeHomotopyGroup (d + 1) (↥(cellularSkeleton Z (d + 2 + 1))) (lowerSkeleton Z (d + 2)) y₀ hy₀ →
        relativeSingularHomology intModuleCat intCoefficients (subspaceInclusion (skeletonTopCat Z (d + 2 + 1)) (lowerSkeleton Z (d + 2))) (d + 2)) := by
  classical
  let G := relativeHomotopyToIntegralHomologyAddHom hy₀ d
  have hgen : ∀ β : cell (univ : Set Z) (d + 2),
      (cellClass Z (d + 2) β intModuleCat intCoefficients).hom (1 : ℤ) ∈ G.range := by
    intro β
    obtain ⟨Φ', hΦ', hhom⟩ := exists_relativeGenLoop_homotopicWith_of_mapsTo_boundary hApc hy₀ (n := d + 1)
      (cubeCharacteristicMap Z (d + 2) β) (cubeCharacteristicMap_mapsTo_lowerSkeleton Z (d + 2) β)
    refine ⟨Additive.ofMul (RelativeHomotopyGroup.mk ⟨Φ', hΦ'⟩), ?_⟩
    change relativeHomotopyToIntegralHomology hy₀ (d + 1) (RelativeHomotopyGroup.mk ⟨Φ', hΦ'⟩) = _
    rw [relativeHomotopyToIntegralHomology, relativeHomotopyToHomology_mk, relativeLoopHomologyClass_eq_comp]
    have : relativeGenLoopRelativeHomologyMap intModuleCat intCoefficients hy₀ (d + 1) ⟨Φ', hΦ'⟩ (d + 2) = characteristicRelativeHomologyMap Z (d + 2) β intModuleCat intCoefficients (d + 2) :=
      relativeSingularHomologyMapOfMapsTo_eq_of_homotopicWith intModuleCat intCoefficients _ _ _ _ hhom.symm (d + 2)
    rw [this]
  haveI : Fintype (cell (univ : Set Z) (d + 2)) := Fintype.ofFinite _
  intro x
  let e := cellClassesIso Z (d + 2) intModuleCat intCoefficients
  let v := e.inv.hom x
  have h1 : x = e.hom.hom v := by
    change x = (e.inv ≫ e.hom).hom x
    rw [e.inv_hom_id]; rfl
  have hv : v = ∑ β, (biproduct.ι (fun _ : cell (univ : Set Z) (d + 2) => intCoefficients) β).hom
      ((biproduct.π (fun _ : cell (univ : Set Z) (d + 2) => intCoefficients) β).hom v) := by
    have := biproduct.total (f := fun _ : cell (univ : Set Z) (d + 2) => intCoefficients)
    have h := congrArg (fun φ => φ.hom v) this
    simp only [ModuleCat.hom_sum, LinearMap.coe_sum, Finset.sum_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h
    exact h.symm
  have hx : x = ∑ β, (biproduct.π (fun _ : cell (univ : Set Z) (d + 2) => intCoefficients) β).hom v •
      (cellClass Z (d + 2) β intModuleCat intCoefficients).hom (1 : ℤ) := by
    rw [h1]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hc : (biproduct.ι (fun _ : cell (univ : Set Z) (d + 2) => intCoefficients) β ≫ e.hom) =
        cellClass Z (d + 2) β intModuleCat intCoefficients := biproductInclusion_comp_cellClassesIso_hom Z (d + 2) intModuleCat intCoefficients β
    set c : ℤ := (biproduct.π (fun _ : cell (univ : Set Z) (d + 2) => intCoefficients) β).hom v
    calc e.hom.hom ((biproduct.ι (fun _ => intCoefficients) β).hom c)
        = (biproduct.ι (fun _ : cell (univ : Set Z) (d + 2) => intCoefficients) β ≫ e.hom).hom c := rfl
      _ = (cellClass Z (d + 2) β intModuleCat intCoefficients).hom c := by rw [hc]
      _ = (cellClass Z (d + 2) β intModuleCat intCoefficients).hom (c • (1 : ℤ)) := by rw [smul_eq_mul, mul_one]
      _ = c • (cellClass Z (d + 2) β intModuleCat intCoefficients).hom (1 : ℤ) := map_zsmul _ _ _
  have hmem : x ∈ G.range := by
    rw [hx]
    exact AddSubgroup.sum_mem _ fun β _ => AddSubgroup.zsmul_mem _ (hgen β) _
  obtain ⟨a, ha⟩ := hmem
  exact ⟨a.toMul, ha⟩

variable (i₀ : cell (univ : Set Z) 0) (h0 : ∀ i : cell (univ : Set Z) 0, i = i₀)
  (hlow : ∀ k, 1 ≤ k → k ≤ m + 1 → IsEmpty (cell (univ : Set Z) k))

def basepoint : Z := map 0 i₀ 0

omit [RelCWComplex.Finite (univ : Set Z)] in
lemma basepoint_mem_skeletonLT (k : ℕ) : basepoint Z i₀ ∈ (skeletonLT (univ : Set Z) ((k + 1 : ℕ) : ℕ∞) : Set Z) := by
  have h : basepoint Z i₀ ∈ closedCell 0 i₀ := by
    rw [RelCWComplex.closedCell_zero_eq_singleton, Set.mem_singleton_iff, basepoint]
    congr 1; exact Subsingleton.elim _ _
  exact (closedCell_subset_skeletonLT 0 i₀).trans (skeletonLT_mono (by exact_mod_cast Nat.succ_pos k)) h

omit [RelCWComplex.Finite (univ : Set Z)] in
lemma map_zero_eq_basepoint : map 0 i₀ ![] = basepoint Z i₀ := by
  rw [basepoint]; congr 1; exact Subsingleton.elim _ _

omit [RelCWComplex.Finite (univ : Set Z)] in
lemma basepoint_mem_skeleton (k : ℕ) : basepoint Z i₀ ∈ cellularSkeleton Z (k + 1) := basepoint_mem_skeletonLT Z i₀ k

abbrev topSkeletonBasepoint : topSkeleton Z m := ⟨basepoint Z i₀, basepoint_mem_skeleton Z i₀ (m + 3)⟩

lemma topSkeletonBasepoint_mem_penultimateSkeleton : topSkeletonBasepoint Z m i₀ ∈ penultimateSkeleton Z m := basepoint_mem_skeleton Z i₀ (m + 2)

theorem bijective_topSkeleton_of_bijective_penultimateSkeleton (hApc : IsPathConnected (penultimateSkeleton Z m))
    (hbouq : Function.Bijective
      (homotopyGroupToIntegralHomology (m + 2) (Nat.succ_pos _) : π_ (m + 2) (↥(penultimateSkeleton Z m)) ⟨topSkeletonBasepoint Z m i₀, topSkeletonBasepoint_mem_penultimateSkeleton Z m i₀⟩ → _)) :
    Function.Bijective
      (homotopyGroupToIntegralHomology (m + 2) (Nat.succ_pos _) : π_ (m + 2) (topSkeleton Z m) (topSkeletonBasepoint Z m i₀) → singularHomology intModuleCat intCoefficients (TopCat.of (topSkeleton Z m)) (m + 2)) := by
  refine bijective_homotopyGroupToIntegralHomology_of_pair (penultimateSkeleton Z m) (topSkeletonBasepoint Z m i₀) (topSkeletonBasepoint_mem_penultimateSkeleton Z m i₀) m ?_ ?_ hbouq
    (surjective_relativeHomotopyToIntegralHomology_skeleton Z (m + 1) (topSkeletonBasepoint_mem_penultimateSkeleton Z m i₀) hApc)
  · intro b
    exact relativeHomotopyGroup_skeleton_succ_eq_const (m + 2) (m + 1) le_rfl (topSkeletonBasepoint Z m i₀) (topSkeletonBasepoint_mem_penultimateSkeleton Z m i₀) b
  · exact isZero_relativeSingularHomology_lowerSkeleton Z (m + 3) intModuleCat intCoefficients (m + 2) (by omega)

theorem bijective_homotopyGroupToIntegralHomology_of_penultimate (hApc : IsPathConnected (penultimateSkeleton Z m))
    (hbouq : Function.Bijective
      (homotopyGroupToIntegralHomology (m + 2) (Nat.succ_pos _) : π_ (m + 2) (↥(penultimateSkeleton Z m)) ⟨topSkeletonBasepoint Z m i₀, topSkeletonBasepoint_mem_penultimateSkeleton Z m i₀⟩ → _)) :
    Function.Bijective
      (homotopyGroupToIntegralHomology (m + 2) (Nat.succ_pos _) : π_ (m + 2) Z (basepoint Z i₀) → singularHomology intModuleCat intCoefficients (TopCat.of Z) (m + 2)) := by
  have hY := bijective_topSkeleton_of_bijective_penultimateSkeleton Z m i₀ hApc hbouq
  have ha0 : basepoint Z i₀ ∈ (skeletonLT (univ : Set Z) 1 : Set Z) := by exact_mod_cast basepoint_mem_skeletonLT Z i₀ 0
  have hπ := HomotopyGroup.bijective_map_inclusion_skeletonLT (Y := Z) ha0 (m + 3 + 1) (by omega) (k := m + 2) (by omega)
  haveI := isIso_singularHomologyMap_skeleton_val Z intModuleCat intCoefficients (m + 3 + 1) (m + 2) (by omega)
  have hH : Function.Bijective ((singularHomologyMap intModuleCat intCoefficients (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(cellularSkeleton Z (m + 3 + 1)), Z))) (m + 2)).hom) :=
    (asIso (singularHomologyMap intModuleCat intCoefficients (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(cellularSkeleton Z (m + 3 + 1)), Z))) (m + 2))).toLinearEquiv.bijective
  refine bijective_of_comm_square (E := HomotopyGroup.map (N := Fin (m + 2)) (x := topSkeletonBasepoint Z m i₀)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(cellularSkeleton Z (m + 3 + 1)), Z))) ?_ hY ?_ hH
  · intro a; exact homotopyGroupToIntegralHomology_map (m + 2) (Nat.succ_pos _) _ a
  · exact hπ.2

include h0 hlow in
theorem isZero_singularHomology_of_le (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m + 1) : IsZero (singularHomology intModuleCat intCoefficients (TopCat.of Z) k) := by
  rcases Nat.lt_or_ge k (m + 1) with hlt | hge
  · haveI := isIso_singularHomologyMap_skeleton_val Z intModuleCat intCoefficients (k + 2) k (by omega)
    have hpt := isZero_singularHomology_skeleton_of_isEmpty_cell Z intModuleCat intCoefficients i₀ h0 (k + 1)
      (fun j hj1 hj => hlow j hj1 (by omega)) k (by omega)
    exact hpt.of_iso (asIso (singularHomologyMap intModuleCat intCoefficients (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(cellularSkeleton Z (k + 2)), Z))) k)).symm
  · have hkm : k = m + 1 := le_antisymm hk hge
    subst hkm
    haveI := isIso_singularHomologyMap_skeleton_val Z intModuleCat intCoefficients (m + 2 + 1) (m + 1) (by omega)
    have hpt := isZero_singularHomology_skeleton_of_isEmpty_cell Z intModuleCat intCoefficients i₀ h0 (m + 1) hlow (m + 1) (by omega)
    have hex := exact_singularHomologyMap_toRelativeSingularHomology intModuleCat intCoefficients (subspaceInclusion (skeletonTopCat Z (m + 2 + 1)) (lowerSkeleton Z (m + 2)))
      (subspaceInclusion_injective _ _) (m + 1)
    have hz : IsZero (relativeSingularHomology intModuleCat intCoefficients (subspaceInclusion (skeletonTopCat Z (m + 2 + 1)) (lowerSkeleton Z (m + 2))) (m + 1)) :=
      isZero_relativeSingularHomology_lowerSkeleton Z (m + 2) intModuleCat intCoefficients (m + 1) (by omega)
    haveI hepi := hex.epi_f (hz.eq_of_tgt _ _)
    have hA0 : IsZero (singularHomology intModuleCat intCoefficients (TopCat.of ↥(lowerSkeleton Z (m + 2))) (m + 1)) :=
      hpt.of_iso (singularHomologyIsoOfHomeomorph intModuleCat intCoefficients (preimageValHomeomorph (skeleton_subset_skeleton_succ Z (m + 2))) (m + 1))
    have hsk : IsZero (singularHomology intModuleCat intCoefficients (skeletonTopCat Z (m + 2 + 1)) (m + 1)) :=
      IsZero.of_epi (inclusionHomologyMap intModuleCat intCoefficients (subspaceInclusion (skeletonTopCat Z (m + 2 + 1)) (lowerSkeleton Z (m + 2))) (m + 1)) hA0
    exact hsk.of_iso (asIso (singularHomologyMap intModuleCat intCoefficients (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(cellularSkeleton Z (m + 2 + 1)), Z))) (m + 1))).symm

abbrev bouquetBasepoint : ↥(cellularSkeleton Z (m + 2 + 1)) := ⟨basepoint Z i₀, basepoint_mem_skeleton Z i₀ (m + 2)⟩

lemma bouquetBasepoint_mem_lowerSkeleton : bouquetBasepoint Z m i₀ ∈ lowerSkeleton Z (m + 2) := basepoint_mem_skeleton Z i₀ (m + 1)

include h0 hlow in
lemma lowerSkeleton_eq_singleton_bouquetBasepoint : lowerSkeleton Z (m + 2) = {bouquetBasepoint Z m i₀} := by
  ext y
  rw [mem_lowerSkeleton, skeleton_eq_singleton Z i₀ h0 (m + 1) hlow, Set.mem_singleton_iff, Set.mem_singleton_iff,
    map_zero_eq_basepoint]
  constructor
  · intro h; exact Subtype.ext h
  · intro h; rw [h]

include h0 hlow in
theorem surjective_homotopyGroupToIntegralHomology_bouquet :
    Function.Surjective (homotopyGroupToIntegralHomology (m + 2) (Nat.succ_pos _) :
      π_ (m + 2) (↥(cellularSkeleton Z (m + 2 + 1))) (bouquetBasepoint Z m i₀) → singularHomology intModuleCat intCoefficients (skeletonTopCat Z (m + 2 + 1)) (m + 2)) := by
  have hsing := lowerSkeleton_eq_singleton_bouquetBasepoint Z m i₀ h0 hlow
  haveI : Unique ↥(lowerSkeleton Z (m + 2)) := by rw [hsing]; exact Set.uniqueSingleton _
  haveI : ContractibleSpace ↥(lowerSkeleton Z (m + 2)) := inferInstance
  have hApc : IsPathConnected (lowerSkeleton Z (m + 2)) := by rw [hsing]; exact isPathConnected_singleton _
  have hrel := surjective_relativeHomotopyToIntegralHomology_skeleton Z m (bouquetBasepoint_mem_lowerSkeleton Z m i₀) hApc
  haveI hj := isIso_toRelativeSingularHomology_of_contractible intModuleCat intCoefficients (skeletonTopCat Z (m + 2 + 1)) (lowerSkeleton Z (m + 2))
    (m + 2) (by omega)
  have hjM := RelativeHomotopyGroup.bijective_absoluteToRelative_of_contractibleSpace (n := m) (X := ↥(cellularSkeleton Z (m + 2 + 1)))
    (A := lowerSkeleton Z (m + 2)) (x := bouquetBasepoint Z m i₀) (hx := bouquetBasepoint_mem_lowerSkeleton Z m i₀)
  intro x
  obtain ⟨b, hb⟩ := hrel ((toRelativeSingularHomology intModuleCat intCoefficients (subspaceInclusion (skeletonTopCat Z (m + 2 + 1)) (lowerSkeleton Z (m + 2))) (m + 2)).hom x)
  obtain ⟨a, rfl⟩ := hjM.2 b
  refine ⟨a, ?_⟩
  rw [relativeHomotopyToIntegralHomology_absoluteToRelative] at hb
  exact (asIso (toRelativeSingularHomology intModuleCat intCoefficients (subspaceInclusion (skeletonTopCat Z (m + 2 + 1)) (lowerSkeleton Z (m + 2))) (m + 2))).toLinearEquiv.injective hb

include h0 hlow in
theorem bijective_homotopyGroupToIntegralHomology_bouquet :
    Function.Bijective (homotopyGroupToIntegralHomology (m + 2) (Nat.succ_pos _) :
      π_ (m + 2) (↥(cellularSkeleton Z (m + 2 + 1))) (bouquetBasepoint Z m i₀) → singularHomology intModuleCat intCoefficients (skeletonTopCat Z (m + 2 + 1)) (m + 2)) := by
  refine ⟨?_, surjective_homotopyGroupToIntegralHomology_bouquet Z m i₀ h0 hlow⟩
  have hlow' : ∀ k, 1 ≤ k → k ≤ m + 2 - 1 → IsEmpty (cell (univ : Set Z) k) := fun k h1 h2 => hlow k h1 (by omega)
  have hcol := (bijective_homotopyGroupMap_skeletonCellCollapse (n := m + 2) i₀ h0 hlow' (by omega)).1
  intro a a' h
  apply hcol
  funext β
  apply (SphereHomotopyToHomology.homotopyGroupToIntegralHomology_bijective_unitSphere (m + 1) (skeletonCellCollapse hlow' β (zeroCellBasePoint i₀))).1
  rw [homotopyGroupToIntegralHomology_map, homotopyGroupToIntegralHomology_map]
  exact congrArg _ h

omit [RelCWComplex.Finite (univ : Set Z)] in
lemma isPathConnected_singleton_union_biUnion {ι : Type*} (s : Finset ι) (S : ι → Set Z) (x : Z)
    (hx : ∀ i, x ∈ S i) (hS : ∀ i, IsPathConnected (S i)) :
    IsPathConnected ({x} ∪ ⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPathConnected_singleton x
  | insert a s ha ih =>
    have : ({x} ∪ ⋃ i ∈ insert a s, S i) = S a ∪ ({x} ∪ ⋃ i ∈ s, S i) := by
      ext z; simp only [Finset.mem_insert, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
        exists_prop]
      constructor
      · rintro (h | ⟨i, hi | hi, hz⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (hi ▸ hz)
        · exact Or.inr (Or.inr ⟨i, hi, hz⟩)
      · rintro (h | h | ⟨i, hi, hz⟩)
        · exact Or.inr ⟨a, Or.inl rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, Or.inr hi, hz⟩
    rw [this]
    exact (hS a).union ih ⟨x, hx a, Or.inl rfl⟩

include h0 hlow in
theorem isPathConnected_skeleton : IsPathConnected (cellularSkeleton Z (m + 3)) := by
  classical
  haveI : Fintype (cell (univ : Set Z) (m + 2)) := Fintype.ofFinite _
  have hsk := skeleton_eq_singleton Z i₀ h0 (m + 1) hlow
  rw [map_zero_eq_basepoint] at hsk
  have hz₀cell : ∀ β : cell (univ : Set Z) (m + 2), basepoint Z i₀ ∈ closedCell (m + 2) β := by
    intro β
    have hpt : (fun _ : Fin (m + 2) => (1 : ℝ)) ∈ Metric.sphere (0 : Fin (m + 2) → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      haveI : Nonempty (Fin (m + 2)) := ⟨0⟩
      rw [pi_norm_const]; simp
    have hfr : map (m + 2) β (fun _ => 1) ∈ cellFrontier (m + 2) β := ⟨_, hpt, rfl⟩
    have : map (m + 2) β (fun _ => 1) = basepoint Z i₀ := by
      have h := cellFrontier_subset_skeletonLT (m + 2) β hfr
      have h' : map (m + 2) β (fun _ => 1) ∈ cellularSkeleton Z (m + 2) := by exact_mod_cast h
      rw [hsk, Set.mem_singleton_iff] at h'; exact h'
    rw [← this]
    exact cellFrontier_subset_closedCell (m + 2) β hfr
  have hcover : cellularSkeleton Z (m + 3) = {basepoint Z i₀} ∪ ⋃ β ∈ (Finset.univ : Finset (cell (univ : Set Z) (m + 2))),
      closedCell (m + 2) β := by
    rw [skeleton_def, ← CWComplex.iUnion_openCell_eq_skeletonLT]
    apply Set.Subset.antisymm
    · intro z hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨k, hk, j, hj⟩ := hz
      have hk' : k < m + 3 := by exact_mod_cast hk
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · left
        rw [h0 j, RelCWComplex.openCell_zero_eq_singleton] at hj
        rw [Set.mem_singleton_iff] at hj ⊢; rw [hj]; exact map_zero_eq_basepoint Z i₀
      · rcases Nat.lt_or_ge k (m + 2) with hlt | hge
        · exact ((hlow k hpos (by omega)).false j).elim
        · have hk2 : k = m + 2 := by omega
          subst hk2
          right
          simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
          exact ⟨j, openCell_subset_closedCell _ _ hj⟩
    · rintro z (hz | hz)
      · rw [Set.mem_singleton_iff] at hz; subst hz
        simp only [Set.mem_iUnion]
        exact ⟨0, by exact_mod_cast Nat.succ_pos _, i₀, by
          rw [RelCWComplex.openCell_zero_eq_singleton, Set.mem_singleton_iff]; exact (map_zero_eq_basepoint Z i₀).symm⟩
      · simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hz
        obtain ⟨β, hβ⟩ := hz
        have := closedCell_subset_skeletonLT (m + 2) β hβ
        rw [CWComplex.iUnion_openCell_eq_skeletonLT]
        exact_mod_cast this
  rw [hcover]
  refine isPathConnected_singleton_union_biUnion Z _ _ (basepoint Z i₀) hz₀cell fun β => ?_
  exact ((convex_closedBall (0 : Fin (m + 2) → ℝ) 1).isPathConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩).image'
    (RelCWComplex.continuousOn (m + 2) β)

include h0 hlow in
theorem bijective_homotopyGroupToIntegralHomology :
    Function.Bijective
      (homotopyGroupToIntegralHomology (m + 2) (Nat.succ_pos _) : π_ (m + 2) Z (basepoint Z i₀) → singularHomology intModuleCat intCoefficients (TopCat.of Z) (m + 2)) := by
  apply bijective_homotopyGroupToIntegralHomology_of_penultimate Z m i₀
  · exact (isPathConnected_skeleton Z m i₀ h0 hlow).preimage_coe (skeleton_subset_skeleton_succ Z (m + 3))
  · have hb := bijective_homotopyGroupToIntegralHomology_bouquet Z m i₀ h0 hlow
    exact (homotopyGroupToIntegralHomology_bijective_iff_of_homeomorph (Nat.succ_pos (m + 1))
      (preimageValHomeomorph (K := cellularSkeleton Z (m + 3 + 1)) (E := cellularSkeleton Z (m + 3)) (skeleton_subset_skeleton_succ Z (m + 3)))
      (⟨topSkeletonBasepoint Z m i₀, topSkeletonBasepoint_mem_penultimateSkeleton Z m i₀⟩ : ↥(penultimateSkeleton Z m))).mpr hb

end SkeletonHomotopyHomology

theorem bijective_homotopyGroupToIntegralHomology_of_connected : HomotopyGroupHomologyIsoOfConnected := by
  intro X _ _ _ _ m hconn
  obtain ⟨Zf, ⟨e⟩, hcard, hempty⟩ := exists_homotopyEquiv_unique_zero_cell_of_isNConnected (m + 1) (FiniteCWSpace.mk X) hconn
  obtain ⟨hsub, ⟨i₀⟩⟩ := Nat.card_eq_one_iff_unique.mp hcard
  have h0 : ∀ i : cell (univ : Set Zf.carrier) 0, i = i₀ := fun i => Subsingleton.elim _ _
  have hZ := SkeletonHomotopyHomology.bijective_homotopyGroupToIntegralHomology Zf.carrier m i₀ h0 hempty
  have hZ0 := SkeletonHomotopyHomology.isZero_singularHomology_of_le Zf.carrier m i₀ h0 hempty
  refine ⟨⟨e.symm (SkeletonHomotopyHomology.basepoint Zf.carrier i₀), ?_⟩, fun k hk1 hk => ?_⟩
  · exact homotopyGroupToIntegralHomology_bijective_of_homotopyEquiv (Nat.succ_pos _) e.symm _ hZ
  · exact (hZ0 k hk1 hk).of_iso (singularHomologyIsoOfHomotopyEquiv (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) e k)

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
