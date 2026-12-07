import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CellAttachmentCofiber
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.DiskRelativeHomology

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Metric Topology
open scoped unitInterval Topology
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace CellAttachmentCofiber

variable {W : Type} [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)]
  [RelCWComplex.Finite (univ : Set W)] {n : ℕ} (g : C(unitSphere n, W))

lemma isClosed_range_baseInclusion : IsClosed (range (baseInclusion g)) := (isClosedEmbedding_baseInclusion g).isClosed_range

lemma characteristicMap_mapsTo_diskBoundary : MapsTo (characteristicMap g) (diskBoundary (n + 1)) (range (baseInclusion g)) := fun z hz => by
  rw [characteristicMap_of_norm_eq_one g z (mem_diskBoundary.mp hz)]; exact mem_range_self _

lemma characteristicMap_mem_openCell {z : L2UnitClosedBall (n + 1)} (hz : ‖(z : EuclideanSpace ℝ (Fin (n + 1)))‖ < 1) :
    characteristicMap g z ∈ openCell g := by
  have : characteristicMap g z = (openCellOfBall g ⟨z, mem_ball_zero_iff.mpr hz⟩ : Cofiber g) := rfl
  rw [this]; exact (openCellOfBall g _).2

lemma characteristicMap_mem_puncturedOpenCell {z : L2UnitClosedBall (n + 1)} (hz : ‖(z : EuclideanSpace ℝ (Fin (n + 1)))‖ < 1)
    (hz0 : (z : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0) : characteristicMap g z ∈ puncturedOpenCell g := by
  rw [mem_puncturedOpenCell_iff g ⟨characteristicMap g z, characteristicMap_mem_openCell g hz⟩, openCellCoord_characteristicMap g z hz]
  exact hz0

lemma characteristicMap_mapsTo_centreCompl : MapsTo (characteristicMap g) (puncturedDisk (n + 1)) (centreCompl g) := fun z hz => by
  by_cases hb : z ∈ diskBoundary (n + 1)
  · exact range_baseInclusion_subset_centreCompl g (characteristicMap_mapsTo_diskBoundary g hb)
  · exact (characteristicMap_mem_puncturedOpenCell g (norm_lt_one_of_notMem_diskBoundary (n + 1) hb) hz).1

lemma characteristicMap_notMem_range_baseInclusion {z : L2UnitClosedBall (n + 1)} (hz : z ∉ diskBoundary (n + 1)) : characteristicMap g z ∉ range (baseInclusion g) :=
  characteristicMap_mem_openCell g (norm_lt_one_of_notMem_diskBoundary (n + 1) hz)

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

abbrev baseRangeInclusion : TopCat.of ↥(range (baseInclusion g)) ⟶ TopCat.of (Cofiber g) := subspaceInclusion (TopCat.of (Cofiber g)) (range (baseInclusion g))

abbrev characteristicMapRelHomologyMap (k : ℕ) : relativeSingularHomologyDisk C R (n + 1) k ⟶ relativeSingularHomology C R (baseRangeInclusion g) k :=
  relativeSingularHomologyMapOfMapsTo C R (characteristicMap g) (characteristicMap_mapsTo_diskBoundary g) k

lemma isIso_singularHomologyMap_range_subset_centreCompl (k : ℕ) :
    IsIso (singularHomologyMap C R (subspaceInclusionOfSubset (X := TopCat.of (Cofiber g)) (range_baseInclusion_subset_centreCompl g)) k) :=
  isIso_singularHomologyMap_inclusion_of_homotopyEquiv C R (range_baseInclusion_subset_centreCompl g) (centreComplHomotopyEquiv g)
    (fun _ => rfl) k

def localizationIso (k : ℕ) :
    relativeSingularHomology C R (baseRangeInclusion g) k ≅
      relativeSingularHomology C R (interInclusionRight (X := TopCat.of (Cofiber g)) (centreCompl g) (range (baseInclusion g))ᶜ) k :=
  relativeSingularHomologyLocalizationIso C R (TopCat.of (Cofiber g)) (isClosed_range_baseInclusion g) (isOpen_centreCompl g)
    (range_baseInclusion_subset_centreCompl g) (isIso_singularHomologyMap_range_subset_centreCompl g C R) k

def openDiskHomeomorphOpenCell : ↥((diskBoundary (n + 1))ᶜ) ≃ₜ ↥((range (baseInclusion g))ᶜ) where
  toFun z := ⟨characteristicMap g z.1, characteristicMap_notMem_range_baseInclusion g z.2⟩
  invFun b := ⟨⟨openCellCoord g b, mem_closedBall_zero_iff.mpr (norm_openCellCoord_lt_one g b).le⟩, fun h => by
    have h1 : ‖openCellCoord g b‖ = 1 := h
    exact (norm_openCellCoord_lt_one g b).ne h1⟩
  left_inv z := by
    apply Subtype.ext; apply Subtype.ext
    exact openCellCoord_characteristicMap g z.1 (norm_lt_one_of_notMem_diskBoundary (n + 1) z.2) _
  right_inv b := by
    apply Subtype.ext
    exact characteristicMap_openCellCoord g b
  continuous_toFun := ((characteristicMap g).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_openCellCoord g).subtype_mk _).subtype_mk _

def puncturedOpenDiskHomeomorphPuncturedCell :
    ↥(puncturedDisk (n + 1) ∩ (diskBoundary (n + 1))ᶜ) ≃ₜ ↥(centreCompl g ∩ (range (baseInclusion g))ᶜ) where
  toFun z := ⟨characteristicMap g z.1, characteristicMap_mapsTo_centreCompl g z.2.1, characteristicMap_notMem_range_baseInclusion g z.2.2⟩
  invFun b := ⟨⟨openCellCoord g ⟨b.1, b.2.2⟩, mem_closedBall_zero_iff.mpr (norm_openCellCoord_lt_one g ⟨b.1, b.2.2⟩).le⟩,
    (mem_puncturedOpenCell_iff g ⟨b.1, b.2.2⟩).mp b.2, fun h => by
      have h1 : ‖openCellCoord g ⟨b.1, b.2.2⟩‖ = 1 := h
      exact (norm_openCellCoord_lt_one g ⟨b.1, b.2.2⟩).ne h1⟩
  left_inv z := by
    apply Subtype.ext; apply Subtype.ext
    exact openCellCoord_characteristicMap g z.1 (norm_lt_one_of_notMem_diskBoundary (n + 1) z.2.2) _
  right_inv b := by
    apply Subtype.ext
    exact characteristicMap_openCellCoord g ⟨b.1, b.2.2⟩
  continuous_toFun := ((characteristicMap g).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (((continuous_openCellCoord g).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _).subtype_mk _

lemma complMap_characteristicMap_eq : complMap (characteristicMap g) (fun _ hz => characteristicMap_notMem_range_baseInclusion g hz) =
    (TopCat.isoOfHomeo (openDiskHomeomorphOpenCell g)).hom := rfl

lemma interComplMap_characteristicMap_eq : interComplMap (characteristicMap g) (characteristicMap_mapsTo_centreCompl g) (fun _ hz => characteristicMap_notMem_range_baseInclusion g hz) =
    (TopCat.isoOfHomeo (puncturedOpenDiskHomeomorphPuncturedCell g)).hom := rfl

lemma isIso_relativeSingularHomologyMap_complMap (k : ℕ) :
    IsIso (relativeSingularHomologyMap C R _ _ (interComplMap (characteristicMap g) (characteristicMap_mapsTo_centreCompl g) (fun _ hz => characteristicMap_notMem_range_baseInclusion g hz))
      (complMap (characteristicMap g) (fun _ hz => characteristicMap_notMem_range_baseInclusion g hz))
      (interInclusionRight_comp_complMap (characteristicMap g) (characteristicMap_mapsTo_centreCompl g) (fun _ hz => characteristicMap_notMem_range_baseInclusion g hz)) k) := by
  haveI : IsIso (complMap (characteristicMap g) (fun _ hz => characteristicMap_notMem_range_baseInclusion g hz)) := by rw [complMap_characteristicMap_eq]; infer_instance
  haveI : IsIso (interComplMap (characteristicMap g) (characteristicMap_mapsTo_centreCompl g) (fun _ hz => characteristicMap_notMem_range_baseInclusion g hz)) := by
    rw [interComplMap_characteristicMap_eq]; infer_instance
  exact isIso_relativeSingularHomologyMap C R _ _ _ _ _ (interInclusionRight_injective _ _ _) (interInclusionRight_injective _ _ _)
    (isIso_singularHomologyMap_of_isIso C R _) (isIso_singularHomologyMap_of_isIso C R _) k

theorem isIso_characteristicMapRelHomologyMap (k : ℕ) : IsIso (characteristicMapRelHomologyMap g C R k) := by
  have hnat := relativeSingularHomologyLocalizationIso_hom_naturality C R (isClosed_diskBoundary (n + 1))
    (isOpen_puncturedDisk (n + 1)) (diskBoundary_subset_puncturedDisk (n + 1))
    (isIso_singularHomologyMap_diskBoundary_puncturedDisk (n + 1) C R) (isClosed_range_baseInclusion g) (isOpen_centreCompl g)
    (range_baseInclusion_subset_centreCompl g) (isIso_singularHomologyMap_range_subset_centreCompl g C R) (characteristicMap g) (characteristicMap_mapsTo_diskBoundary g)
    (characteristicMap_mapsTo_centreCompl g) (fun _ hz => characteristicMap_notMem_range_baseInclusion g hz) k
  haveI := isIso_relativeSingularHomologyMap_complMap g C R k
  have h : characteristicMapRelHomologyMap g C R k =
      (relativeSingularHomologyDiskLocalizationIso (n + 1) C R k).hom ≫
        relativeSingularHomologyMap C R _ _ (interComplMap (characteristicMap g) (characteristicMap_mapsTo_centreCompl g) (fun _ hz => characteristicMap_notMem_range_baseInclusion g hz))
          (complMap (characteristicMap g) (fun _ hz => characteristicMap_notMem_range_baseInclusion g hz))
          (interInclusionRight_comp_complMap (characteristicMap g) (characteristicMap_mapsTo_centreCompl g) (fun _ hz => characteristicMap_notMem_range_baseInclusion g hz)) k ≫
        (localizationIso g C R k).inv := by
    rw [relativeSingularHomologyDiskLocalizationIso, localizationIso, ← Category.assoc, hnat, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

def characteristicMapRelHomologyIso (k : ℕ) : relativeSingularHomologyDisk C R (n + 1) k ≅ relativeSingularHomology C R (baseRangeInclusion g) k :=
  haveI := isIso_characteristicMapRelHomologyMap g C R k
  asIso (characteristicMapRelHomologyMap g C R k)

@[simp] lemma characteristicMapRelHomologyIso_hom (k : ℕ) : (characteristicMapRelHomologyIso g C R k).hom = characteristicMapRelHomologyMap g C R k := rfl

theorem isZero_relativeSingularHomology_cofiber (k : ℕ) (hk : k ≠ n + 1) : IsZero (relativeSingularHomology C R (baseRangeInclusion g) k) :=
  (isZero_relativeSingularHomologyDisk C R (n + 1) k (Nat.succ_pos n) hk).of_iso (characteristicMapRelHomologyIso g C R k).symm

lemma restrictMapsToHom_characteristicMap :
    restrictMapsToHom (characteristicMap g) (characteristicMap_mapsTo_diskBoundary g) =
      TopCat.ofHom (diskBoundaryHomeomorphUnitSphere n : C(↥(diskBoundary (n + 1)), unitSphere n)) ≫
        TopCat.ofHom g ≫ TopCat.ofHom (homeomorphRangeBaseInclusion g : C(W, ↥(range (baseInclusion g)))) := by
  apply TopCat.ext; intro z; apply Subtype.ext
  change characteristicMap g z.1 = baseInclusion g (g (diskBoundaryHomeomorphUnitSphere n z))
  rw [characteristicMap_of_norm_eq_one g z.1 (mem_diskBoundary.mp z.2)]
  rfl

variable [hgn : IsIso (singularHomologyMap C R (TopCat.ofHom g) n)]

lemma isIso_singularHomologyMap_characteristicMap_boundary : IsIso (inclusionHomologyMap C R (restrictMapsToHom (characteristicMap g) (characteristicMap_mapsTo_diskBoundary g)) n) := by
  change IsIso (singularHomologyMap C R (restrictMapsToHom (characteristicMap g) (characteristicMap_mapsTo_diskBoundary g)) n)
  rw [restrictMapsToHom_characteristicMap, singularHomologyMap_comp, singularHomologyMap_comp]
  haveI : IsIso (singularHomologyMap C R (TopCat.ofHom (diskBoundaryHomeomorphUnitSphere n : C(↥(diskBoundary (n + 1)), unitSphere n))) n) := by
    rw [← singularHomologyIsoOfHomeomorph_hom]; infer_instance
  haveI : IsIso (singularHomologyMap C R (TopCat.ofHom (homeomorphRangeBaseInclusion g : C(W, ↥(range (baseInclusion g))))) n) := by
    rw [← singularHomologyIsoOfHomeomorph_hom]; infer_instance
  infer_instance

theorem isIso_pairConnectingHom_cofiber (hn : 1 ≤ n) :
    IsIso (pairConnectingHom C R (baseRangeInclusion g) (subspaceInclusion_injective _ _) (n + 1) n rfl) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hnat := pairConnectingHom_naturality C R (subspaceInclusion (TopCat.of (disk (m + 1 + 1))) (diskBoundary (m + 1 + 1)))
    (baseRangeInclusion g) (restrictMapsToHom (characteristicMap g) (characteristicMap_mapsTo_diskBoundary g)) (TopCat.ofHom (characteristicMap g))
    (subspaceInclusion_comp_ofHom (characteristicMap g) (characteristicMap_mapsTo_diskBoundary g)) (subspaceInclusion_injective _ _) (subspaceInclusion_injective _ _)
    (m + 1 + 1) (m + 1) rfl
  haveI := isIso_pairConnectingHom_of_contractibleSpace C R
    (subspaceInclusion (TopCat.of (disk (m + 1 + 1))) (diskBoundary (m + 1 + 1))) (subspaceInclusion_injective _ _) m
  haveI := isIso_characteristicMapRelHomologyMap g C R (m + 1 + 1)
  haveI := isIso_singularHomologyMap_characteristicMap_boundary g C R
  have h : pairConnectingHom C R (baseRangeInclusion g) (subspaceInclusion_injective _ _) (m + 1 + 1) (m + 1) rfl =
      inv (characteristicMapRelHomologyMap g C R (m + 1 + 1)) ≫
        pairConnectingHom C R (subspaceInclusion (TopCat.of (disk (m + 1 + 1))) (diskBoundary (m + 1 + 1)))
          (subspaceInclusion_injective _ _) (m + 1 + 1) (m + 1) rfl ≫
        inclusionHomologyMap C R (restrictMapsToHom (characteristicMap g) (characteristicMap_mapsTo_diskBoundary g)) (m + 1) := by
    rw [hnat, IsIso.inv_hom_id_assoc]
  rw [h]
  infer_instance

omit hgn in
lemma isZero_singularHomology_range_baseInclusion {k : ℕ} (h : IsZero (singularHomology C R (TopCat.of W) k)) :
    IsZero (singularHomology C R (TopCat.of ↥(range (baseInclusion g))) k) :=
  h.of_iso (singularHomologyIsoOfHomeomorph C R (homeomorphRangeBaseInclusion g) k).symm

theorem isZero_singularHomology_cofiber (hn : 1 ≤ n) (hC : ∀ k, k ≠ 0 → k ≠ n → IsZero (singularHomology C R (TopCat.of W) k))
    (k : ℕ) (hk : k ≠ 0) : IsZero (singularHomology C R (TopCat.of (Cofiber g)) k) := by
  have hι := subspaceInclusion_injective (TopCat.of (Cofiber g)) (range (baseInclusion g))
  by_cases hkn : k = n
  · subst hkn
    haveI := isIso_pairConnectingHom_cofiber g C R hn
    have hz : inclusionHomologyMap C R (baseRangeInclusion g) k = 0 :=
      zero_of_epi_comp (pairConnectingHom C R (baseRangeInclusion g) hι (k + 1) k rfl)
        ((pairShortComplex_shortExact C R (baseRangeInclusion g) hι).δ_comp (k + 1) k (by simp))
    exact (exact_singularHomologyMap_toRelativeSingularHomology C R (baseRangeInclusion g) hι k).isZero_of_both_zeros hz
      ((isZero_relativeSingularHomology_cofiber g C R k (by omega)).eq_of_tgt _ _)
  by_cases hkn1 : k = n + 1
  · subst hkn1
    haveI := isIso_pairConnectingHom_cofiber g C R hn
    have hz : toRelativeSingularHomology C R (baseRangeInclusion g) (n + 1) = 0 :=
      zero_of_comp_mono (pairConnectingHom C R (baseRangeInclusion g) hι (n + 1) n rfl)
        ((pairShortComplex_shortExact C R (baseRangeInclusion g) hι).comp_δ (n + 1) n (by simp))
    exact (exact_singularHomologyMap_toRelativeSingularHomology C R (baseRangeInclusion g) hι (n + 1)).isZero_of_both_zeros
      ((isZero_singularHomology_range_baseInclusion g C R (hC (n + 1) (Nat.succ_ne_zero n) (Nat.succ_ne_self n))).eq_of_src _ _) hz
  · exact (exact_singularHomologyMap_toRelativeSingularHomology C R (baseRangeInclusion g) hι k).isZero_of_both_zeros
      ((isZero_singularHomology_range_baseInclusion g C R (hC k hk hkn)).eq_of_src _ _)
      ((isZero_relativeSingularHomology_cofiber g C R k hkn1).eq_of_tgt _ _)

end CellAttachmentCofiber

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
