import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ClosedCellAttachment
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.DiskRelativeHomology

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Metric Topology
open scoped unitInterval Topology
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

variable {n : ℕ}

def radialScaling (t : ℝ) (c : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((1 - t) * ‖c‖⁻¹ + t) • c

lemma radialScaling_one (c : EuclideanSpace ℝ (Fin n)) : radialScaling 1 c = c := by simp [radialScaling]

lemma radialScaling_of_norm_eq_one {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ = 1) (t : ℝ) : radialScaling t c = c := by
  simp [radialScaling, hc]

lemma norm_radialScaling {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) :
    ‖radialScaling t c‖ = (1 - t) + t * ‖c‖ := by
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [radialScaling, norm_smul, Real.norm_of_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (inv_nonneg.mpr (norm_nonneg _))) ht0),
    add_mul, mul_assoc, inv_mul_cancel₀ hn.ne', mul_one]

lemma norm_radialScaling_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {c : EuclideanSpace ℝ (Fin n)}
    (hc : ‖c‖ ≤ 1) : ‖radialScaling t c‖ ≤ 1 := by
  by_cases h0 : c = 0
  · subst h0; simp [radialScaling]
  · rw [norm_radialScaling ht0 ht1 h0]; nlinarith

lemma radialScaling_ne_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {c : EuclideanSpace ℝ (Fin n)}
    (hc : c ≠ 0) : radialScaling t c ≠ 0 := by
  intro h
  have := norm_radialScaling ht0 ht1 hc
  rw [h, norm_zero] at this
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rcases eq_or_lt_of_le ht0 with h0 | h0
  · rw [← h0] at this; norm_num at this
  · nlinarith

lemma norm_radialScaling_zero {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) : ‖radialScaling 0 c‖ = 1 := by
  rw [norm_radialScaling le_rfl zero_le_one hc]; ring

lemma continuousOn_radialScaling :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => radialScaling q.1 q.2) {q | q.2 ≠ 0} := by
  intro q hq
  have hq' : q.2 ≠ 0 := hq
  refine ContinuousAt.continuousWithinAt ?_
  unfold radialScaling
  refine ContinuousAt.fun_smul ?_ continuousAt_snd
  refine ((continuousAt_const.sub continuousAt_fst).mul ?_).add continuousAt_fst
  exact (continuous_norm.continuousAt.comp continuousAt_snd).inv₀ (norm_ne_zero_iff.mpr hq')

end

namespace ClosedCellAttachment

variable {Z : Type} [TopologicalSpace Z] {A e : Set Z} {n : ℕ} (h : ClosedCellAttachment Z A e n)

def characteristicMap : C(disk n, Z) :=
  ⟨fun z => (h.cellHomeomorph.symm z : Z), continuous_subtype_val.comp h.cellHomeomorph.symm.continuous⟩

@[simp] lemma characteristicMap_apply (z : disk n) : h.characteristicMap z = (h.cellHomeomorph.symm z : Z) := rfl

lemma characteristicMap_injective : Function.Injective h.characteristicMap :=
  Subtype.val_injective.comp h.cellHomeomorph.symm.injective

lemma cellHomeomorph_symm_mem_base_iff_norm_eq_one (z : disk n) :
    (h.cellHomeomorph.symm z : Z) ∈ A ↔ ‖(z : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rw [h.mem_left_iff, Homeomorph.apply_symm_apply, mem_sphere_zero_iff_norm]

lemma characteristicMap_mapsTo_diskBoundary : MapsTo h.characteristicMap (diskBoundary n) A := fun z hz =>
  (h.cellHomeomorph_symm_mem_base_iff_norm_eq_one z).mpr (mem_diskBoundary.mp hz)

lemma characteristicMap_notMem_of_notMem_diskBoundary {z : disk n} (hz : z ∉ diskBoundary n) : h.characteristicMap z ∉ A := fun h' =>
  hz ((h.cellHomeomorph_symm_mem_base_iff_norm_eq_one z).mp h')

include h in
lemma mem_cell_of_notMem_base {x : Z} (hx : x ∉ A) : x ∈ e := by
  have : x ∈ A ∪ e := by rw [h.union_eq]; trivial
  exact this.resolve_left hx

include h in
lemma mem_base_of_notMem_cell {x : Z} (hx : x ∉ e) : x ∈ A := by
  have : x ∈ A ∪ e := by rw [h.union_eq]; trivial
  exact this.resolve_right hx

def center : Z := h.characteristicMap ⟨0, by simp⟩

lemma center_notMem_base : h.center ∉ A := by
  intro h'
  have := (h.cellHomeomorph_symm_mem_base_iff_norm_eq_one _).mp h'
  simp at this

lemma cellHomeomorph_ne_zero_of_ne_center {x : Z} (hx : x ∈ e) (hxc : x ≠ h.center) :
    (h.cellHomeomorph ⟨x, hx⟩ : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
  intro h0
  apply hxc
  have h1 : h.cellHomeomorph ⟨x, hx⟩ = ⟨0, by simp⟩ := Subtype.ext h0
  have h2 := congrArg (fun w => (h.cellHomeomorph.symm w : Z)) h1
  simp only [Homeomorph.symm_apply_apply] at h2
  exact h2

abbrev punctured : Set Z := {h.center}ᶜ

lemma base_subset_punctured : A ⊆ h.punctured := fun x hx hx' => by
  rw [mem_singleton_iff] at hx'; exact h.center_notMem_base (hx' ▸ hx)

lemma characteristicMap_mapsTo_punctured : MapsTo h.characteristicMap (puncturedDisk n) h.punctured := fun z hz heq => by
  rw [mem_singleton_iff] at heq
  have := h.characteristicMap_injective heq
  exact hz (by rw [this])

include h in
def radialPoint (t : I) (x : e) : disk n :=
  ⟨radialScaling (t : ℝ) (h.cellHomeomorph x : EuclideanSpace ℝ (Fin n)), mem_closedBall_zero_iff.mpr
    (norm_radialScaling_le_one t.2.1 t.2.2 (mem_closedBall_zero_iff.mp (h.cellHomeomorph x).2))⟩

@[simp] lemma radialPoint_coe (t : I) (x : e) :
    (h.radialPoint t x : EuclideanSpace ℝ (Fin n)) = radialScaling (t : ℝ) (h.cellHomeomorph x : EuclideanSpace ℝ (Fin n)) :=
  rfl

include h in
def radialDeformation (t : I) (x : Z) : Z :=
  @dite _ (x ∈ e) (Classical.dec _) (fun hx => h.characteristicMap (h.radialPoint t ⟨x, hx⟩)) fun _ => x

lemma radialDeformation_of_mem_cell (t : I) {x : Z} (hx : x ∈ e) :
    h.radialDeformation t x = h.characteristicMap (h.radialPoint t ⟨x, hx⟩) :=
  dif_pos hx

lemma radialDeformation_of_notMem_cell (t : I) {x : Z} (hx : x ∉ e) : h.radialDeformation t x = x :=
  dif_neg hx

lemma radialDeformation_of_mem_base (t : I) {x : Z} (hx : x ∈ A) : h.radialDeformation t x = x := by
  by_cases hxe : x ∈ e
  · rw [h.radialDeformation_of_mem_cell t hxe]
    have h1 : ‖(h.cellHomeomorph ⟨x, hxe⟩ : EuclideanSpace ℝ (Fin n))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp ((h.mem_left_iff ⟨x, hxe⟩).mp hx)
    have h2 : h.radialPoint t ⟨x, hxe⟩ = h.cellHomeomorph ⟨x, hxe⟩ := Subtype.ext (radialScaling_of_norm_eq_one h1 _)
    rw [h2, characteristicMap_apply, Homeomorph.symm_apply_apply]
  · exact h.radialDeformation_of_notMem_cell t hxe

lemma radialDeformation_one (x : Z) : h.radialDeformation 1 x = x := by
  by_cases hxe : x ∈ e
  · rw [h.radialDeformation_of_mem_cell 1 hxe]
    have h2 : h.radialPoint 1 ⟨x, hxe⟩ = h.cellHomeomorph ⟨x, hxe⟩ := Subtype.ext (by simp [radialScaling_one])
    rw [h2, characteristicMap_apply, Homeomorph.symm_apply_apply]
  · exact h.radialDeformation_of_notMem_cell 1 hxe

lemma radialDeformation_zero_mem_base {x : Z} (hxc : x ≠ h.center) : h.radialDeformation 0 x ∈ A := by
  by_cases hxe : x ∈ e
  · rw [h.radialDeformation_of_mem_cell 0 hxe]
    refine h.characteristicMap_mapsTo_diskBoundary (mem_diskBoundary.mpr ?_)
    rw [radialPoint_coe]
    exact norm_radialScaling_zero (h.cellHomeomorph_ne_zero_of_ne_center hxe hxc)
  · rw [h.radialDeformation_of_notMem_cell 0 hxe]; exact h.mem_base_of_notMem_cell hxe

lemma radialDeformation_ne_center (t : I) {x : Z} (hxc : x ≠ h.center) : h.radialDeformation t x ≠ h.center := by
  by_cases hxe : x ∈ e
  · rw [h.radialDeformation_of_mem_cell t hxe]
    intro heq
    have h1 := h.characteristicMap_injective heq
    have h2 : radialScaling (t : ℝ) (h.cellHomeomorph ⟨x, hxe⟩ : EuclideanSpace ℝ (Fin n)) = 0 := by
      have := congrArg Subtype.val h1; simpa using this
    exact radialScaling_ne_zero t.2.1 t.2.2 (h.cellHomeomorph_ne_zero_of_ne_center hxe hxc) h2
  · rwa [h.radialDeformation_of_notMem_cell t hxe]

lemma continuous_radialDeformation_punctured : Continuous fun p : I × ↥h.punctured => h.radialDeformation p.1 (p.2 : Z) := by
  let S₁ : Set (I × ↥h.punctured) := {p | (p.2 : Z) ∈ A}
  let S₂ : Set (I × ↥h.punctured) := {p | (p.2 : Z) ∈ e}
  have hS₁ : IsClosed S₁ := h.isClosed_left.preimage (continuous_subtype_val.comp continuous_snd)
  have hS₂ : IsClosed S₂ := h.isClosed_cell.preimage (continuous_subtype_val.comp continuous_snd)
  have hcov : S₁ ∪ S₂ = univ := by
    refine eq_univ_of_forall fun p => ?_
    have : (p.2 : Z) ∈ A ∪ e := by rw [h.union_eq]; trivial
    exact this
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
  · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr
      fun p hp => h.radialDeformation_of_mem_base p.1 hp
  · rw [continuousOn_iff_continuous_restrict]
    have hc : Continuous fun q : S₂ =>
        ((q.1.1 : ℝ), (h.cellHomeomorph ⟨(q.1.2 : Z), q.2⟩ : EuclideanSpace ℝ (Fin n))) :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_subtype_val.comp (h.cellHomeomorph.continuous.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)))
    have hmem : ∀ q : S₂, ((q.1.1 : ℝ), (h.cellHomeomorph ⟨(q.1.2 : Z), q.2⟩ : EuclideanSpace ℝ (Fin n))) ∈
        {q : ℝ × EuclideanSpace ℝ (Fin n) | q.2 ≠ 0} :=
      fun q => h.cellHomeomorph_ne_zero_of_ne_center q.2 q.1.2.2
    have hrad := continuousOn_radialScaling.comp_continuous hc hmem
    rw [Function.comp_def] at hrad
    have hpt : Continuous fun q : S₂ => h.radialPoint q.1.1 ⟨(q.1.2 : Z), q.2⟩ := hrad.subtype_mk _
    refine (h.characteristicMap.continuous.comp hpt).congr fun q => ?_
    exact (h.radialDeformation_of_mem_cell q.1.1 q.2).symm

def puncturedRetraction : C(↥h.punctured, ↥A) where
  toFun x := ⟨h.radialDeformation 0 x, h.radialDeformation_zero_mem_base x.2⟩
  continuous_toFun :=
    (h.continuous_radialDeformation_punctured.comp (continuous_const.prodMk continuous_id)).subtype_mk _

def baseHomotopyEquivPunctured : ContinuousMap.HomotopyEquiv ↥A ↥h.punctured where
  toFun := ⟨Set.inclusion h.base_subset_punctured, continuous_inclusion _⟩
  invFun := h.puncturedRetraction
  left_inv := by
    have : h.puncturedRetraction.comp ⟨Set.inclusion h.base_subset_punctured, continuous_inclusion _⟩ =
        ContinuousMap.id _ := by
      ext x : 1
      apply Subtype.ext
      exact h.radialDeformation_of_mem_base 0 x.2
    rw [this]
  right_inv :=
    ⟨{ toFun := fun p => ⟨h.radialDeformation p.1 p.2, h.radialDeformation_ne_center p.1 p.2.2⟩
       continuous_toFun := h.continuous_radialDeformation_punctured.subtype_mk _
       map_zero_left := fun _ => rfl
       map_one_left := fun x => Subtype.ext (h.radialDeformation_one x) }⟩

@[simp] lemma baseHomotopyEquivPunctured_apply_coe (a : A) : ((h.baseHomotopyEquivPunctured a : ↥h.punctured) : Z) = a := rfl

def openDiskHomeomorphOpenCell : ↥((diskBoundary n)ᶜ) ≃ₜ ↥(Aᶜ) where
  toFun z := ⟨h.characteristicMap z.1, h.characteristicMap_notMem_of_notMem_diskBoundary z.2⟩
  invFun x := ⟨h.cellHomeomorph ⟨x.1, h.mem_cell_of_notMem_base x.2⟩, fun hb =>
    x.2 ((h.mem_left_iff _).mpr (mem_sphere_zero_iff_norm.mpr (mem_diskBoundary.mp hb)))⟩
  left_inv z := by
    apply Subtype.ext
    exact h.cellHomeomorph.apply_symm_apply z.1
  right_inv x := by
    apply Subtype.ext
    change (h.cellHomeomorph.symm (h.cellHomeomorph ⟨x.1, h.mem_cell_of_notMem_base x.2⟩) : Z) = x.1
    rw [Homeomorph.symm_apply_apply]
  continuous_toFun := (h.characteristicMap.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (h.cellHomeomorph.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

def puncturedOpenDiskHomeomorphOpenCell : ↥(puncturedDisk n ∩ (diskBoundary n)ᶜ) ≃ₜ ↥(h.punctured ∩ Aᶜ) where
  toFun z := ⟨h.characteristicMap z.1, h.characteristicMap_mapsTo_punctured z.2.1, h.characteristicMap_notMem_of_notMem_diskBoundary z.2.2⟩
  invFun x := ⟨h.cellHomeomorph ⟨x.1, h.mem_cell_of_notMem_base x.2.2⟩,
    h.cellHomeomorph_ne_zero_of_ne_center (h.mem_cell_of_notMem_base x.2.2) x.2.1, fun hb =>
      x.2.2 ((h.mem_left_iff _).mpr (mem_sphere_zero_iff_norm.mpr (mem_diskBoundary.mp hb)))⟩
  left_inv z := by
    apply Subtype.ext
    exact h.cellHomeomorph.apply_symm_apply z.1
  right_inv x := by
    apply Subtype.ext
    change (h.cellHomeomorph.symm (h.cellHomeomorph ⟨x.1, h.mem_cell_of_notMem_base x.2.2⟩) : Z) = x.1
    rw [Homeomorph.symm_apply_apply]
  continuous_toFun := (h.characteristicMap.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (h.cellHomeomorph.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

lemma complMap_characteristicMap_eq :
    complMap h.characteristicMap (fun _ hz => h.characteristicMap_notMem_of_notMem_diskBoundary hz) =
      (TopCat.isoOfHomeo h.openDiskHomeomorphOpenCell).hom := rfl

lemma interComplMap_characteristicMap_eq :
    interComplMap h.characteristicMap h.characteristicMap_mapsTo_punctured (fun _ hz => h.characteristicMap_notMem_of_notMem_diskBoundary hz) =
      (TopCat.isoOfHomeo h.puncturedOpenDiskHomeomorphOpenCell).hom := rfl

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

abbrev baseInclusion : TopCat.of ↥A ⟶ TopCat.of Z := subspaceInclusion (TopCat.of Z) A

abbrev characteristicMapRelativeHomologyMap (k : ℕ) : relativeSingularHomologyDisk C R n k ⟶ relativeSingularHomology C R (baseInclusion (A := A)) k :=
  relativeSingularHomologyMapOfMapsTo C R h.characteristicMap h.characteristicMap_mapsTo_diskBoundary k

lemma isIso_singularHomologyMap_base_subset_punctured (k : ℕ) :
    IsIso (singularHomologyMap C R (subspaceInclusionOfSubset (X := TopCat.of Z) h.base_subset_punctured) k) :=
  isIso_singularHomologyMap_inclusion_of_homotopyEquiv C R h.base_subset_punctured h.baseHomotopyEquivPunctured
    (fun _ => rfl) k

def relativeHomologyLocalizationIso [T2Space Z] (k : ℕ) :
    relativeSingularHomology C R (baseInclusion (A := A)) k ≅ relativeSingularHomology C R (interInclusionRight (X := TopCat.of Z) h.punctured Aᶜ) k :=
  relativeSingularHomologyLocalizationIso C R (TopCat.of Z) h.isClosed_left isOpen_compl_singleton
    h.base_subset_punctured (h.isIso_singularHomologyMap_base_subset_punctured C R) k

lemma isIso_relativeSingularHomologyMap_complMap (k : ℕ) :
    IsIso (relativeSingularHomologyMap C R _ _
      (interComplMap h.characteristicMap h.characteristicMap_mapsTo_punctured (fun _ hz => h.characteristicMap_notMem_of_notMem_diskBoundary hz))
      (complMap h.characteristicMap (fun _ hz => h.characteristicMap_notMem_of_notMem_diskBoundary hz))
      (interInclusionRight_comp_complMap h.characteristicMap h.characteristicMap_mapsTo_punctured (fun _ hz => h.characteristicMap_notMem_of_notMem_diskBoundary hz)) k) := by
  haveI : IsIso (complMap h.characteristicMap (fun _ hz => h.characteristicMap_notMem_of_notMem_diskBoundary hz)) := by
    rw [complMap_characteristicMap_eq]; infer_instance
  haveI : IsIso (interComplMap h.characteristicMap h.characteristicMap_mapsTo_punctured
      (fun _ hz => h.characteristicMap_notMem_of_notMem_diskBoundary hz)) := by
    rw [interComplMap_characteristicMap_eq]; infer_instance
  exact isIso_relativeSingularHomologyMap C R _ _ _ _ _ (interInclusionRight_injective _ _ _) (interInclusionRight_injective _ _ _)
    (isIso_singularHomologyMap_of_isIso C R _) (isIso_singularHomologyMap_of_isIso C R _) k

theorem isIso_characteristicMapRelativeHomologyMap [T2Space Z] (k : ℕ) : IsIso (h.characteristicMapRelativeHomologyMap C R k) := by
  have hnat := relativeSingularHomologyLocalizationIso_hom_naturality C R (isClosed_diskBoundary n)
    (isOpen_puncturedDisk n) (diskBoundary_subset_puncturedDisk n)
    (isIso_singularHomologyMap_diskBoundary_puncturedDisk n C R) h.isClosed_left isOpen_compl_singleton
    h.base_subset_punctured (h.isIso_singularHomologyMap_base_subset_punctured C R) h.characteristicMap h.characteristicMap_mapsTo_diskBoundary
    h.characteristicMap_mapsTo_punctured (fun _ hz => h.characteristicMap_notMem_of_notMem_diskBoundary hz) k
  haveI := h.isIso_relativeSingularHomologyMap_complMap C R k
  have h' : h.characteristicMapRelativeHomologyMap C R k =
      (relativeSingularHomologyDiskLocalizationIso n C R k).hom ≫
        relativeSingularHomologyMap C R _ _
          (interComplMap h.characteristicMap h.characteristicMap_mapsTo_punctured (fun _ hz => h.characteristicMap_notMem_of_notMem_diskBoundary hz))
          (complMap h.characteristicMap (fun _ hz => h.characteristicMap_notMem_of_notMem_diskBoundary hz))
          (interInclusionRight_comp_complMap h.characteristicMap h.characteristicMap_mapsTo_punctured (fun _ hz => h.characteristicMap_notMem_of_notMem_diskBoundary hz)) k ≫
        (h.relativeHomologyLocalizationIso C R k).inv := by
    rw [relativeSingularHomologyDiskLocalizationIso, relativeHomologyLocalizationIso, ← Category.assoc, hnat, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [h']
  infer_instance

def relativeHomologyDiskIso [T2Space Z] (k : ℕ) : relativeSingularHomologyDisk C R n k ≅ relativeSingularHomology C R (baseInclusion (A := A)) k :=
  haveI := h.isIso_characteristicMapRelativeHomologyMap C R k
  asIso (h.characteristicMapRelativeHomologyMap C R k)

@[simp] lemma relativeHomologyDiskIso_hom [T2Space Z] (k : ℕ) :
    (h.relativeHomologyDiskIso C R k).hom = h.characteristicMapRelativeHomologyMap C R k := rfl

lemma restrictMapsToHom_characteristicMap {m : ℕ} (h : ClosedCellAttachment Z A e (m + 1)) :
    restrictMapsToHom h.characteristicMap h.characteristicMap_mapsTo_diskBoundary =
      TopCat.ofHom (diskBoundaryHomeomorphUnitSphere m : C(↥(diskBoundary (m + 1)), unitSphere m)) ≫
        TopCat.ofHom h.attachingMap := rfl

end ClosedCellAttachment

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
