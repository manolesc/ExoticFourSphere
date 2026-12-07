import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ClosedCellAttachmentHomotopyType
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyGroupMap
import ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupPushout.SimplyConnectedUnion
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected

open Set Metric Topology Function unitInterval

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open RelCWComplex AdjunctionSpace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.unitSphere

universe u

namespace CellAttachmentCofiber

variable {C : Type u} [TopologicalSpace C] [T2Space C] [CWComplex (univ : Set C)]
  [RelCWComplex.Finite (univ : Set C)] {n : ℕ} (g : C(unitSphere n, C))
  (hg : ∀ y, g y ∈ (skeletonLT (univ : Set C) (n + 1 : ℕ) : Set C))

def attachingMap : C(boundarySphere (n + 1), C) := g.comp ((unitSphereHomeomorphBoundarySphere n).symm : C(boundarySphere (n + 1), unitSphere n))

@[simp] lemma attachingMap_apply (y : boundarySphere (n + 1)) : attachingMap g y = g ((unitSphereHomeomorphBoundarySphere n).symm y) := rfl

include hg in
lemma range_attachingMap_subset_skeletonLT : range (attachingMap g) ⊆ (skeletonLT (univ : Set C) (n + 1 : ℕ) : Set C) := by
  rintro _ ⟨y, rfl⟩; exact hg _

abbrev Cofiber : Type u := DiskAdjunctionSpace (attachingMap g)

local instance instCompactSpaceFiniteCWComplex : CompactSpace C := compactSpace_of_finite

lemma range_attachingMap_subset_skeletonLT_enat_add_one [Fact (∀ y, g y ∈ (skeletonLT (univ : Set C) (n + 1 : ℕ) : Set C))] :
    range (attachingMap g) ⊆ (skeletonLT (univ : Set C) ((n : ℕ∞) + 1) : Set C) := by
  rw [← Nat.cast_succ]; exact range_attachingMap_subset_skeletonLT g Fact.out

instance instCWComplexCofiber [Fact (∀ y, g y ∈ (skeletonLT (univ : Set C) (n + 1 : ℕ) : Set C))] :
    CWComplex (univ : Set (Cofiber g)) :=
  DiskAdjunctionSpace.cwComplex (attachingMap g) (range_attachingMap_subset_skeletonLT_enat_add_one g)

instance instFiniteCofiber [Fact (∀ y, g y ∈ (skeletonLT (univ : Set C) (n + 1 : ℕ) : Set C))] :
    RelCWComplex.Finite (univ : Set (Cofiber g)) :=
  DiskAdjunctionSpace.finite (attachingMap g) (range_attachingMap_subset_skeletonLT_enat_add_one g)

def baseInclusion : C(C, Cofiber g) := inl (boundarySphere (n + 1)) (attachingMap g)

lemma isClosedEmbedding_baseInclusion : IsClosedEmbedding (baseInclusion g) := isClosedEmbedding_inl _ _ (isClosed_boundarySphere _)

def homeomorphRangeBaseInclusion : C ≃ₜ range (baseInclusion g) := (isClosedEmbedding_baseInclusion g).isEmbedding.toHomeomorph

@[simp] lemma coe_homeomorphRangeBaseInclusion_apply (c : C) : ((homeomorphRangeBaseInclusion g c : range (baseInclusion g)) : Cofiber g) = baseInclusion g c := rfl

def characteristicMap : C(L2UnitClosedBall (n + 1), Cofiber g) := (inr (boundarySphere (n + 1)) (attachingMap g)).comp ((supNormBallHomeomorphL2Ball (n + 1)).symm : C(L2UnitClosedBall (n + 1), SupNormUnitClosedBall (n + 1)))

lemma characteristicMap_apply (z : L2UnitClosedBall (n + 1)) : characteristicMap g z = inr _ _ ((supNormBallHomeomorphL2Ball (n + 1)).symm z) := rfl

lemma characteristicMap_of_norm_eq_one (z : L2UnitClosedBall (n + 1)) (hz : ‖(z : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1) :
    characteristicMap g z = baseInclusion g (g ⟨z, by simpa using hz⟩) := by
  rw [characteristicMap_apply]
  have hb : (supNormBallHomeomorphL2Ball (n + 1)).symm z ∈ boundarySphere (n + 1) := by
    rw [mem_boundarySphere_iff_supNormBallHomeomorphL2Ball_mem, Homeomorph.apply_symm_apply, mem_unitBallBoundary_iff]; exact hz
  rw [inr_of_mem _ _ hb]
  show inl _ _ (g ((unitSphereHomeomorphBoundarySphere n).symm ⟨(supNormBallHomeomorphL2Ball (n + 1)).symm z, hb⟩)) = _
  congr 2
  apply (unitSphereHomeomorphBoundarySphere n).injective
  rw [Homeomorph.apply_symm_apply]
  rfl

def cellCentre : Cofiber g := characteristicMap g ⟨0, by simp⟩

lemma cellCentre_eq : cellCentre g = inr _ _ ⟨0, by simp⟩ := by
  rw [cellCentre, characteristicMap_apply]; congr 1; ext1
  show radialL2ToSupNorm (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0
  simp [radialL2ToSupNorm]

def openCell : Set (Cofiber g) := (range (baseInclusion g))ᶜ

def centreCompl : Set (Cofiber g) := {cellCentre g}ᶜ

def puncturedOpenCell : Set (Cofiber g) := centreCompl g ∩ openCell g

lemma isOpen_openCell : IsOpen (openCell g) := isOpen_compl_range_inl _ _ (isClosed_boundarySphere _)

lemma isOpen_centreCompl : IsOpen (centreCompl g) := isOpen_compl_singleton

lemma openCell_eq_image : openCell g = inr (boundarySphere (n + 1)) (attachingMap g) '' (boundarySphere (n + 1))ᶜ := compl_range_inl _ _

lemma cellCentre_mem_openCell : cellCentre g ∈ openCell g := by
  rw [openCell_eq_image, cellCentre_eq]
  refine ⟨_, ?_, rfl⟩
  rw [compl_boundarySphere_eq]; simp

lemma centreCompl_union_openCell : centreCompl g ∪ openCell g = univ := by
  apply eq_univ_of_forall; intro q
  by_cases h : q = cellCentre g
  · exact Or.inr (h ▸ cellCentre_mem_openCell g)
  · exact Or.inl h

lemma range_baseInclusion_subset_centreCompl : range (baseInclusion g) ⊆ centreCompl g := by
  rintro _ ⟨c, rfl⟩ h
  have := cellCentre_mem_openCell g
  rw [← h] at this
  exact this ⟨c, rfl⟩

lemma inr_mem_centreCompl_iff (d : SupNormUnitClosedBall (n + 1)) : inr _ (attachingMap g) d ∈ centreCompl g ↔ (d : Fin (n + 1) → ℝ) ≠ 0 := by
  rw [centreCompl, mem_compl_iff, mem_singleton_iff, cellCentre_eq, not_iff_not]
  constructor
  · intro h
    by_cases hd : d ∈ boundarySphere (n + 1)
    · exfalso
      have h0 : (⟨0, by simp⟩ : SupNormUnitClosedBall (n + 1)) ∉ boundarySphere (n + 1) := by rw [mem_boundarySphere_iff]; simp
      exact (inr_ne_inl _ _ h0 _) (h.symm.trans (inr_of_mem _ _ hd))
    · have := inr_injOn (boundarySphere (n + 1)) (attachingMap g) hd (by rw [mem_compl_iff, mem_boundarySphere_iff]; simp) h
      exact congrArg Subtype.val this
  · intro h; congr 1; exact Subtype.ext h

abbrev PuncturedClosedBall (n : ℕ) : Type := {d : SupNormUnitClosedBall (n + 1) // (d : Fin (n + 1) → ℝ) ≠ 0}

def centreComplParametrization : C ⊕ PuncturedClosedBall n → centreCompl g :=
  Sum.elim (fun c => ⟨baseInclusion g c, range_baseInclusion_subset_centreCompl g ⟨c, rfl⟩⟩)
    (fun d => ⟨inr _ (attachingMap g) d.1, (inr_mem_centreCompl_iff g d.1).mpr d.2⟩)

lemma continuous_centreComplParametrization : Continuous (centreComplParametrization g) :=
  continuous_sum_dom.mpr ⟨((baseInclusion g).continuous).subtype_mk _,
    ((inr _ _).continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma surjective_centreComplParametrization : Function.Surjective (centreComplParametrization g) := by
  rintro ⟨q, hq⟩
  induction q using AdjunctionSpace.ind with
  | hl c => exact ⟨Sum.inl c, rfl⟩
  | hr d => exact ⟨Sum.inr ⟨d, (inr_mem_centreCompl_iff g d).mp hq⟩, rfl⟩

lemma isQuotientMap_centreComplParametrization : IsQuotientMap (centreComplParametrization g) := by
  refine (isQuotientMap_iff _).mpr ⟨.of_isOpen_preimage_iff_isOpen fun U => ⟨fun hU => ?_, fun hU => hU.preimage (continuous_centreComplParametrization g)⟩, surjective_centreComplParametrization g⟩
  have hopen : IsOpen (Subtype.val '' U : Set (Cofiber g)) := by
    rw [← (isQuotientMap_mk (boundarySphere (n + 1)) (attachingMap g)).isOpen_preimage, isOpen_sum_iff]
    constructor
    · have : Sum.inl ⁻¹' (mk (boundarySphere (n + 1)) (attachingMap g) ⁻¹' (Subtype.val '' U)) = Sum.inl ⁻¹' (centreComplParametrization g ⁻¹' U) := by
        ext c
        simp only [mem_preimage, mk_inl, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
        constructor
        · rintro ⟨h, hU⟩; exact hU
        · intro hU; exact ⟨range_baseInclusion_subset_centreCompl g ⟨c, rfl⟩, hU⟩
      rw [this]; exact hU.preimage continuous_inl
    · have hsub : Sum.inr ⁻¹' (mk (boundarySphere (n + 1)) (attachingMap g) ⁻¹' (Subtype.val '' U)) =
          Subtype.val '' (Sum.inr ⁻¹' (centreComplParametrization g ⁻¹' U) : Set (PuncturedClosedBall n)) := by
        ext d
        simp only [mem_preimage, mk_inr, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
        constructor
        · rintro ⟨hA, hU⟩
          exact ⟨(inr_mem_centreCompl_iff g d).mp hA, hU⟩
        · rintro ⟨hd, hU⟩; exact ⟨(inr_mem_centreCompl_iff g d).mpr hd, hU⟩
      rw [hsub]
      exact (isOpen_compl_singleton.preimage continuous_subtype_val).isOpenMap_subtype_val _
        (hU.preimage continuous_inr)
  exact ⟨Subtype.val '' U, hopen, by rw [Subtype.val_injective.preimage_image]⟩

def centreComplDeformationSum (q : I × (C ⊕ PuncturedClosedBall n)) : centreCompl g :=
  match q.2 with
  | Sum.inl c => centreComplParametrization g (Sum.inl c)
  | Sum.inr d => ⟨inr _ (attachingMap g) ⟨radialHomotopy q.1 d.1, radialHomotopy_mem_closedBall q.1.2 d.1.2 d.2⟩,
      (inr_mem_centreCompl_iff g _).mpr (radialHomotopy_ne_zero q.1.2 d.2)⟩

lemma centreComplDeformationSum_inl (t : I) (c : C) : centreComplDeformationSum g (t, Sum.inl c) = centreComplParametrization g (Sum.inl c) := rfl

lemma coe_centreComplDeformationSum_inr (t : I) (d : PuncturedClosedBall n) :
    ((centreComplDeformationSum g (t, Sum.inr d) : centreCompl g) : Cofiber g) = inr _ (attachingMap g) ⟨radialHomotopy t d.1, radialHomotopy_mem_closedBall t.2 d.1.2 d.2⟩ := rfl

lemma centreComplDeformationSum_of_mem_boundarySphere (t : I) (d : PuncturedClosedBall n) (hd : d.1 ∈ boundarySphere (n + 1)) :
    centreComplDeformationSum g (t, Sum.inr d) = centreComplParametrization g (Sum.inr d) := by
  apply Subtype.ext
  rw [coe_centreComplDeformationSum_inr]
  show _ = inr _ (attachingMap g) d.1
  congr 1; apply Subtype.ext
  exact radialHomotopy_of_norm_eq_one _ ((mem_boundarySphere_iff _).mp hd)

lemma continuous_centreComplDeformationSum : Continuous (centreComplDeformationSum g) := by
  have h2 : Continuous (fun q : I × PuncturedClosedBall n => radialHomotopy (q.1 : ℝ) (q.2.1 : Fin (n + 1) → ℝ)) :=
    continuousOn_radialHomotopy.comp_continuous (f := fun q : I × PuncturedClosedBall n => ((q.1 : ℝ), (q.2.1 : Fin (n + 1) → ℝ)))
      (by fun_prop) fun q => ⟨mem_univ _, q.2.2⟩
  have hcont : Continuous ((Sum.elim (fun q : I × C => centreComplParametrization g (Sum.inl q.2))
      (fun q : I × PuncturedClosedBall n => (⟨inr _ (attachingMap g) ⟨radialHomotopy q.1 q.2.1,
        radialHomotopy_mem_closedBall q.1.2 q.2.1.2 q.2.2⟩, (inr_mem_centreCompl_iff g _).mpr (radialHomotopy_ne_zero q.1.2 q.2.2)⟩ : centreCompl g))) ∘
      (Homeomorph.prodSumDistrib (X := I) (Y := C) (Z := PuncturedClosedBall n))) := by
    refine (Continuous.sumElim ?_ ?_).comp (Homeomorph.continuous _)
    · exact ((baseInclusion g).continuous.comp continuous_snd).subtype_mk _
    · exact ((inr _ _).continuous.comp (h2.subtype_mk _)).subtype_mk _
  convert hcont using 1
  funext q; rcases q with ⟨t, c | d⟩ <;> rfl

def centreComplDeformationFun (t : I) (a : centreCompl g) : centreCompl g := by
  classical
  exact if h : ∃ d : PuncturedClosedBall n, centreComplParametrization g (Sum.inr d) = a then centreComplDeformationSum g (t, Sum.inr h.choose) else a

lemma centreComplDeformationFun_centreComplParametrization (t : I) (p : C ⊕ PuncturedClosedBall n) : centreComplDeformationFun g t (centreComplParametrization g p) = centreComplDeformationSum g (t, p) := by
  classical
  unfold centreComplDeformationFun
  split_ifs with h
  · have he : centreComplParametrization g (Sum.inr h.choose) = centreComplParametrization g p := h.choose_spec
    rcases p with c | d
    · have he' : inr _ (attachingMap g) h.choose.1 = inl _ _ c := congrArg Subtype.val he
      obtain ⟨hb, -⟩ := (inr_eq_inl_iff _ _).mp he'
      rw [centreComplDeformationSum_of_mem_boundarySphere g t _ hb, he]; rfl
    · have he' : inr _ (attachingMap g) h.choose.1 = inr _ _ d.1 := congrArg Subtype.val he
      rcases (inr_eq_inr_iff _ _).mp he' with hdd | ⟨hb, hb', -⟩
      · have : h.choose = d := Subtype.ext hdd
        rw [this]
      · rw [centreComplDeformationSum_of_mem_boundarySphere g t _ hb, he, centreComplDeformationSum_of_mem_boundarySphere g t _ hb']
  · rcases p with c | d
    · rfl
    · exact absurd ⟨d, rfl⟩ h

lemma continuous_centreComplDeformationFun : Continuous (fun q : I × centreCompl g => centreComplDeformationFun g q.1 q.2) := by
  apply (isQuotientMap_centreComplParametrization g).continuous_lift_prod_right
  have : (fun p : I × (C ⊕ PuncturedClosedBall n) => centreComplDeformationFun g p.1 (centreComplParametrization g p.2)) = centreComplDeformationSum g := by
    funext p; exact centreComplDeformationFun_centreComplParametrization g p.1 p.2
  rw [this]; exact continuous_centreComplDeformationSum g

lemma centreComplDeformationFun_zero (a : centreCompl g) : centreComplDeformationFun g 0 a = a := by
  obtain ⟨p, rfl⟩ := surjective_centreComplParametrization g a
  rw [centreComplDeformationFun_centreComplParametrization]
  rcases p with c | d
  · rfl
  · apply Subtype.ext; rw [coe_centreComplDeformationSum_inr]; show _ = inr _ _ d.1; congr 1; apply Subtype.ext
    exact radialHomotopy_zero _

lemma centreComplDeformationFun_of_mem_range (t : I) {a : centreCompl g} (ha : (a : Cofiber g) ∈ range (baseInclusion g)) : centreComplDeformationFun g t a = a := by
  obtain ⟨c, hc⟩ := ha
  have : a = centreComplParametrization g (Sum.inl c) := Subtype.ext hc.symm
  rw [this, centreComplDeformationFun_centreComplParametrization]; rfl

lemma centreComplDeformationFun_one_mem_range (a : centreCompl g) : ((centreComplDeformationFun g 1 a : centreCompl g) : Cofiber g) ∈ range (baseInclusion g) := by
  obtain ⟨p, rfl⟩ := surjective_centreComplParametrization g a
  rw [centreComplDeformationFun_centreComplParametrization]
  rcases p with c | d
  · exact ⟨c, rfl⟩
  · rw [coe_centreComplDeformationSum_inr]
    have hb : (⟨radialHomotopy (1 : I) d.1, radialHomotopy_mem_closedBall (1 : I).2 d.1.2 d.2⟩ : SupNormUnitClosedBall (n + 1)) ∈ boundarySphere (n + 1) := by
      rw [mem_boundarySphere_iff]; show ‖radialHomotopy 1 (d.1 : Fin (n + 1) → ℝ)‖ = 1
      rw [radialHomotopy_one]; exact norm_radialProjection d.2
    rw [inr_of_mem _ _ hb]; exact ⟨_, rfl⟩

def rangeInclusionCentreCompl : C(range (baseInclusion g), centreCompl g) := ⟨Set.inclusion (range_baseInclusion_subset_centreCompl g), continuous_inclusion _⟩

def centreComplRetraction : C(centreCompl g, range (baseInclusion g)) :=
  ⟨fun a => ⟨centreComplDeformationFun g 1 a, centreComplDeformationFun_one_mem_range g a⟩,
    (continuous_subtype_val.comp ((continuous_centreComplDeformationFun g).comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩

lemma centreComplRetraction_rangeInclusionCentreCompl (c : range (baseInclusion g)) : centreComplRetraction g (rangeInclusionCentreCompl g c) = c := by
  apply Subtype.ext
  show ((centreComplDeformationFun g 1 (rangeInclusionCentreCompl g c) : centreCompl g) : Cofiber g) = c
  rw [centreComplDeformationFun_of_mem_range g 1 (by exact c.2)]; rfl

def centreComplDeformation : (ContinuousMap.id (centreCompl g)).HomotopyRel ((rangeInclusionCentreCompl g).comp (centreComplRetraction g)) (Subtype.val ⁻¹' range (baseInclusion g)) where
  toFun q := centreComplDeformationFun g q.1 q.2
  continuous_toFun := continuous_centreComplDeformationFun g
  map_zero_left := centreComplDeformationFun_zero g
  map_one_left _ := rfl
  prop' t a ha := centreComplDeformationFun_of_mem_range g t ha

def centreComplHomotopyEquiv : ContinuousMap.HomotopyEquiv (range (baseInclusion g)) (centreCompl g) where
  toFun := rangeInclusionCentreCompl g
  invFun := centreComplRetraction g
  left_inv := by
    have : (centreComplRetraction g).comp (rangeInclusionCentreCompl g) = ContinuousMap.id _ := by ext1 c; exact centreComplRetraction_rangeInclusionCentreCompl g c
    rw [this]
  right_inv := ⟨(centreComplDeformation g).toHomotopy.symm⟩

@[simp] lemma centreComplHomotopyEquiv_toFun : (centreComplHomotopyEquiv g).toFun = rangeInclusionCentreCompl g := rfl

lemma radialL2ToSupNorm_smul {m : ℕ} {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin m)) :
    radialL2ToSupNorm (c • z) = c • radialL2ToSupNorm z := by
  by_cases hz : z = 0
  · subst hz; simp [radialL2ToSupNorm]
  · have hz' : EuclideanSpace.equiv (Fin m) ℝ z ≠ 0 := by
      rwa [Ne, (EuclideanSpace.equiv (Fin m) ℝ).map_eq_zero_iff]
    rw [radialL2ToSupNorm, radialL2ToSupNorm, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg hc.le, smul_smul,
      mul_div_mul_left _ _ hc.ne', mul_comm, ← smul_smul]

def openCellCoord (a : openCell g) : EuclideanSpace ℝ (Fin (n + 1)) := by
  classical
  exact if h : ∃ d : SupNormUnitClosedBall (n + 1), d ∉ boundarySphere (n + 1) ∧ inr _ (attachingMap g) d = a then radialSupNormToL2 (h.choose : Fin (n + 1) → ℝ)
    else 0

lemma openCellCoord_inr (d : SupNormUnitClosedBall (n + 1)) (hd : d ∉ boundarySphere (n + 1)) (ha : inr _ (attachingMap g) d ∈ openCell g) :
    openCellCoord g ⟨inr _ (attachingMap g) d, ha⟩ = radialSupNormToL2 (d : Fin (n + 1) → ℝ) := by
  classical
  have h : ∃ d' : SupNormUnitClosedBall (n + 1), d' ∉ boundarySphere (n + 1) ∧ inr _ (attachingMap g) d' = inr _ (attachingMap g) d := ⟨d, hd, rfl⟩
  unfold openCellCoord
  rw [dif_pos h, inr_injOn _ _ h.choose_spec.1 hd h.choose_spec.2]

lemma openCellCoord_characteristicMap (z : L2UnitClosedBall (n + 1)) (hz : ‖(z : EuclideanSpace ℝ (Fin (n + 1)))‖ < 1) (ha : characteristicMap g z ∈ openCell g) :
    openCellCoord g ⟨characteristicMap g z, ha⟩ = z := by
  have hd : (supNormBallHomeomorphL2Ball (n + 1)).symm z ∉ boundarySphere (n + 1) := by
    rw [mem_boundarySphere_iff_supNormBallHomeomorphL2Ball_mem, Homeomorph.apply_symm_apply, mem_unitBallBoundary_iff]; exact hz.ne
  show openCellCoord g ⟨inr _ (attachingMap g) ((supNormBallHomeomorphL2Ball (n + 1)).symm z), _⟩ = _
  erw [openCellCoord_inr g _ hd]
  show radialSupNormToL2 (radialL2ToSupNorm (z : EuclideanSpace ℝ (Fin (n + 1)))) = z
  exact radialSupNormToL2_radialL2ToSupNorm _

lemma norm_openCellCoord_lt_one (a : openCell g) : ‖openCellCoord g a‖ < 1 := by
  obtain ⟨_, ha⟩ := a
  have ha' := ha; rw [openCell_eq_image] at ha'
  obtain ⟨d, hd, rfl⟩ := ha'
  rw [openCellCoord_inr g d hd, norm_radialSupNormToL2]
  have := mem_closedBall_zero_iff.mp d.2
  exact lt_of_le_of_ne this (fun h => hd ((mem_boundarySphere_iff d).mpr h))

lemma inr_mem_openCell_iff (d : SupNormUnitClosedBall (n + 1)) : inr _ (attachingMap g) d ∈ openCell g ↔ d ∉ boundarySphere (n + 1) := by
  rw [openCell_eq_image]
  constructor
  · rintro ⟨d', hd', h⟩
    rcases (inr_eq_inr_iff _ _).mp h with rfl | ⟨hb, -, -⟩
    · exact hd'
    · exact absurd hb hd'
  · intro hd; exact ⟨d, hd, rfl⟩

lemma continuous_openCellCoord : Continuous (openCellCoord g) := by
  have hemb := isOpenEmbedding_restrict_compl_inr (boundarySphere (n + 1)) (attachingMap g) (isClosed_boundarySphere _)
  let e := hemb.isEmbedding.toHomeomorph
  have hrange : range ((boundarySphere (n + 1))ᶜ.domRestrict (inr (boundarySphere (n + 1)) (attachingMap g))) = openCell g := by
    rw [Set.range_domRestrict, openCell_eq_image]
  let e' : ((boundarySphere (n + 1))ᶜ : Set (SupNormUnitClosedBall (n + 1))) ≃ₜ openCell g := e.trans (Homeomorph.setCongr hrange)
  have : openCellCoord g = (fun y : ((boundarySphere (n + 1))ᶜ : Set (SupNormUnitClosedBall (n + 1))) => radialSupNormToL2 (y.1 : Fin (n + 1) → ℝ)) ∘ e'.symm := by
    funext a
    obtain ⟨y, rfl⟩ := e'.surjective a
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    exact openCellCoord_inr g y.1 y.2 _
  rw [this]
  exact (continuous_radialSupNormToL2.comp (continuous_subtype_val.comp continuous_subtype_val)).comp e'.symm.continuous

def openCellOfBall (z : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : openCell g :=
  ⟨characteristicMap g ⟨z, ball_subset_closedBall z.2⟩, by
    rw [characteristicMap_apply, inr_mem_openCell_iff, mem_boundarySphere_iff_supNormBallHomeomorphL2Ball_mem, Homeomorph.apply_symm_apply, mem_unitBallBoundary_iff]
    exact (mem_ball_zero_iff.mp z.2).ne⟩

lemma characteristicMap_openCellCoord (a : openCell g) :
    characteristicMap g ⟨openCellCoord g a, ball_subset_closedBall (mem_ball_zero_iff.mpr (norm_openCellCoord_lt_one g a))⟩ = a := by
  obtain ⟨_, ha⟩ := a
  have ha' := ha; rw [openCell_eq_image] at ha'
  obtain ⟨d, hd, rfl⟩ := ha'
  have h1 : openCellCoord g ⟨inr _ _ d, ha⟩ = radialSupNormToL2 (d : Fin (n + 1) → ℝ) := openCellCoord_inr g d hd _
  rw [characteristicMap_apply]
  congr 1
  apply Subtype.ext
  show radialL2ToSupNorm (openCellCoord g ⟨inr _ _ d, ha⟩) = (d : Fin (n + 1) → ℝ)
  rw [h1]; exact radialL2ToSupNorm_radialSupNormToL2 _

def openCellHomeomorphBall : openCell g ≃ₜ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 where
  toFun a := ⟨openCellCoord g a, mem_ball_zero_iff.mpr (norm_openCellCoord_lt_one g a)⟩
  invFun := openCellOfBall g
  left_inv a := Subtype.ext (characteristicMap_openCellCoord g a)
  right_inv z := Subtype.ext (openCellCoord_characteristicMap g ⟨(z : EuclideanSpace ℝ (Fin (n + 1))), ball_subset_closedBall z.2⟩
    (mem_ball_zero_iff.mp z.2) _)
  continuous_toFun := (continuous_openCellCoord g).subtype_mk _
  continuous_invFun := ((characteristicMap g).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

@[simp] lemma openCellHomeomorphBall_apply_coe (a : openCell g) : ((openCellHomeomorphBall g a : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : EuclideanSpace ℝ (Fin (n + 1))) = openCellCoord g a := rfl

instance instContractibleSpaceOpenCell : ContractibleSpace (openCell g) := by
  haveI : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  exact (openCellHomeomorphBall g).contractibleSpace

lemma mem_puncturedOpenCell_iff (a : openCell g) : (a : Cofiber g) ∈ puncturedOpenCell g ↔ openCellCoord g a ≠ 0 := by
  obtain ⟨_, ha⟩ := a
  have ha' := ha; rw [openCell_eq_image] at ha'
  obtain ⟨d, hd, rfl⟩ := ha'
  rw [puncturedOpenCell, mem_inter_iff, and_iff_left ha, inr_mem_centreCompl_iff, openCellCoord_inr g d hd]
  have : radialSupNormToL2 (d : Fin (n + 1) → ℝ) = 0 ↔ (d : Fin (n + 1) → ℝ) = 0 := by
    rw [← norm_eq_zero, norm_radialSupNormToL2, norm_eq_zero]
  rw [Ne, Ne, this]

def halfRadiusSphereInBall : C(unitSphere n, L2UnitClosedBall (n + 1)) :=
  ⟨fun y => ⟨(1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin (n + 1))), by
    rw [mem_closedBall_zero_iff, norm_smul, show ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 by simpa using y.2]
    norm_num⟩, by fun_prop⟩

lemma norm_halfRadiusSphereInBall (y : unitSphere n) : ‖(halfRadiusSphereInBall y : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 / 2 := by
  show ‖(1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 / 2
  rw [norm_smul, show ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 by simpa using y.2]; norm_num

lemma characteristicMap_halfRadiusSphereInBall_mem (y : unitSphere n) : characteristicMap g (halfRadiusSphereInBall y) ∈ puncturedOpenCell g := by
  have hb : characteristicMap g (halfRadiusSphereInBall y) ∈ openCell g := by
    rw [characteristicMap_apply, inr_mem_openCell_iff, mem_boundarySphere_iff_supNormBallHomeomorphL2Ball_mem, Homeomorph.apply_symm_apply, mem_unitBallBoundary_iff,
      norm_halfRadiusSphereInBall]; norm_num
  rw [mem_puncturedOpenCell_iff g ⟨_, hb⟩, openCellCoord_characteristicMap g _ (by rw [norm_halfRadiusSphereInBall]; norm_num), ← norm_ne_zero_iff, norm_halfRadiusSphereInBall]
  norm_num

def halfRadiusSphere : C(unitSphere n, puncturedOpenCell g) := ⟨fun y => ⟨characteristicMap g (halfRadiusSphereInBall y), characteristicMap_halfRadiusSphereInBall_mem g y⟩, by fun_prop⟩

@[simp] lemma halfRadiusSphere_apply_coe (y : unitSphere n) : ((halfRadiusSphere g y : puncturedOpenCell g) : Cofiber g) = characteristicMap g (halfRadiusSphereInBall y) := rfl

def puncturedOpenCellInclusion : C(puncturedOpenCell g, centreCompl g) := ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩

theorem centreComplRetraction_halfRadiusSphere (y : unitSphere n) :
    centreComplRetraction g (puncturedOpenCellInclusion g (halfRadiusSphere g y)) = homeomorphRangeBaseInclusion g (g y) := by
  apply Subtype.ext
  show ((centreComplDeformationFun g 1 (puncturedOpenCellInclusion g (halfRadiusSphere g y)) : centreCompl g) : Cofiber g) = baseInclusion g (g y)
  let d : PuncturedClosedBall n := ⟨(supNormBallHomeomorphL2Ball (n + 1)).symm (halfRadiusSphereInBall y), by
    show radialL2ToSupNorm ((halfRadiusSphereInBall y : L2UnitClosedBall (n + 1)) : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0
    rw [← norm_ne_zero_iff, norm_radialL2ToSupNorm, norm_halfRadiusSphereInBall]; norm_num⟩
  have hψ : puncturedOpenCellInclusion g (halfRadiusSphere g y) = centreComplParametrization g (Sum.inr d) := Subtype.ext rfl
  rw [hψ, centreComplDeformationFun_centreComplParametrization, coe_centreComplDeformationSum_inr]
  have hproj : radialHomotopy (1 : I) (d.1 : Fin (n + 1) → ℝ) = radialL2ToSupNorm (y : EuclideanSpace ℝ (Fin (n + 1))) := by
    show radialHomotopy 1 (radialL2ToSupNorm ((1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin (n + 1))))) = _
    rw [radialHomotopy_one, radialL2ToSupNorm_smul (by norm_num), radialProjection, norm_smul, norm_radialL2ToSupNorm,
      show ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 by simpa using y.2, smul_smul]
    norm_num
  have hb : (⟨radialHomotopy (1 : I) (d.1 : Fin (n + 1) → ℝ), radialHomotopy_mem_closedBall (1 : I).2 d.1.2 d.2⟩ : SupNormUnitClosedBall (n + 1)) =
      ((unitSphereHomeomorphBoundarySphere n y : boundarySphere (n + 1)) : SupNormUnitClosedBall (n + 1)) := Subtype.ext hproj
  rw [hb, inr_coe]
  show baseInclusion g (attachingMap g (unitSphereHomeomorphBoundarySphere n y)) = _
  rw [attachingMap_apply, Homeomorph.symm_apply_apply]

def puncturedOpenCellCoord (a : puncturedOpenCell g) : EuclideanSpace ℝ (Fin (n + 1)) := openCellCoord g ⟨a, a.2.2⟩

lemma continuous_puncturedOpenCellCoord : Continuous (puncturedOpenCellCoord g) :=
  (continuous_openCellCoord g).comp (continuous_subtype_val.subtype_mk _)

lemma puncturedOpenCellCoord_ne_zero (a : puncturedOpenCell g) : puncturedOpenCellCoord g a ≠ 0 := (mem_puncturedOpenCell_iff g ⟨a, a.2.2⟩).mp a.2

lemma norm_puncturedOpenCellCoord_pos (a : puncturedOpenCell g) : 0 < ‖puncturedOpenCellCoord g a‖ := norm_pos_iff.mpr (puncturedOpenCellCoord_ne_zero g a)

lemma norm_puncturedOpenCellCoord_lt_one (a : puncturedOpenCell g) : ‖puncturedOpenCellCoord g a‖ < 1 := norm_openCellCoord_lt_one g _

lemma puncturedOpenCellCoord_halfRadiusSphere (y : unitSphere n) : puncturedOpenCellCoord g (halfRadiusSphere g y) = (1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin (n + 1))) :=
  openCellCoord_characteristicMap g (halfRadiusSphereInBall y) (by rw [norm_halfRadiusSphereInBall]; norm_num) _

lemma openCellCoord_openCellOfBall (w : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    openCellCoord g (openCellOfBall g w) = (w : EuclideanSpace ℝ (Fin (n + 1))) :=
  congrArg Subtype.val ((openCellHomeomorphBall g).apply_symm_apply w)

def puncturedOpenCellOfCoord (z : EuclideanSpace ℝ (Fin (n + 1))) (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) : puncturedOpenCell g :=
  ⟨(openCellOfBall g ⟨z, mem_ball_zero_iff.mpr hz1⟩ : Cofiber g),
    (mem_puncturedOpenCell_iff g (openCellOfBall g ⟨z, mem_ball_zero_iff.mpr hz1⟩)).mpr (by rw [openCellCoord_openCellOfBall]; exact hz0)⟩

lemma puncturedOpenCellOfCoord_coe (z : EuclideanSpace ℝ (Fin (n + 1))) (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    ((puncturedOpenCellOfCoord g z hz0 hz1 : puncturedOpenCell g) : Cofiber g) = characteristicMap g ⟨z, mem_closedBall_zero_iff.mpr hz1.le⟩ := rfl

lemma puncturedOpenCellOfCoord_congr {z z' : EuclideanSpace ℝ (Fin (n + 1))} (h : z = z') (hz0 hz1 hz0' hz1') :
    puncturedOpenCellOfCoord g z hz0 hz1 = puncturedOpenCellOfCoord g z' hz0' hz1' := by subst h; rfl

lemma puncturedOpenCellOfCoord_puncturedOpenCellCoord (a : puncturedOpenCell g) : puncturedOpenCellOfCoord g (puncturedOpenCellCoord g a) (puncturedOpenCellCoord_ne_zero g a) (norm_puncturedOpenCellCoord_lt_one g a) = a := by
  apply Subtype.ext
  exact characteristicMap_openCellCoord g ⟨a, a.2.2⟩

lemma norm_inv_smul_puncturedOpenCellCoord (a : puncturedOpenCell g) : ‖‖puncturedOpenCellCoord g a‖⁻¹ • puncturedOpenCellCoord g a‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_puncturedOpenCellCoord_pos g a).ne']

def puncturedOpenCellToSphereFun (a : puncturedOpenCell g) : unitSphere n :=
  ⟨‖puncturedOpenCellCoord g a‖⁻¹ • puncturedOpenCellCoord g a, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_puncturedOpenCellCoord g a)⟩

lemma continuous_puncturedOpenCellToSphereFun : Continuous (puncturedOpenCellToSphereFun g) :=
  ((((continuous_puncturedOpenCellCoord g).norm).inv₀ fun a => (norm_puncturedOpenCellCoord_pos g a).ne').smul (continuous_puncturedOpenCellCoord g)).subtype_mk _

def puncturedOpenCellToSphere : C(puncturedOpenCell g, unitSphere n) := ⟨puncturedOpenCellToSphereFun g, continuous_puncturedOpenCellToSphereFun g⟩

lemma puncturedOpenCellToSphere_apply_coe (a : puncturedOpenCell g) :
    ((puncturedOpenCellToSphere g a : unitSphere n) : EuclideanSpace ℝ (Fin (n + 1))) = ‖puncturedOpenCellCoord g a‖⁻¹ • puncturedOpenCellCoord g a := rfl

lemma puncturedOpenCellToSphere_halfRadiusSphere (y : unitSphere n) : puncturedOpenCellToSphere g (halfRadiusSphere g y) = y := by
  apply Subtype.ext
  rw [puncturedOpenCellToSphere_apply_coe, puncturedOpenCellCoord_halfRadiusSphere, norm_smul,
    show ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 by simpa using y.2, smul_smul]
  norm_num

def radialScale (t : I) (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ := (1 - (t : ℝ)) + (t : ℝ) * (2 * ‖z‖)⁻¹

lemma radialScale_pos (t : I) {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) : 0 < radialScale t z := by
  have hk : 0 < (2 * ‖z‖)⁻¹ := by have := norm_pos_iff.mpr hz; positivity
  unfold radialScale
  by_cases ht : (t : ℝ) = 0
  · rw [ht]; norm_num
  · have : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    nlinarith [t.2.2, mul_pos this hk]

lemma norm_radialScale_smul_lt_one (t : I) {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) (hz1 : ‖z‖ < 1) :
    ‖radialScale t z • z‖ < 1 := by
  have hzp := norm_pos_iff.mpr hz
  rw [norm_smul, Real.norm_of_nonneg (radialScale_pos t hz).le, radialScale, add_mul, mul_assoc, inv_mul_eq_div,
    mul_comm (2 : ℝ) ‖z‖, ← div_div, div_self hzp.ne']
  nlinarith [t.2.1, t.2.2]

def puncturedOpenCellHomotopy : (ContinuousMap.id (puncturedOpenCell g)).Homotopy ((halfRadiusSphere g).comp (puncturedOpenCellToSphere g)) where
  toFun q := puncturedOpenCellOfCoord g (radialScale q.1 (puncturedOpenCellCoord g q.2) • puncturedOpenCellCoord g q.2)
    (smul_ne_zero (radialScale_pos q.1 (puncturedOpenCellCoord_ne_zero g q.2)).ne' (puncturedOpenCellCoord_ne_zero g q.2))
    (norm_radialScale_smul_lt_one q.1 (puncturedOpenCellCoord_ne_zero g q.2) (norm_puncturedOpenCellCoord_lt_one g q.2))
  continuous_toFun := by
    apply Continuous.subtype_mk
    show Continuous fun q : I × puncturedOpenCell g => (openCellOfBall g ⟨radialScale q.1 (puncturedOpenCellCoord g q.2) • puncturedOpenCellCoord g q.2, _⟩ : Cofiber g)
    refine continuous_subtype_val.comp ((openCellHomeomorphBall g).symm.continuous.comp (Continuous.subtype_mk ?_ _))
    have hz : Continuous (fun q : I × puncturedOpenCell g => puncturedOpenCellCoord g q.2) := (continuous_puncturedOpenCellCoord g).comp continuous_snd
    refine (show Continuous (fun q : I × puncturedOpenCell g => radialScale q.1 (puncturedOpenCellCoord g q.2)) from ?_).smul hz
    unfold radialScale
    refine ((continuous_const.sub (by fun_prop)).add ((by fun_prop : Continuous fun q : I × puncturedOpenCell g => (q.1 : ℝ)).mul ?_))
    exact (continuous_const.mul hz.norm).inv₀ fun q => mul_ne_zero two_ne_zero (norm_puncturedOpenCellCoord_pos g q.2).ne'
  map_zero_left a := by
    have h : radialScale 0 (puncturedOpenCellCoord g a) • puncturedOpenCellCoord g a = puncturedOpenCellCoord g a := by simp [radialScale]
    exact (puncturedOpenCellOfCoord_congr g h _ _ (puncturedOpenCellCoord_ne_zero g a) (norm_puncturedOpenCellCoord_lt_one g a)).trans (puncturedOpenCellOfCoord_puncturedOpenCellCoord g a)
  map_one_left a := by
    apply Subtype.ext
    rw [puncturedOpenCellOfCoord_coe]
    show characteristicMap g _ = characteristicMap g (halfRadiusSphereInBall (puncturedOpenCellToSphere g a))
    congr 1; apply Subtype.ext
    show radialScale 1 (puncturedOpenCellCoord g a) • puncturedOpenCellCoord g a = (1 / 2 : ℝ) • ((puncturedOpenCellToSphere g a : unitSphere n) : EuclideanSpace ℝ (Fin (n + 1)))
    rw [puncturedOpenCellToSphere_apply_coe, smul_smul]
    congr 1
    simp only [radialScale, Set.Icc.coe_one, mul_inv_rev]
    ring

def sphereHomotopyEquivPuncturedOpenCell : ContinuousMap.HomotopyEquiv (unitSphere n) (puncturedOpenCell g) where
  toFun := halfRadiusSphere g
  invFun := puncturedOpenCellToSphere g
  left_inv := by
    have : (puncturedOpenCellToSphere g).comp (halfRadiusSphere g) = ContinuousMap.id _ := by ext1 y; exact puncturedOpenCellToSphere_halfRadiusSphere g y
    rw [this]
  right_inv := ⟨(puncturedOpenCellHomotopy g).symm⟩

@[simp] lemma sphereHomotopyEquivPuncturedOpenCell_toFun : (sphereHomotopyEquivPuncturedOpenCell g).toFun = halfRadiusSphere g := rfl

lemma puncturedOpenCell_eq_image : (puncturedOpenCell g : Set (Cofiber g)) =
    (fun z : EuclideanSpace ℝ (Fin (n + 1)) => characteristicMap g ⟨(1 + ‖z‖)⁻¹ • z, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
      rw [inv_mul_le_iff₀ (by positivity)]; linarith [norm_nonneg z]⟩) '' {0}ᶜ := by
  apply Subset.antisymm
  · intro a ha
    let w := puncturedOpenCellCoord g ⟨a, ha⟩
    have hw0 : w ≠ 0 := puncturedOpenCellCoord_ne_zero g ⟨a, ha⟩
    have hw1 : ‖w‖ < 1 := norm_puncturedOpenCellCoord_lt_one g ⟨a, ha⟩
    refine ⟨(1 - ‖w‖)⁻¹ • w, smul_ne_zero (inv_ne_zero (by linarith)) hw0, ?_⟩
    have h1w : (1 - ‖w‖) ≠ 0 := by linarith
    have hscal : (1 + ‖(1 - ‖w‖)⁻¹ • w‖)⁻¹ • (1 - ‖w‖)⁻¹ • w = w := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), smul_smul]
      have hprod : (1 + (1 - ‖w‖)⁻¹ * ‖w‖) * (1 - ‖w‖) = 1 := by
        rw [add_mul, one_mul, mul_comm ((1 - ‖w‖)⁻¹) ‖w‖, mul_assoc, inv_mul_cancel₀ h1w, mul_one]; ring
      rw [← mul_inv, hprod, inv_one, one_smul]
    have := congrArg Subtype.val (puncturedOpenCellOfCoord_puncturedOpenCellCoord g ⟨a, ha⟩)
    simp only at this
    rw [← this]
    show characteristicMap g _ = characteristicMap g _
    congr 1; exact Subtype.ext hscal
  · rintro _ ⟨z, hz, rfl⟩
    have hz0 : (1 + ‖z‖)⁻¹ • z ≠ 0 := smul_ne_zero (inv_ne_zero (by positivity)) hz
    have hz1 : ‖(1 + ‖z‖)⁻¹ • z‖ < 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ (by positivity)]
      linarith
    exact (puncturedOpenCellOfCoord g _ hz0 hz1).2

lemma isPathConnected_puncturedOpenCell (hn : 1 ≤ n) : IsPathConnected (puncturedOpenCell g) := by
  rw [puncturedOpenCell_eq_image]
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast Nat.lt_succ_of_le hn
  exact (isPathConnected_compl_singleton_of_one_lt_rank hrank 0).image
    ((characteristicMap g).continuous.comp (Continuous.subtype_mk
      (((continuous_const.add continuous_norm).inv₀ fun z => (by have := norm_nonneg z; linarith : (1 : ℝ) + ‖z‖ ≠ 0)).smul continuous_id) _))

theorem simplyConnectedSpace_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (e : ContinuousMap.HomotopyEquiv X Y) : SimplyConnectedSpace Y := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨G⟩ := e.right_inv
  have hpc : PathConnectedSpace Y := by
    refine ⟨⟨e.toFun x₀⟩, fun y y' => ?_⟩
    have hy : ∀ y : Y, Joined (e.toFun (e.invFun y)) y := fun y =>
      ⟨{ toFun := fun t => G (t, y), continuous_toFun := by fun_prop,
         source' := G.apply_zero y, target' := G.apply_one y }⟩
    have hx : Joined (e.toFun (e.invFun y)) (e.toFun (e.invFun y')) :=
      ⟨((PathConnectedSpace.somePath (e.invFun y) (e.invFun y')).map e.toFun.continuous)⟩
    exact ((hy y).symm.trans hx).trans (hy y')
  have h1 : Subsingleton (FundamentalGroup Y (e.toFun x₀)) := by
    have hb := HomotopyGroup.bijective_map_of_homotopyEquiv (N := Fin 1) e x₀
    have hX : Subsingleton (HomotopyGroup (Fin 1) X x₀) :=
      (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x₀)).subsingleton_congr.mpr
        (inferInstanceAs (Subsingleton (Path.Homotopic.Quotient x₀ x₀)))
    have hY : Subsingleton (HomotopyGroup (Fin 1) Y (e.toFun x₀)) :=
      ⟨fun a b => by obtain ⟨a', rfl⟩ := hb.2 a; obtain ⟨b', rfl⟩ := hb.2 b; rw [Subsingleton.elim a' b']⟩
    exact (HomotopyGroup.pi1EquivFundamentalGroup (X := Y) (x := e.toFun x₀)).subsingleton_congr.mp hY
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hpc, fun y γ => ?_⟩
  haveI : Subsingleton (FundamentalGroup Y y) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (e.toFun x₀) y).toEquiv.subsingleton_congr.mp h1
  exact Quotient.exact (Subsingleton.elim (α := FundamentalGroup Y y) ⟦γ⟧ ⟦Path.refl y⟧)

instance instSimplyConnectedSpaceRangeBaseInclusion [SimplyConnectedSpace C] : SimplyConnectedSpace (range (baseInclusion g)) :=
  simplyConnectedSpace_of_homotopyEquiv (homeomorphRangeBaseInclusion g).toHomotopyEquiv

instance instSimplyConnectedSpaceCentreCompl [SimplyConnectedSpace C] : SimplyConnectedSpace (centreCompl g) :=
  simplyConnectedSpace_of_homotopyEquiv (centreComplHomotopyEquiv g)

theorem simplyConnectedSpace_cofiber [SimplyConnectedSpace C] (hn : 1 ≤ n) : SimplyConnectedSpace (Cofiber g) :=
  ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion.simplyConnectedSpace_of_isOpen_union (isOpen_centreCompl g) (isOpen_openCell g) (centreCompl_union_openCell g)
    (isPathConnected_puncturedOpenCell g hn)

end CellAttachmentCofiber

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
