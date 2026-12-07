import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.ClopenPartitionAdditivity
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartBallLocalHomology
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToHomologyMap
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Set Topology
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

attribute [local instance] Abelian.hasFiniteBiproducts

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.FinitePointLocalization

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)
variable {S : Type} [TopologicalSpace S] [T2Space S] {ι : Type} [Fintype ι] [DecidableEq ι]
  (x : ι → S) (V : ι → Set S) (hV : ∀ i, IsOpen (V i)) (hxV : ∀ i, x i ∈ V i)
  (hdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j))

abbrev pointSet : Set S := range x

omit [TopologicalSpace S] [T2Space S] [Fintype ι] [DecidableEq ι] in
include hxV hdisj in
lemma inter_pointSet_eq_singleton (i : ι) : V i ∩ pointSet x = {x i} := by
  ext y; constructor
  · rintro ⟨hy, ⟨j, rfl⟩⟩
    by_contra hne
    have hij : i ≠ j := fun h => hne (by rw [mem_singleton_iff, h])
    exact Set.disjoint_left.1 (hdisj i j hij) hy (hxV j)
  · rintro rfl; exact ⟨hxV i, i, rfl⟩

omit [TopologicalSpace S] [T2Space S] [Fintype ι] [DecidableEq ι] in
include hxV hdisj in
lemma mem_compl_pointSet_of_mem_of_ne (i : ι) {y : S} (hy : y ∈ V i) (hyx : y ≠ x i) : y ∈ (pointSet x)ᶜ := by
  intro hF
  have : y ∈ V i ∩ pointSet x := ⟨hy, hF⟩
  rw [inter_pointSet_eq_singleton x V hxV hdisj] at this
  exact hyx this

def localContribution {Y : Type} [TopologicalSpace Y] (B : Set Y) (G : C(S, Y)) (hG : MapsTo G (pointSet x)ᶜ B) (i : ι) (n : ℕ) :
    singularHomology C R (TopCat.of S) n ⟶ relativeSingularHomology C R (subspaceInclusion (TopCat.of Y) B) n :=
  toRelativeSingularHomology C R (subspaceInclusion (TopCat.of S) ({x i}ᶜ : Set S)) n ≫
    (localHomologyExcisionIso C R (x i) (hV i) (hxV i) n).inv ≫
    relativeSingularHomologyMap C R (interInclusionRight (X := TopCat.of S) ({x i}ᶜ : Set S) (V i)) (subspaceInclusion (TopCat.of Y) B)
      (TopCat.ofHom ⟨fun y => ⟨G y.1, hG (mem_compl_pointSet_of_mem_of_ne x V hxV hdisj i y.2.2 y.2.1)⟩,
        (G.continuous.comp continuous_subtype_val).subtype_mk _⟩)
      (TopCat.ofHom (G.comp ⟨Subtype.val, continuous_subtype_val⟩)) rfl n

abbrev neighbourhoodUnion : Set S := ⋃ i, V i

omit [T2Space S] [Fintype ι] [DecidableEq ι] in
include hV in
lemma isOpen_neighbourhoodUnion : IsOpen (neighbourhoodUnion V) := isOpen_iUnion hV

abbrev pieceInUnion (i : ι) : Set ↥(neighbourhoodUnion V) := Subtype.val ⁻¹' V i

omit [T2Space S] [Fintype ι] [DecidableEq ι] in
include hV hdisj in
lemma isClopen_pieceInUnion (i : ι) : IsClopen (pieceInUnion V i) := by
  refine ⟨⟨?_⟩, (hV i).preimage continuous_subtype_val⟩
  have : (pieceInUnion V i)ᶜ = ⋃ j ∈ ({i}ᶜ : Set ι), pieceInUnion V j := by
    ext y; constructor
    · intro hy
      obtain ⟨j, hj⟩ := mem_iUnion.1 y.2
      have hji : j ≠ i := fun h => hy (h ▸ hj)
      exact mem_iUnion₂.2 ⟨j, hji, hj⟩
    · intro hy hyi
      obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hy
      exact Set.disjoint_left.1 (hdisj j i hji) hj hyi
  rw [this]
  exact isOpen_biUnion fun j _ => (hV j).preimage continuous_subtype_val

omit [TopologicalSpace S] [T2Space S] [Fintype ι] [DecidableEq ι] in
include hdisj in
lemma disjoint_pieceInUnion (i j : ι) (h : i ≠ j) : Disjoint (pieceInUnion V i) (pieceInUnion V j) :=
  Set.disjoint_left.2 fun _ hi hj => Set.disjoint_left.1 (hdisj i j h) hi hj

omit [TopologicalSpace S] [T2Space S] [Fintype ι] [DecidableEq ι] in
lemma exists_mem_pieceInUnion (y : ↥(neighbourhoodUnion V)) : ∃ i, y ∈ pieceInUnion V i := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 y.2; exact ⟨i, hi⟩

omit [Fintype ι] [DecidableEq ι] in
lemma isClosed_pointSet [Finite ι] : IsClosed (pointSet x) := (Set.finite_range x).isClosed

omit [TopologicalSpace S] [T2Space S] [Fintype ι] [DecidableEq ι] in
include hxV in
lemma pointSet_subset_neighbourhoodUnion : pointSet x ⊆ neighbourhoodUnion V := by rintro _ ⟨i, rfl⟩; exact mem_iUnion.2 ⟨i, hxV i⟩

def unionExcisionIso (n : ℕ) : relativeSingularHomology C R (interInclusionRight (X := TopCat.of S) (pointSet x)ᶜ (neighbourhoodUnion V)) n ≅ relativeSingularHomology C R (subspaceInclusion (TopCat.of S) (pointSet x)ᶜ) n :=
  excisionIso C R (TopCat.of S) (pointSet x)ᶜ (neighbourhoodUnion V) (isClosed_pointSet x).isOpen_compl (isOpen_neighbourhoodUnion V hV)
    (eq_univ_of_forall fun y => (em (y ∈ pointSet x)).elim (fun h => Or.inr (pointSet_subset_neighbourhoodUnion x V hxV h)) Or.inl) n

def complPreimageHomeomorphInter : ↥(Subtype.val ⁻¹' (pointSet x)ᶜ : Set ↥(neighbourhoodUnion V)) ≃ₜ ↥((pointSet x)ᶜ ∩ neighbourhoodUnion V) where
  toFun y := ⟨y.1.1, y.2, y.1.2⟩
  invFun y := ⟨⟨y.1, y.2.2⟩, y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def unionPairIso (n : ℕ) : relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥(neighbourhoodUnion V)) (Subtype.val ⁻¹' (pointSet x)ᶜ)) n ≅
    relativeSingularHomology C R (interInclusionRight (X := TopCat.of S) (pointSet x)ᶜ (neighbourhoodUnion V)) n :=
  relativeSingularHomologyIsoOfIsIsoPair C R (subspaceInclusion (TopCat.of ↥(neighbourhoodUnion V)) (Subtype.val ⁻¹' (pointSet x)ᶜ)) (interInclusionRight (X := TopCat.of S) (pointSet x)ᶜ (neighbourhoodUnion V))
    (TopCat.isoOfHomeo (complPreimageHomeomorphInter x V)).hom (𝟙 _) (by rfl) (subspaceInclusion_injective _ _) (interInclusionRight_injective _ _ _) n

def unionIsoBiproduct (n : ℕ) := relativeSingularHomologyIsoBiproductOfClopenPartition C R (TopCat.of ↥(neighbourhoodUnion V)) (pieceInUnion V) (isClopen_pieceInUnion V hV hdisj)
  (disjoint_pieceInUnion V hdisj) (exists_mem_pieceInUnion V) (Subtype.val ⁻¹' (pointSet x)ᶜ) n

section

abbrev complPointSetInclusion : TopCat.of ↥((pointSet x)ᶜ) ⟶ TopCat.of S := subspaceInclusion (TopCat.of S) (pointSet x)ᶜ
abbrev complPointInclusion (i : ι) : TopCat.of ↥(({x i}ᶜ : Set S)) ⟶ TopCat.of S := subspaceInclusion (TopCat.of S) ({x i}ᶜ : Set S)
abbrev pieceComplInclusion (j : ι) : TopCat.of ↥(traceOnPiece (TopCat.of ↥(neighbourhoodUnion V)) (pieceInUnion V) (Subtype.val ⁻¹' (pointSet x)ᶜ) j) ⟶ TopCat.of ↥(pieceInUnion V j) :=
  subspaceInclusion (TopCat.of ↥(pieceInUnion V j)) (traceOnPiece (TopCat.of ↥(neighbourhoodUnion V)) (pieceInUnion V) (Subtype.val ⁻¹' (pointSet x)ᶜ) j)

variable {Y : Type} [TopologicalSpace Y] (B : Set Y) (G : C(S, Y)) (hG : MapsTo G (pointSet x)ᶜ B)

abbrev inducedMap (n : ℕ) : relativeSingularHomology C R (subspaceInclusion (TopCat.of S) (pointSet x)ᶜ) n ⟶ relativeSingularHomology C R (subspaceInclusion (TopCat.of Y) B) n :=
  relativeSingularHomologyMapOfMapsTo C R G hG n

omit [TopologicalSpace S] [T2Space S] [Fintype ι] [DecidableEq ι] in
lemma compl_pointSet_subset_compl_singleton (i : ι) : (pointSet x)ᶜ ⊆ ({x i}ᶜ : Set S) := compl_subset_compl.2 (by rintro _ rfl; exact ⟨i, rfl⟩)

def restrictionToPoint (i : ι) (n : ℕ) : relativeSingularHomology C R (complPointSetInclusion x) n ⟶ relativeSingularHomology C R (complPointInclusion x i) n :=
  relativeSingularHomologyMap C R (complPointSetInclusion x) (complPointInclusion x i) (subspaceInclusionOfSubset (X := TopCat.of S) (compl_pointSet_subset_compl_singleton x i)) (𝟙 _) (by rfl) n

def localMap (i : ι) (n : ℕ) : relativeSingularHomology C R (subspaceInclusion (TopCat.of S) ({x i}ᶜ : Set S)) n ⟶ relativeSingularHomology C R (subspaceInclusion (TopCat.of Y) B) n :=
  (localHomologyExcisionIso C R (x i) (hV i) (hxV i) n).inv ≫
    relativeSingularHomologyMap C R (interInclusionRight (X := TopCat.of S) ({x i}ᶜ : Set S) (V i)) (subspaceInclusion (TopCat.of Y) B)
      (TopCat.ofHom ⟨fun y => ⟨G y.1, hG (mem_compl_pointSet_of_mem_of_ne x V hxV hdisj i y.2.2 y.2.1)⟩,
        (G.continuous.comp continuous_subtype_val).subtype_mk _⟩)
      (TopCat.ofHom (G.comp ⟨Subtype.val, continuous_subtype_val⟩)) rfl n

omit [Fintype ι] [DecidableEq ι] in
lemma localContribution_eq (i : ι) (n : ℕ) :
    localContribution C R x V hV hxV hdisj B G hG i n = toRelativeSingularHomology C R (subspaceInclusion (TopCat.of S) ({x i}ᶜ : Set S)) n ≫ localMap C R x V hV hxV hdisj B G hG i n :=
  rfl

omit [Fintype ι] [DecidableEq ι] [T2Space S] in
lemma toRelativeSingularHomology_comp_restrictionToPoint (i : ι) (n : ℕ) :
    toRelativeSingularHomology C R (subspaceInclusion (TopCat.of S) (pointSet x)ᶜ) n ≫ restrictionToPoint C R x i n = toRelativeSingularHomology C R (subspaceInclusion (TopCat.of S) ({x i}ᶜ : Set S)) n := by
  rw [restrictionToPoint, toRelativeSingularHomology_naturality]
  change singularHomologyMap C R (𝟙 (TopCat.of S)) n ≫ _ = _
  rw [singularHomologyMap_id, Category.id_comp]

def pieceSummandInclusion (j : ι) (n : ℕ) :
    relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥(pieceInUnion V j)) (traceOnPiece (TopCat.of ↥(neighbourhoodUnion V)) (pieceInUnion V) (Subtype.val ⁻¹' (pointSet x)ᶜ) j)) n ⟶
      relativeSingularHomology C R (subspaceInclusion (TopCat.of S) (pointSet x)ᶜ) n :=
  relativeSingularHomologyMap C R (pieceComplInclusion x V j) (complPointSetInclusion x) (TopCat.ofHom ⟨fun y => ⟨y.1.1.1, y.2⟩, ((continuous_subtype_val.comp continuous_subtype_val).comp
      continuous_subtype_val).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun y => y.1.1, continuous_subtype_val.comp continuous_subtype_val⟩) (by rfl) n

omit [DecidableEq ι] in
lemma biproductInclusion_comp_inv_eq_pieceSummandInclusion (j : ι) (n : ℕ) :
    biproduct.ι _ j ≫ (unionIsoBiproduct C R x V hV hdisj n).inv ≫ (unionPairIso C R x V n).hom ≫ (unionExcisionIso C R x V hV hxV n).hom = pieceSummandInclusion C R x V j n := by
  rw [unionIsoBiproduct, biproductInclusion_comp_relativeHomologyIsoBiproduct_inv_assoc, unionPairIso, relativeSingularHomologyIsoOfIsIsoPair, relativeSingularHomologyIsoOfHomologyIso_hom, unionExcisionIso,
    excisionIso_hom, pieceSummandInclusion, relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp] <;> rfl

omit [T2Space S] [Fintype ι] [DecidableEq ι] in
lemma pieceSummandInclusion_comp_inducedMap (j : ι) (n : ℕ) :
    pieceSummandInclusion C R x V j n ≫ inducedMap C R x B G hG n =
      relativeSingularHomologyMap C R (pieceComplInclusion x V j) (subspaceInclusion (TopCat.of Y) B)
        (TopCat.ofHom ⟨fun y => ⟨G y.1.1.1, hG y.2⟩, (G.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).comp
          continuous_subtype_val)).subtype_mk _⟩)
        (TopCat.ofHom ⟨fun y => G y.1.1, G.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)⟩) (by rfl) n := by
  rw [pieceSummandInclusion, inducedMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp] <;> rfl

omit [Fintype ι] in
lemma pieceSummandInclusion_comp_restrictionToPoint_localMap (i j : ι) (n : ℕ) :
    pieceSummandInclusion C R x V j n ≫ restrictionToPoint C R x i n ≫ localMap C R x V hV hxV hdisj B G hG i n =
      if i = j then pieceSummandInclusion C R x V j n ≫ inducedMap C R x B G hG n else 0 := by
  split_ifs with hij
  · subst hij
    rw [pieceSummandInclusion_comp_inducedMap, localMap]
    have hθ : pieceSummandInclusion C R x V i n ≫ restrictionToPoint C R x i n =
        relativeSingularHomologyMap C R (pieceComplInclusion x V i) (interInclusionRight (X := TopCat.of S) ({x i}ᶜ : Set S) (V i))
          (TopCat.ofHom ⟨fun y => ⟨y.1.1.1, fun h => y.2 (h ▸ ⟨i, rfl⟩), y.1.2⟩,
            (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_subtype_val)).subtype_mk _⟩)
          (TopCat.ofHom ⟨fun y => ⟨y.1.1, y.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩) (by rfl) n ≫
        (localHomologyExcisionIso C R (x i) (hV i) (hxV i) n).hom := by
      rw [pieceSummandInclusion, restrictionToPoint, localHomologyExcisionIso, excisionIso_hom, relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp] <;> rfl
    rw [← Category.assoc (pieceSummandInclusion C R x V i n), hθ, Category.assoc, Iso.hom_inv_id_assoc, relativeSingularHomologyMap_comp] <;> rfl
  · have hsub : ∀ y : ↥(pieceInUnion V j), y.1.1 ∈ ({x i}ᶜ : Set S) := fun y h =>
      Set.disjoint_left.1 (hdisj j i (Ne.symm hij)) y.2 (h ▸ hxV i)
    have hfac : pieceSummandInclusion C R x V j n ≫ restrictionToPoint C R x i n =
        relativeSingularHomologyMap C R (pieceComplInclusion x V j) (𝟙 (TopCat.of ↥(pieceInUnion V j))) (pieceComplInclusion x V j) (𝟙 _) (by rfl) n ≫
        relativeSingularHomologyMap C R (𝟙 (TopCat.of ↥(pieceInUnion V j))) (complPointInclusion x i)
          (TopCat.ofHom ⟨fun y => ⟨y.1.1, hsub y⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩)
          (TopCat.ofHom ⟨fun y => y.1.1, continuous_subtype_val.comp continuous_subtype_val⟩) (by rfl) n := by
      rw [pieceSummandInclusion, restrictionToPoint, relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp] <;> rfl
    rw [← Category.assoc, hfac]
    have h0 : IsZero (relativeSingularHomology C R (𝟙 (TopCat.of ↥(pieceInUnion V j))) n) := ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.isZero_relativeSingularHomology_id C R _ n
    rw [h0.eq_of_src (relativeSingularHomologyMap C R (𝟙 (TopCat.of ↥(pieceInUnion V j))) _ _ _ _ n) 0, comp_zero, zero_comp]

theorem inducedMap_eq_sum (n : ℕ) :
    inducedMap C R x B G hG n = ∑ i, restrictionToPoint C R x i n ≫ localMap C R x V hV hxV hdisj B G hG i n := by
  rw [← cancel_epi ((unionIsoBiproduct C R x V hV hdisj n).inv ≫ (unionPairIso C R x V n).hom ≫ (unionExcisionIso C R x V hV hxV n).hom)]
  apply biproduct.hom_ext'
  intro j
  have hQ : ∀ {Z : C} (X : relativeSingularHomology C R (complPointSetInclusion x) n ⟶ Z),
      biproduct.ι _ j ≫ ((unionIsoBiproduct C R x V hV hdisj n).inv ≫ (unionPairIso C R x V n).hom ≫ (unionExcisionIso C R x V hV hxV n).hom) ≫ X =
        pieceSummandInclusion C R x V j n ≫ X := fun X => by rw [← Category.assoc, biproductInclusion_comp_inv_eq_pieceSummandInclusion]
  rw [hQ, hQ, Preadditive.comp_sum]
  simp_rw [pieceSummandInclusion_comp_restrictionToPoint_localMap]
  rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

theorem toRelativeSingularHomology_comp_inducedMap_eq_sum (n : ℕ) :
    toRelativeSingularHomology C R (subspaceInclusion (TopCat.of S) (pointSet x)ᶜ) n ≫ inducedMap C R x B G hG n = ∑ i, localContribution C R x V hV hxV hdisj B G hG i n := by
  rw [inducedMap_eq_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Category.assoc, toRelativeSingularHomology_comp_restrictionToPoint, localContribution_eq]

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.FinitePointLocalization
