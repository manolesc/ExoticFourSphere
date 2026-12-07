import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToHomologyMap
set_option backward.isDefEq.respectTransparency false

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set
open scoped unitInterval Topology Topology.Homotopy
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y} {x : X}
  (hx : x ∈ A) (n : ℕ)

abbrev relativeSingularHomologySubspace (X : Type) [TopologicalSpace X] (A : Set X) (k : ℕ) : C :=
  relativeSingularHomology C R (subspaceInclusion (TopCat.of X) A) k

omit C R in
include hx in
lemma relativeGenLoop_mapsTo_boundary (f : RelativeGenLoop n X A x) :
    MapsTo (f : C(I^ Fin (n + 1), X)) (Cube.boundary (Fin (n + 1))) A :=
  fun _ hy => RelativeGenLoop.apply_mem_of_mem_boundary hx f hy

abbrev relativeGenLoopRelativeHomologyMap (f : RelativeGenLoop n X A x) (k : ℕ) : relativeSingularHomologyCube C R (n + 1) k ⟶ relativeSingularHomologySubspace C R X A k :=
  relativeSingularHomologyMapOfMapsTo C R (f : C(I^ Fin (n + 1), X)) (relativeGenLoop_mapsTo_boundary hx n f) k

theorem relativeGenLoopRelativeHomologyMap_eq_of_homotopic {f g : RelativeGenLoop n X A x} (h : RelativeGenLoop.Homotopic f g) (k : ℕ) :
    relativeGenLoopRelativeHomologyMap C R hx n f k = relativeGenLoopRelativeHomologyMap C R hx n g k := by
  obtain ⟨F⟩ := h
  exact relativeSingularHomologyMapOfMapsTo_eq_of_homotopy C R _ _ (relativeGenLoop_mapsTo_boundary hx n f) (relativeGenLoop_mapsTo_boundary hx n g)
    F.toHomotopy (fun t a ha => RelativeGenLoop.apply_mem_of_mem_boundary hx ⟨_, F.prop t⟩ ha) k

def relativeLoopHomologyClass (f : RelativeGenLoop n X A x) : R ⟶ relativeSingularHomologySubspace C R X A (n + 1) :=
  cubeFundamentalClass C R (n + 1) ≫ relativeGenLoopRelativeHomologyMap C R hx n f (n + 1)

lemma relativeLoopHomologyClass_eq_comp (f : RelativeGenLoop n X A x) :
    relativeLoopHomologyClass C R hx n f = cubeFundamentalClass C R (n + 1) ≫ relativeGenLoopRelativeHomologyMap C R hx n f (n + 1) := rfl

lemma relativeLoopHomologyClass_eq_of_homotopic {f g : RelativeGenLoop n X A x} (h : RelativeGenLoop.Homotopic f g) :
    relativeLoopHomologyClass C R hx n f = relativeLoopHomologyClass C R hx n g := by
  rw [relativeLoopHomologyClass_eq_comp, relativeLoopHomologyClass_eq_comp, relativeGenLoopRelativeHomologyMap_eq_of_homotopic C R hx n h]

def relativeHomotopyToHomology : RelativeHomotopyGroup n X A x hx → (R ⟶ relativeSingularHomologySubspace C R X A (n + 1)) :=
  Quotient.lift (fun g => relativeLoopHomologyClass C R hx n (RelativeGenLoop.uncurry g)) fun g g' h =>
    relativeLoopHomologyClass_eq_of_homotopic C R hx n
      ((RelativeGenLoop.homotopic_iff_curry hx).mpr (by rwa [RelativeGenLoop.curry_uncurry, RelativeGenLoop.curry_uncurry]))

@[simp] lemma relativeHomotopyToHomology_mk (f : RelativeGenLoop n X A x) :
    relativeHomotopyToHomology C R hx n (RelativeHomotopyGroup.mk f) = relativeLoopHomologyClass C R hx n f := by
  change relativeLoopHomologyClass C R hx n (RelativeGenLoop.uncurry (RelativeGenLoop.curry hx f)) = _
  rw [RelativeGenLoop.uncurry_curry]

lemma relativeLoopHomologyClass_map (φ : C(X, Y)) (hφ : MapsTo φ A B) (f : RelativeGenLoop n X A x) :
    relativeLoopHomologyClass C R (hφ hx) n (RelativeGenLoop.map f φ hφ) =
      relativeLoopHomologyClass C R hx n f ≫ relativeSingularHomologyMapOfMapsTo C R φ hφ (n + 1) := by
  rw [relativeLoopHomologyClass_eq_comp, relativeLoopHomologyClass_eq_comp, Category.assoc]
  congr 1
  rw [relativeGenLoopRelativeHomologyMap, relativeGenLoopRelativeHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo,
    relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ _
  · rfl

theorem relativeHomotopyToHomology_map (φ : C(X, Y)) (hφ : MapsTo φ A B) (a : RelativeHomotopyGroup n X A x hx) :
    relativeHomotopyToHomology C R (hφ hx) n (RelativeHomotopyGroup.map φ hφ a) =
      relativeHomotopyToHomology C R hx n a ≫ relativeSingularHomologyMapOfMapsTo C R φ hφ (n + 1) := by
  obtain ⟨f, rfl⟩ := RelativeHomotopyGroup.mk_surjective a
  rw [RelativeHomotopyGroup.map_mk, relativeHomotopyToHomology_mk, relativeHomotopyToHomology_mk, relativeLoopHomologyClass_map]

theorem relativeLoopHomologyClass_eq_zero_of_forall_mem (f : RelativeGenLoop n X A x) (hf : ∀ y, f y ∈ A) :
    relativeLoopHomologyClass C R hx n f = 0 := by
  let g : C(I^ Fin (n + 1), ↥A) :=
    ⟨fun y => ⟨(f : C(I^ Fin (n + 1), X)) y, hf y⟩, (f : C(I^ Fin (n + 1), X)).continuous.subtype_mk _⟩
  have h : relativeGenLoopRelativeHomologyMap C R hx n f (n + 1) =
      relativeSingularHomologyMap C R (cubeBoundaryInclusion (n + 1)) (𝟙 (TopCat.of ↥A))
          (cubeBoundaryInclusion (n + 1) ≫ TopCat.ofHom g) (TopCat.ofHom g) rfl (n + 1) ≫
        relativeSingularHomologyMap C R (𝟙 (TopCat.of ↥A)) (subspaceInclusion (TopCat.of X) A) (𝟙 _)
          (subspaceInclusion (TopCat.of X) A) rfl (n + 1) := by
    rw [relativeGenLoopRelativeHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp]
    · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ _
    · rfl
  rw [relativeLoopHomologyClass_eq_comp, h, (isZero_relativeSingularHomology_id C R (TopCat.of ↥A) (n + 1)).eq_of_tgt
    (relativeSingularHomologyMap C R (cubeBoundaryInclusion (n + 1)) (𝟙 (TopCat.of ↥A)) (cubeBoundaryInclusion (n + 1) ≫ TopCat.ofHom g)
      (TopCat.ofHom g) rfl (n + 1)) 0, zero_comp, comp_zero]

theorem relativeHomotopyToHomology_const : relativeHomotopyToHomology C R hx n (RelativeHomotopyGroup.mk (RelativeGenLoop.const hx)) = 0 := by
  rw [relativeHomotopyToHomology_mk]
  exact relativeLoopHomologyClass_eq_zero_of_forall_mem C R hx n _ fun _ => hx

omit hx n in
lemma pairSingularHomologyMap_id (Y : TopCat.{0}) (k : ℕ) : inclusionHomologyMap C R (𝟙 Y) k = 𝟙 _ := by
  change HomologicalComplex.homologyMap (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map (𝟙 Y)) k = _
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
  rfl

lemma relativeLoopHomologyClass_ofGenLoop (p : Ω^ (Fin (n + 1)) X x) :
    relativeLoopHomologyClass C R hx n (RelativeGenLoop.ofGenLoop hx p) =
      loopRelativeHomologyClass C R (n + 1) p ≫ relativeSingularHomologyMapOfSubset C R (TopCat.of X) (singleton_subset_iff.mpr hx) (n + 1) := by
  rw [relativeLoopHomologyClass_eq_comp, loopRelativeHomologyClass_def, Category.assoc]
  congr 1
  rw [relativeGenLoopRelativeHomologyMap, loopRelativeHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfSubset,
    relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr C R _ _ rfl (Category.comp_id _).symm _ _ _
  · rfl

theorem relativeHomotopyToHomology_absoluteToRelative (a : HomotopyGroup (Fin (n + 1)) X x) :
    relativeHomotopyToHomology C R hx n (RelativeHomotopyGroup.absoluteToRelative hx a) =
      homotopyGroupToHomology C R (n + 1) (Nat.succ_pos n) a ≫ toRelativeSingularHomology C R (subspaceInclusion (TopCat.of X) A) (n + 1) := by
  induction a using Quotient.inductionOn with
  | h p =>
    rw [RelativeHomotopyGroup.absoluteToRelative_mk, relativeHomotopyToHomology_mk, relativeLoopHomologyClass_ofGenLoop, homotopyGroupToHomology_mk,
      loopHomologyClass_def, Category.assoc]
    congr 1
    rw [Iso.eq_inv_comp, singularHomologyIsoRelativePoint_hom, relativeSingularHomologyMapOfSubset, toRelativeSingularHomology_naturality, pairSingularHomologyMap_id, Category.id_comp]

def relativeGenLoopRestrictBoundary (f : RelativeGenLoop n X A x) : C(UnitCubeFrontier n, ↥A) :=
  ⟨fun y => ⟨(f : C(I^ Fin (n + 1), X)) y.1, relativeGenLoop_mapsTo_boundary hx n f y.2⟩,
    ((f : C(I^ Fin (n + 1), X)).continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma relativeGenLoopRestrictBoundary_mapsTo (f : RelativeGenLoop n X A x) :
    MapsTo (relativeGenLoopRestrictBoundary hx n f) (topAndSideFaces n) {(⟨x, hx⟩ : ↥A)} := by
  intro y hy
  rw [mem_singleton_iff]
  apply Subtype.ext
  change f y.1 = x
  rcases hy with h | h
  · exact RelativeGenLoop.apply_eq_of_eq_one f h
  · exact RelativeGenLoop.apply_eq_of_init_mem f h

lemma restrictMapsToHom_eq_relativeGenLoopRestrictBoundary (f : RelativeGenLoop n X A x) :
    restrictMapsToHom (f : C(I^ Fin (n + 1), X)) (relativeGenLoop_mapsTo_boundary hx n f) = TopCat.ofHom (relativeGenLoopRestrictBoundary hx n f) := rfl

theorem relativeLoopHomologyClass_comp_pairConnectingHom (m : ℕ) (f : RelativeGenLoop (m + 1) X A x) :
    relativeLoopHomologyClass C R hx (m + 1) f ≫
        pairConnectingHom C R (subspaceInclusion (TopCat.of X) A) (subspaceInclusion_injective _ _) (m + 2) (m + 1) rfl =
      iteratedLoopHomologyClass C R (m + 1) (Nat.succ_pos m) (RelativeGenLoop.restrictBottom hx f) := by
  rw [← cancel_mono (singularHomologyIsoRelativePoint C R ↥A (⟨x, hx⟩ : ↥A) (m + 1) (Nat.succ_pos m)).hom, loopHomologyClass_def,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, loopRelativeHomologyClass_def, singularHomologyIsoRelativePoint_hom,
    relativeLoopHomologyClass_eq_comp, Category.assoc]
  rw [relativeGenLoopRelativeHomologyMap, relativeSingularHomologyMapOfMapsTo,
    ← pairConnectingHom_naturality_assoc C R (cubeBoundaryInclusion (m + 2)) (subspaceInclusion (TopCat.of X) A) _ _ _
      (subspaceInclusion_injective _ _) (subspaceInclusion_injective _ _) (m + 2) (m + 1) rfl]
  rw [restrictMapsToHom_eq_relativeGenLoopRestrictBoundary,
    show inclusionHomologyMap C R (TopCat.ofHom (relativeGenLoopRestrictBoundary hx (m + 1) f)) (m + 1) ≫
        toRelativeSingularHomology C R (pointInclusion (↥A) ⟨x, hx⟩) (m + 1) =
      toRelativeSingularHomology C R (subspaceInclusion (cubeBoundaryTopCat (m + 1)) (topAndSideFaces (m + 1))) (m + 1) ≫
        relativeSingularHomologyMapOfMapsTo C R (relativeGenLoopRestrictBoundary hx (m + 1) f) (relativeGenLoopRestrictBoundary_mapsTo hx (m + 1) f) (m + 1) from
      (toRelativeSingularHomology_naturality C R _ _ _ _ _ (m + 1)).symm]
  rw [cubeFundamentalClass_pairConnectingHom_toRelative_assoc]
  congr 1
  rw [bottomFaceRelativeHomologyMap, loopRelativeHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo,
    relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ _
  all_goals first | rfl | exact hx

theorem relativeHomotopyToHomology_mk_comp_pairConnectingHom (m : ℕ) (f : RelativeGenLoop (m + 1) X A x) :
    relativeHomotopyToHomology C R hx (m + 1) (RelativeHomotopyGroup.mk f) ≫
        pairConnectingHom C R (subspaceInclusion (TopCat.of X) A) (subspaceInclusion_injective _ _) (m + 2) (m + 1) rfl =
      homotopyGroupToHomology C R (m + 1) (Nat.succ_pos m) (RelativeHomotopyGroup.boundaryMap (RelativeHomotopyGroup.mk f : RelativeHomotopyGroup (m + 1) X A x hx)) := by
  rw [relativeHomotopyToHomology_mk, RelativeHomotopyGroup.boundaryMap_mk, homotopyGroupToHomology_mk]
  exact relativeLoopHomologyClass_comp_pairConnectingHom C R hx m f

theorem relativeHomotopyToHomology_comp_pairConnectingHom (m : ℕ) (b : RelativeHomotopyGroup (m + 1) X A x hx) :
    relativeHomotopyToHomology C R hx (m + 1) b ≫
        pairConnectingHom C R (subspaceInclusion (TopCat.of X) A) (subspaceInclusion_injective _ _) (m + 2) (m + 1) rfl =
      homotopyGroupToHomology C R (m + 1) (Nat.succ_pos m) (RelativeHomotopyGroup.boundaryMap b) := by
  obtain ⟨f, rfl⟩ := RelativeHomotopyGroup.mk_surjective b
  exact relativeHomotopyToHomology_mk_comp_pairConnectingHom C R hx m f

end

section

variable {X : Type} [TopologicalSpace X] {A : Set X} {x : X} (hx : x ∈ A) (n : ℕ)

def relativeHomotopyToIntegralHomology : RelativeHomotopyGroup n X A x hx →
    relativeSingularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (subspaceInclusion (TopCat.of X) A) (n + 1) :=
  fun b => (relativeHomotopyToHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) hx n b).hom (1 : ℤ)

theorem pairConnectingHom_relativeHomotopyToIntegralHomology (m : ℕ) (b : RelativeHomotopyGroup (m + 1) X A x hx) :
    (pairConnectingHom (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (subspaceInclusion (TopCat.of X) A) (subspaceInclusion_injective _ _)
        (m + 2) (m + 1) rfl).hom (relativeHomotopyToIntegralHomology hx (m + 1) b) =
      homotopyGroupToIntegralHomology (m + 1) (Nat.succ_pos m) (RelativeHomotopyGroup.boundaryMap b) := by
  rw [relativeHomotopyToIntegralHomology, homotopyGroupToIntegralHomology, ← relativeHomotopyToHomology_comp_pairConnectingHom (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) hx m b,
    ModuleCat.hom_comp, LinearMap.comp_apply]

theorem relativeHomotopyToIntegralHomology_absoluteToRelative (a : HomotopyGroup (Fin (n + 1)) X x) :
    relativeHomotopyToIntegralHomology hx n (RelativeHomotopyGroup.absoluteToRelative hx a) =
      (toRelativeSingularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (subspaceInclusion (TopCat.of X) A) (n + 1)).hom
        (homotopyGroupToIntegralHomology (n + 1) (Nat.succ_pos n) a) := by
  rw [relativeHomotopyToIntegralHomology, homotopyGroupToIntegralHomology, relativeHomotopyToHomology_absoluteToRelative, ModuleCat.hom_comp, LinearMap.comp_apply]

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
