import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeHomologyFunctoriality
import Mathlib.Topology.Homotopy.Equiv

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology
open scoped unitInterval

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

section

def unitIntervalProdSndHomotopyEquiv (Y : Type w) [TopologicalSpace Y] :
    ContinuousMap.HomotopyEquiv (I × Y) Y where
  toFun := ⟨Prod.snd, continuous_snd⟩
  invFun := ⟨fun y => (0, y), continuous_const.prodMk continuous_id⟩
  left_inv := ⟨{
    toFun := fun p => (⟨(p.1 : ℝ) * (p.2.1 : ℝ), unitInterval.mul_mem p.1.2 p.2.1.2⟩, p.2.2)
    continuous_toFun := by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.comp continuous_snd)
      exact (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    map_zero_left := fun p => by
      ext
      · simp
      · rfl
    map_one_left := fun p => by
      ext
      · simp
      · rfl }⟩
  right_inv := ContinuousMap.Homotopic.refl _

@[simp] lemma unitIntervalProdSndHomotopyEquiv_toFun (Y : Type w) [TopologicalSpace Y] :
    (unitIntervalProdSndHomotopyEquiv Y).toFun = ⟨Prod.snd, continuous_snd⟩ := rfl

variable (Y : TopCat.{w})

abbrev cylinder : TopCat.{w} := TopCat.of (I × Y)

abbrev cylinderProjection : cylinder Y ⟶ Y := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

abbrev cylinderInclusionAt (t : I) : Y ⟶ cylinder Y := TopCat.ofHom ⟨fun y => (t, y), continuous_const.prodMk continuous_id⟩

@[reassoc (attr := simp)] lemma cylinderInclusionAt_cylinderProjection (t : I) : cylinderInclusionAt Y t ≫ cylinderProjection Y = 𝟙 Y := rfl

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C] (R : C)

instance instIsIsoSingularHomologyMapCylinderProjection (k : ℕ) : IsIso (singularHomologyMap C R (cylinderProjection Y) k) := by
  change IsIso (singularHomologyMap C R (TopCat.ofHom (unitIntervalProdSndHomotopyEquiv Y).toFun) k)
  rw [← singularHomologyIsoOfHomotopyEquiv_hom]
  infer_instance

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {A X A' X' : TopCat.{w}} (i : A ⟶ X) (i' : A' ⟶ X')

lemma relativeSingularHomologyMap_congr {fA fA' : A ⟶ A'} {fX fX' : X ⟶ X'} (hA : fA = fA') (hX : fX = fX')
    (w : i ≫ fX = fA ≫ i') (w' : i ≫ fX' = fA' ≫ i') (k : ℕ) :
    relativeSingularHomologyMap C R i i' fA fX w k = relativeSingularHomologyMap C R i i' fA' fX' w' k := by
  subst hA hX
  rfl

abbrev cylinderMap : cylinder A ⟶ cylinder X := TopCat.ofHom ⟨Prod.map id i, continuous_id.prodMap i.hom.continuous⟩

omit C R i' in
lemma cylinderMap_injective (hi : Function.Injective i) : Function.Injective (cylinderMap i) := by
  intro p q h
  have h₁ : p.1 = q.1 := by simpa using congrArg Prod.fst h
  have h₂ : i p.2 = i q.2 := by simpa using congrArg Prod.snd h
  exact Prod.ext h₁ (hi h₂)

omit C R i' in
lemma cylinderMap_cylinderProjection : cylinderMap i ≫ cylinderProjection X = cylinderProjection A ≫ i := rfl

omit C R i' in
lemma comp_cylinderInclusionAt_eq (t : I) : i ≫ cylinderInclusionAt X t = cylinderInclusionAt A t ≫ cylinderMap i := rfl

lemma isIso_relativeSingularHomologyMap_cylinderProjection (hi : Function.Injective i) (k : ℕ) :
    IsIso (relativeSingularHomologyMap C R (cylinderMap i) i (cylinderProjection A) (cylinderProjection X) (cylinderMap_cylinderProjection i) k) :=
  isIso_relativeSingularHomologyMap C R (cylinderMap i) i (cylinderProjection A) (cylinderProjection X) (cylinderMap_cylinderProjection i) (cylinderMap_injective i hi) hi
    (fun k => instIsIsoSingularHomologyMapCylinderProjection A C R k) (fun k => instIsIsoSingularHomologyMapCylinderProjection X C R k) k

lemma relativeSingularHomologyMap_inclusionAt_comp_projection (t : I) (k : ℕ) :
    relativeSingularHomologyMap C R i (cylinderMap i) (cylinderInclusionAt A t) (cylinderInclusionAt X t) (comp_cylinderInclusionAt_eq i t) k ≫
      relativeSingularHomologyMap C R (cylinderMap i) i (cylinderProjection A) (cylinderProjection X) (cylinderMap_cylinderProjection i) k = 𝟙 _ := by
  rw [relativeSingularHomologyMap_comp C R i (cylinderMap i) i (cylinderInclusionAt A t) (cylinderInclusionAt X t) (comp_cylinderInclusionAt_eq i t) (cylinderProjection A) (cylinderProjection X)
    (cylinderMap_cylinderProjection i) rfl k]
  exact relativeSingularHomologyMap_id C R i rfl k

theorem relativeSingularHomologyMap_cylinderInclusionAt_eq (hi : Function.Injective i) (s t : I) (k : ℕ) :
    relativeSingularHomologyMap C R i (cylinderMap i) (cylinderInclusionAt A s) (cylinderInclusionAt X s) (comp_cylinderInclusionAt_eq i s) k =
      relativeSingularHomologyMap C R i (cylinderMap i) (cylinderInclusionAt A t) (cylinderInclusionAt X t) (comp_cylinderInclusionAt_eq i t) k := by
  haveI := isIso_relativeSingularHomologyMap_cylinderProjection C R i hi k
  rw [← cancel_mono (relativeSingularHomologyMap C R (cylinderMap i) i (cylinderProjection A) (cylinderProjection X) (cylinderMap_cylinderProjection i) k),
    relativeSingularHomologyMap_inclusionAt_comp_projection, relativeSingularHomologyMap_inclusionAt_comp_projection]

theorem relativeSingularHomologyMap_eq_of_homotopy (hi : Function.Injective i) (F : cylinder X ⟶ X') (FA : cylinder A ⟶ A')
    (hF : cylinderMap i ≫ F = FA ≫ i') (s t : I) (k : ℕ)
    {fA gA : A ⟶ A'} {fX gX : X ⟶ X'} (hfA : cylinderInclusionAt A s ≫ FA = fA) (hfX : cylinderInclusionAt X s ≫ F = fX)
    (hgA : cylinderInclusionAt A t ≫ FA = gA) (hgX : cylinderInclusionAt X t ≫ F = gX)
    (w : i ≫ fX = fA ≫ i') (w' : i ≫ gX = gA ≫ i') :
    relativeSingularHomologyMap C R i i' fA fX w k = relativeSingularHomologyMap C R i i' gA gX w' k := by
  have hs : i ≫ (cylinderInclusionAt X s ≫ F) = (cylinderInclusionAt A s ≫ FA) ≫ i' := by rw [hfX, hfA, w]
  have ht : i ≫ (cylinderInclusionAt X t ≫ F) = (cylinderInclusionAt A t ≫ FA) ≫ i' := by rw [hgX, hgA, w']
  rw [relativeSingularHomologyMap_congr C R i i' hfA.symm hfX.symm w hs,
    relativeSingularHomologyMap_congr C R i i' hgA.symm hgX.symm w' ht,
    ← relativeSingularHomologyMap_comp C R i (cylinderMap i) i' (cylinderInclusionAt A s) (cylinderInclusionAt X s) (comp_cylinderInclusionAt_eq i s) FA F hF hs,
    ← relativeSingularHomologyMap_comp C R i (cylinderMap i) i' (cylinderInclusionAt A t) (cylinderInclusionAt X t) (comp_cylinderInclusionAt_eq i t) FA F hF ht,
    relativeSingularHomologyMap_cylinderInclusionAt_eq C R i hi s t]

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {X X' : Type w} [TopologicalSpace X] [TopologicalSpace X'] {A : Set X} {A' : Set X'}

def restrictMapsToHom (f : C(X, X')) (hf : Set.MapsTo f A A') : TopCat.of A ⟶ TopCat.of A' :=
  TopCat.ofHom ⟨Subtype.map f hf, f.continuous.subtype_map hf⟩

@[simp] lemma restrictMapsToHom_apply_coe (f : C(X, X')) (hf : Set.MapsTo f A A') (a : A) :
    ((restrictMapsToHom f hf) a : X') = f a := rfl

lemma subspaceInclusion_comp_ofHom (f : C(X, X')) (hf : Set.MapsTo f A A') :
    subspaceInclusion (TopCat.of X) A ≫ TopCat.ofHom f = restrictMapsToHom f hf ≫ subspaceInclusion (TopCat.of X') A' := rfl

abbrev relativeSingularHomologyMapOfMapsTo (f : C(X, X')) (hf : Set.MapsTo f A A') (k : ℕ) :
    relativeSingularHomology C R (subspaceInclusion (TopCat.of X) A) k ⟶ relativeSingularHomology C R (subspaceInclusion (TopCat.of X') A') k :=
  relativeSingularHomologyMap C R (subspaceInclusion (TopCat.of X) A) (subspaceInclusion (TopCat.of X') A') (restrictMapsToHom f hf)
    (TopCat.ofHom f) (subspaceInclusion_comp_ofHom f hf) k

theorem relativeSingularHomologyMapOfMapsTo_eq_of_homotopy (f g : C(X, X')) (hf : Set.MapsTo f A A')
    (hg : Set.MapsTo g A A') (F : f.Homotopy g) (hF : ∀ (t : I), ∀ a ∈ A, F (t, a) ∈ A') (k : ℕ) :
    relativeSingularHomologyMapOfMapsTo C R f hf k = relativeSingularHomologyMapOfMapsTo C R g hg k := by
  let FX : cylinder (TopCat.of X) ⟶ TopCat.of X' := TopCat.ofHom F.toContinuousMap
  let FA : cylinder (TopCat.of A) ⟶ TopCat.of A' :=
    TopCat.ofHom ⟨fun p => ⟨F (p.1, (p.2 : X)), hF p.1 p.2 p.2.2⟩,
      (F.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  refine relativeSingularHomologyMap_eq_of_homotopy C R (subspaceInclusion (TopCat.of X) A) (subspaceInclusion (TopCat.of X') A')
    (subspaceInclusion_injective (TopCat.of X) A) FX FA rfl 0 1 k ?_ ?_ ?_ ?_ _ _
  · apply TopCat.ext; intro a; exact Subtype.ext (F.apply_zero (a : X))
  · apply TopCat.ext; intro x; exact F.apply_zero x
  · apply TopCat.ext; intro a; exact Subtype.ext (F.apply_one (a : X))
  · apply TopCat.ext; intro x; exact F.apply_one x

theorem relativeSingularHomologyMapOfMapsTo_eq_of_homotopyRel (f g : C(X, X')) (hf : Set.MapsTo f A A')
    (hg : Set.MapsTo g A A') (F : f.HomotopyRel g A) (k : ℕ) :
    relativeSingularHomologyMapOfMapsTo C R f hf k = relativeSingularHomologyMapOfMapsTo C R g hg k :=
  relativeSingularHomologyMapOfMapsTo_eq_of_homotopy C R f g hf hg F.toHomotopy
    (fun t a ha => by rw [ContinuousMap.HomotopyWith.coe_toHomotopy, F.eq_fst t ha]; exact hf ha) k

theorem relativeSingularHomologyMapOfMapsTo_eq_of_homotopicWith (f g : C(X, X')) (hf : Set.MapsTo f A A')
    (hg : Set.MapsTo g A A')
    (h : f.HomotopicWith g (fun h : C(X, X') => Set.MapsTo h A A')) (k : ℕ) :
    relativeSingularHomologyMapOfMapsTo C R f hf k = relativeSingularHomologyMapOfMapsTo C R g hg k := by
  obtain ⟨F⟩ := h
  exact relativeSingularHomologyMapOfMapsTo_eq_of_homotopy C R f g hf hg F.toHomotopy
    (fun t a ha => by rw [ContinuousMap.HomotopyWith.coe_toHomotopy]; exact F.prop t ha) k

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
