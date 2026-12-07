import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CubeFundamentalClass
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyGroupMap
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeHomologyFunctoriality
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CylinderProjectionHomology
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SphereHomologyIsos

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set AlgebraicTopology
open scoped unitInterval Topology Topology.Homotopy
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)
  (Y : Type) [TopologicalSpace Y] (y : Y)

abbrev pointInclusion : TopCat.of ↥({y} : Set Y) ⟶ TopCat.of Y := subspaceInclusion (TopCat.of Y) ({y} : Set Y)

abbrev relativeSingularHomologyPoint (n : ℕ) : C := relativeSingularHomology C R (pointInclusion Y y) n

lemma isZero_singularHomology_singleton {k : ℕ} (hk : k ≠ 0) : IsZero (singularHomology C R (TopCat.of ↥({y} : Set Y)) k) :=
  isZero_singularHomology_of_contractibleSpace C R _ hk

lemma mono_singularHomologyMap_pointInclusion_zero : Mono (singularHomologyMap C R (pointInclusion Y y) 0) := by
  haveI : Mono (homologyZeroAugmentation C R (TopCat.of ↥({y} : Set Y))) := by
    rw [← homologyZeroIsoOfPathConnected_hom]; infer_instance
  exact mono_of_mono_fac (singularHomologyMap_homologyZeroAugmentation C R (pointInclusion Y y))

lemma mono_toRelativeSingularHomology_pointInclusion {n : ℕ} (hn : n ≠ 0) : Mono (toRelativeSingularHomology C R (pointInclusion Y y) n) :=
  (exact_singularHomologyMap_toRelativeSingularHomology C R (pointInclusion Y y) (subspaceInclusion_injective _ _) n).mono_g
    ((isZero_singularHomology_singleton C R Y y hn).eq_of_src _ _)

lemma epi_toRelativeSingularHomology_pointInclusion_succ (n : ℕ) : Epi (toRelativeSingularHomology C R (pointInclusion Y y) (n + 1)) := by
  refine (exact_toRelativeSingularHomology_pairConnectingHom C R (pointInclusion Y y) (subspaceInclusion_injective _ _) (n + 1) n rfl).epi_f ?_
  change pairConnectingHom C R (pointInclusion Y y) (subspaceInclusion_injective _ _) (n + 1) n rfl = 0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI := mono_singularHomologyMap_pointInclusion_zero C R Y y
    exact zero_of_comp_mono (singularHomologyMap C R (pointInclusion Y y) 0)
      ((pairShortComplex_shortExact C R _ (subspaceInclusion_injective _ _)).δ_comp 1 0 _)
  · exact (isZero_singularHomology_singleton C R Y y (Nat.pos_iff_ne_zero.mp hn)).eq_of_tgt _ _

lemma isIso_toRelativeSingularHomology_pointInclusion (n : ℕ) (hn : 1 ≤ n) : IsIso (toRelativeSingularHomology C R (pointInclusion Y y) n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  haveI := mono_toRelativeSingularHomology_pointInclusion C R Y y (Nat.succ_ne_zero m)
  haveI := epi_toRelativeSingularHomology_pointInclusion_succ C R Y y m
  exact isIso_of_mono_of_epi _

def singularHomologyIsoRelativePoint (n : ℕ) (hn : 1 ≤ n) : singularHomology C R (TopCat.of Y) n ≅ relativeSingularHomologyPoint C R Y y n :=
  haveI := isIso_toRelativeSingularHomology_pointInclusion C R Y y n hn
  asIso (toRelativeSingularHomology C R (pointInclusion Y y) n)

@[simp] lemma singularHomologyIsoRelativePoint_hom (n : ℕ) (hn : 1 ≤ n) :
    (singularHomologyIsoRelativePoint C R Y y n hn).hom = toRelativeSingularHomology C R (pointInclusion Y y) n := rfl

lemma isZero_relativeSingularHomology_id (A : TopCat.{0}) (n : ℕ) : IsZero (relativeSingularHomology C R (𝟙 A) n) := by
  have h : IsZero (relativeSingularChains C R (𝟙 A)) := by
    change IsZero (cokernel (((singularChainComplexFunctor C).obj R).map (𝟙 A)))
    rw [CategoryTheory.Functor.map_id]
    exact isZero_cokernel_of_epi _
  exact (HomologicalComplex.homologyFunctor C _ n).map_isZero h

end

section

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {y : Y} {n : ℕ}

lemma genLoop_mapsTo_boundary_singleton (p : Ω^ (Fin n) Y y) : MapsTo (p : C(I^ Fin n, Y)) (Cube.boundary (Fin n)) {y} :=
  fun b hb => mem_singleton_iff.mpr (p.2 b hb)

lemma mapsTo_singleton (f : C(Y, Y')) (y : Y) : MapsTo f ({y} : Set Y) {f y} :=
  fun _ ha => mem_singleton_iff.mpr (congrArg f (mem_singleton_iff.mp ha))

lemma coe_genLoop_map (f : C(Y, Y')) (p : Ω^ (Fin n) Y y) :
    ((GenLoop.map f p : Ω^ (Fin n) Y' (f y)) : C(I^ Fin n, Y')) = f.comp (p : C(I^ Fin n, Y)) := rfl

def constCubeToPoint (y : Y) (n : ℕ) : cubeTopCat n ⟶ TopCat.of ↥({y} : Set Y) :=
  TopCat.ofHom (ContinuousMap.const _ ⟨y, rfl⟩)

def constBoundaryToPoint (y : Y) (n : ℕ) : TopCat.of ↥(Cube.boundary (Fin n)) ⟶ TopCat.of ↥({y} : Set Y) :=
  TopCat.ofHom (ContinuousMap.const _ ⟨y, rfl⟩)

lemma cubeBoundaryInclusion_comp_constCubeToPoint (y : Y) (n : ℕ) :
    cubeBoundaryInclusion n ≫ constCubeToPoint y n = constBoundaryToPoint y n ≫ 𝟙 _ := rfl

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)
  {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {y : Y} (n : ℕ)

abbrev loopRelativeHomologyMap (p : Ω^ (Fin n) Y y) (k : ℕ) : relativeSingularHomologyCube C R n k ⟶ relativeSingularHomologyPoint C R Y y k :=
  relativeSingularHomologyMapOfMapsTo C R (p : C(I^ Fin n, Y)) (genLoop_mapsTo_boundary_singleton p) k

theorem loopRelativeHomologyMap_eq_of_homotopic {p q : Ω^ (Fin n) Y y} (h : GenLoop.Homotopic p q) (k : ℕ) :
    loopRelativeHomologyMap C R n p k = loopRelativeHomologyMap C R n q k :=
  relativeSingularHomologyMapOfMapsTo_eq_of_homotopyRel C R _ _ (genLoop_mapsTo_boundary_singleton p) (genLoop_mapsTo_boundary_singleton q) h.some k

def loopRelativeHomologyClass (p : Ω^ (Fin n) Y y) : R ⟶ relativeSingularHomologyPoint C R Y y n :=
  cubeFundamentalClass C R n ≫ loopRelativeHomologyMap C R n p n

lemma loopRelativeHomologyClass_def (p : Ω^ (Fin n) Y y) :
    loopRelativeHomologyClass C R n p = cubeFundamentalClass C R n ≫ loopRelativeHomologyMap C R n p n := rfl

def iteratedLoopHomologyClass (hn : 1 ≤ n) (p : Ω^ (Fin n) Y y) : R ⟶ singularHomology C R (TopCat.of Y) n :=
  loopRelativeHomologyClass C R n p ≫ (singularHomologyIsoRelativePoint C R Y y n hn).inv

lemma loopHomologyClass_def (hn : 1 ≤ n) (p : Ω^ (Fin n) Y y) :
    iteratedLoopHomologyClass C R n hn p = loopRelativeHomologyClass C R n p ≫ (singularHomologyIsoRelativePoint C R Y y n hn).inv := rfl

lemma loopRelativeHomologyClass_eq_of_homotopic {p q : Ω^ (Fin n) Y y} (h : GenLoop.Homotopic p q) :
    loopRelativeHomologyClass C R n p = loopRelativeHomologyClass C R n q := by
  rw [loopRelativeHomologyClass_def, loopRelativeHomologyClass_def, loopRelativeHomologyMap_eq_of_homotopic C R n h]

abbrev pointRelativeHomologyMap (f : C(Y, Y')) (y : Y) (k : ℕ) : relativeSingularHomologyPoint C R Y y k ⟶ relativeSingularHomologyPoint C R Y' (f y) k :=
  relativeSingularHomologyMapOfMapsTo C R f (mapsTo_singleton f y) k

lemma loopRelativeHomologyClass_map (f : C(Y, Y')) (p : Ω^ (Fin n) Y y) :
    loopRelativeHomologyClass C R n (GenLoop.map f p) = loopRelativeHomologyClass C R n p ≫ pointRelativeHomologyMap C R f y n := by
  rw [loopRelativeHomologyClass_def, loopRelativeHomologyClass_def, Category.assoc]
  congr 1
  exact (relativeSingularHomologyMap_comp C R (cubeBoundaryInclusion n) (pointInclusion Y y) (pointInclusion Y' (f y))
    (restrictMapsToHom (p : C(I^ Fin n, Y)) (genLoop_mapsTo_boundary_singleton p)) (TopCat.ofHom (p : C(I^ Fin n, Y)))
    (subspaceInclusion_comp_ofHom _ (genLoop_mapsTo_boundary_singleton p)) (restrictMapsToHom f (mapsTo_singleton f y)) (TopCat.ofHom f)
    (subspaceInclusion_comp_ofHom f (mapsTo_singleton f y))
    (subspaceInclusion_comp_ofHom ((GenLoop.map f p : Ω^ (Fin n) Y' (f y)) : C(I^ Fin n, Y'))
      (genLoop_mapsTo_boundary_singleton (GenLoop.map f p))) n).symm

theorem loopHomologyClass_map (hn : 1 ≤ n) (f : C(Y, Y')) (p : Ω^ (Fin n) Y y) :
    iteratedLoopHomologyClass C R n hn (GenLoop.map f p) = iteratedLoopHomologyClass C R n hn p ≫ singularHomologyMap C R (TopCat.ofHom f) n := by
  rw [loopHomologyClass_def, loopHomologyClass_def, loopRelativeHomologyClass_map, Category.assoc, Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, singularHomologyIsoRelativePoint_hom, singularHomologyIsoRelativePoint_hom]
  exact toRelativeSingularHomology_naturality C R (pointInclusion Y y) (pointInclusion Y' (f y))
    (restrictMapsToHom f (mapsTo_singleton f y)) (TopCat.ofHom f) (subspaceInclusion_comp_ofHom f (mapsTo_singleton f y)) n

lemma loopRelativeHomologyMap_const (k : ℕ) :
    loopRelativeHomologyMap C R n (GenLoop.const : Ω^ (Fin n) Y y) k =
      relativeSingularHomologyMap C R (cubeBoundaryInclusion n) (𝟙 (TopCat.of ↥({y} : Set Y))) (constBoundaryToPoint y n)
          (constCubeToPoint y n) (cubeBoundaryInclusion_comp_constCubeToPoint y n) k ≫
        relativeSingularHomologyMap C R (𝟙 (TopCat.of ↥({y} : Set Y))) (pointInclusion Y y) (𝟙 _) (pointInclusion Y y) rfl k :=
  (relativeSingularHomologyMap_comp C R (cubeBoundaryInclusion n) (𝟙 (TopCat.of ↥({y} : Set Y))) (pointInclusion Y y)
    (constBoundaryToPoint y n) (constCubeToPoint y n) (cubeBoundaryInclusion_comp_constCubeToPoint y n) (𝟙 _) (pointInclusion Y y) rfl
    (subspaceInclusion_comp_ofHom ((GenLoop.const : Ω^ (Fin n) Y y) : C(I^ Fin n, Y)) (genLoop_mapsTo_boundary_singleton _)) k).symm

theorem loopRelativeHomologyClass_const : loopRelativeHomologyClass C R n (GenLoop.const : Ω^ (Fin n) Y y) = 0 := by
  rw [loopRelativeHomologyClass_def, loopRelativeHomologyMap_const,
    (isZero_relativeSingularHomology_id C R (TopCat.of ↥({y} : Set Y)) n).eq_of_tgt
      (relativeSingularHomologyMap C R (cubeBoundaryInclusion n) (𝟙 _) (constBoundaryToPoint y n) (constCubeToPoint y n) (cubeBoundaryInclusion_comp_constCubeToPoint y n) n) 0,
    zero_comp, comp_zero]

theorem loopHomologyClass_const (hn : 1 ≤ n) :
    iteratedLoopHomologyClass C R n hn (GenLoop.const : Ω^ (Fin n) Y y) = 0 := by
  rw [loopHomologyClass_def, loopRelativeHomologyClass_const, zero_comp]

def homotopyGroupToRelativeHomology : π_ n Y y → (R ⟶ relativeSingularHomologyPoint C R Y y n) :=
  Quotient.lift (loopRelativeHomologyClass C R n) fun _ _ h => loopRelativeHomologyClass_eq_of_homotopic C R n h

@[simp] lemma homotopyGroupToRelativeHomology_mk (p : Ω^ (Fin n) Y y) : homotopyGroupToRelativeHomology C R n ⟦p⟧ = loopRelativeHomologyClass C R n p := rfl

def homotopyGroupToHomology (hn : 1 ≤ n) : π_ n Y y → (R ⟶ singularHomology C R (TopCat.of Y) n) :=
  Quotient.lift (iteratedLoopHomologyClass C R n hn) fun _ _ h => by
    rw [loopHomologyClass_def, loopHomologyClass_def, loopRelativeHomologyClass_eq_of_homotopic C R n h]

@[simp] lemma homotopyGroupToHomology_mk (hn : 1 ≤ n) (p : Ω^ (Fin n) Y y) :
    homotopyGroupToHomology C R n hn ⟦p⟧ = iteratedLoopHomologyClass C R n hn p := rfl

lemma homotopyGroupToHomology_eq_toRelativeHomology_comp (hn : 1 ≤ n) (a : π_ n Y y) :
    homotopyGroupToHomology C R n hn a = homotopyGroupToRelativeHomology C R n a ≫ (singularHomologyIsoRelativePoint C R Y y n hn).inv := by
  induction a using Quotient.inductionOn with
  | h p => rfl

theorem homotopyGroupToHomology_map (hn : 1 ≤ n) (f : C(Y, Y')) (a : π_ n Y y) :
    homotopyGroupToHomology C R n hn (HomotopyGroup.map f a) = homotopyGroupToHomology C R n hn a ≫ singularHomologyMap C R (TopCat.ofHom f) n := by
  induction a using Quotient.inductionOn with
  | h p => exact loopHomologyClass_map C R n hn f p

theorem homotopyGroupToHomology_const (hn : 1 ≤ n) :
    homotopyGroupToHomology C R n hn (⟦GenLoop.const⟧ : π_ n Y y) = 0 :=
  loopHomologyClass_const C R n hn

end

section

open scoped Topology

variable {Y : Type} [TopologicalSpace Y] {y : Y} (n : ℕ)

def loopIntegralHomologyClass (hn : 1 ≤ n) (p : Ω^ (Fin n) Y y) :
    singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of Y) n :=
  (iteratedLoopHomologyClass (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) n hn p).hom (1 : ℤ)

def homotopyGroupToIntegralHomology (hn : 1 ≤ n) : π_ n Y y → singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of Y) n :=
  fun a => (homotopyGroupToHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) n hn a).hom (1 : ℤ)

@[simp] lemma homotopyGroupToIntegralHomology_mk (hn : 1 ≤ n) (p : Ω^ (Fin n) Y y) :
    homotopyGroupToIntegralHomology n hn ⟦p⟧ = loopIntegralHomologyClass n hn p := by
  rw [loopIntegralHomologyClass] <;> rfl

lemma homotopyGroupToIntegralHomology_map (hn : 1 ≤ n) {Y' : Type} [TopologicalSpace Y'] (f : C(Y, Y')) (a : π_ n Y y) :
    homotopyGroupToIntegralHomology n hn (HomotopyGroup.map f a) =
      (singularHomologyMap (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.ofHom f) n).hom (homotopyGroupToIntegralHomology n hn a) := by
  simp only [homotopyGroupToIntegralHomology, homotopyGroupToHomology_map, ModuleCat.hom_comp, LinearMap.comp_apply]

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
