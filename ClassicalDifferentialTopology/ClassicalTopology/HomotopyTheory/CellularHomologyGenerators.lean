import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CellularSingularComparison
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CubeFundamentalClass

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Metric Topology Topology.RelCWComplex
open scoped unitInterval Topology
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

attribute [local instance] Abelian.hasFiniteBiproducts

section

variable (n : ℕ)

lemma norm_cubeHomeomorphClosedBall_lt_one_of_notMem {y : I^ Fin n} (hy : y ∉ Cube.boundary (Fin n)) :
    ‖(cubeHomeomorphClosedBall n y : Fin n → ℝ)‖ < 1 :=
  lt_of_le_of_ne (mem_closedBall_zero_iff.mp (cubeHomeomorphClosedBall n y).2)
    (fun h => hy ((norm_cubeHomeomorphClosedBall_eq_one_iff n y).mp h))

def openCubeHomeomorphBall : ↥((Cube.boundary (Fin n))ᶜ) ≃ₜ ball (0 : Fin n → ℝ) 1 where
  toFun y := ⟨(cubeHomeomorphClosedBall n y.1).1, mem_ball_zero_iff.mpr (norm_cubeHomeomorphClosedBall_lt_one_of_notMem n y.2)⟩
  invFun z := ⟨(cubeHomeomorphClosedBall n).symm ⟨z.1, ball_subset_closedBall z.2⟩, fun h => by
    have := (norm_cubeHomeomorphClosedBall_eq_one_iff n _).mpr h
    rw [Homeomorph.apply_symm_apply] at this
    exact (mem_ball_zero_iff.mp z.2).ne this⟩
  left_inv y := Subtype.ext (by
    change (cubeHomeomorphClosedBall n).symm _ = _
    rw [Homeomorph.symm_apply_eq])
  right_inv z := Subtype.ext (by
    change ((cubeHomeomorphClosedBall n) ((cubeHomeomorphClosedBall n).symm _)).1 = _
    rw [Homeomorph.apply_symm_apply])
  continuous_toFun := (continuous_subtype_val.comp
    ((cubeHomeomorphClosedBall n).continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((cubeHomeomorphClosedBall n).symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _

@[simp] lemma openCubeHomeomorphBall_apply_coe (y : ↥((Cube.boundary (Fin n))ᶜ)) :
    (openCubeHomeomorphBall n y : Fin n → ℝ) = cubeHomeomorphClosedBall n y.1 := rfl

def openCubeHomeomorphOpenCell : ↥((Cube.boundary (Fin n))ᶜ) ≃ₜ standardOpenUnitBall n :=
  (openCubeHomeomorphBall n).trans (supNormBallHomeomorphL2NormBall n)

lemma openCubeHomeomorphOpenCell_eq_zero_iff (y : ↥((Cube.boundary (Fin n))ᶜ)) :
    (openCubeHomeomorphOpenCell n y : EuclideanSpace ℝ (Fin n)) = 0 ↔ y.1 = cubeCenter n := by
  rw [← cubeHomeomorphClosedBall_eq_zero_iff, openCubeHomeomorphOpenCell, Homeomorph.trans_apply]
  constructor
  · intro h
    have h' : supNormBallHomeomorphL2NormBall n (openCubeHomeomorphBall n y) = ⟨0, mem_ball_self one_pos⟩ :=
      Subtype.ext h
    have h'' := ((supNormBallHomeomorphL2NormBall n).symm_apply_eq).mpr h'.symm
    have := congrArg Subtype.val h''
    rw [supNormBallHomeomorphL2NormBall_symm_zero] at this
    exact this.symm
  · intro h
    have h' : openCubeHomeomorphBall n y = ⟨0, mem_ball_self one_pos⟩ := Subtype.ext h
    rw [h']
    exact supNormBallHomeomorphL2NormBall_zero n

def puncturedOpenCubeHomeomorphPuncturedOpenCell :
    ↥(puncturedCube n ∩ (Cube.boundary (Fin n))ᶜ) ≃ₜ ↥(puncturedOpenCell n) where
  toFun y := ⟨openCubeHomeomorphOpenCell n ⟨y.1, y.2.2⟩, fun h =>
    y.2.1 ((openCubeHomeomorphOpenCell_eq_zero_iff n ⟨y.1, y.2.2⟩).mp h)⟩
  invFun x := ⟨((openCubeHomeomorphOpenCell n).symm x.1).1,
    fun h => x.2 (by
      have := (openCubeHomeomorphOpenCell_eq_zero_iff n ((openCubeHomeomorphOpenCell n).symm x.1)).mpr h
      rwa [Homeomorph.apply_symm_apply] at this),
    ((openCubeHomeomorphOpenCell n).symm x.1).2⟩
  left_inv y := by apply Subtype.ext; change ((openCubeHomeomorphOpenCell n).symm (openCubeHomeomorphOpenCell n _)).1 = _; rw [Homeomorph.symm_apply_apply]
  right_inv x := by apply Subtype.ext; change openCubeHomeomorphOpenCell n ⟨_, _⟩ = _; simp
  continuous_toFun := ((openCubeHomeomorphOpenCell n).continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp ((openCubeHomeomorphOpenCell n).symm.continuous.comp
    continuous_subtype_val)).subtype_mk _

lemma interInclusionRight_comp_openCubeHomeomorphOpenCell :
    interInclusionRight (X := cubeTopCat n) (puncturedCube n) (Cube.boundary (Fin n))ᶜ ≫ (TopCat.isoOfHomeo (openCubeHomeomorphOpenCell n)).hom =
      (TopCat.isoOfHomeo (puncturedOpenCubeHomeomorphPuncturedOpenCell n)).hom ≫ subspaceInclusion (TopCat.of (standardOpenUnitBall n)) (puncturedOpenCell n) :=
  rfl

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

def relativeSingularHomologyCubeIsoOpenBall (k : ℕ) : relativeSingularHomologyCube C R n k ≅ relativeSingularHomologyOpenBall C R n k :=
  cubeRelativeHomologyLocalizationIso n C R k ≪≫
    relativeSingularHomologyIsoOfIsIsoPair C R _ _ (TopCat.isoOfHomeo (puncturedOpenCubeHomeomorphPuncturedOpenCell n)).hom
      (TopCat.isoOfHomeo (openCubeHomeomorphOpenCell n)).hom (interInclusionRight_comp_openCubeHomeomorphOpenCell n)
      (interInclusionRight_injective (X := cubeTopCat n) _ _) (subspaceInclusion_injective _ _) k

end

section

variable (n : ℕ) (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)
  (Y : TopCat.{0}) {A U : Set Y} (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U)
  (hH : ∀ k, IsIso (singularHomologyMap C R (subspaceInclusionOfSubset hAU) k))
  (m : C(I^ Fin n, Y)) (hmA : MapsTo m (Cube.boundary (Fin n)) A) (hmU : MapsTo m (puncturedCube n) U)
  (hmc : ∀ y, y ∉ Cube.boundary (Fin n) → m y ∉ A)

def openCubeMapToCompl : TopCat.of ↥((Cube.boundary (Fin n))ᶜ) ⟶ TopCat.of ↥(Aᶜ) :=
  TopCat.ofHom ⟨fun y => ⟨m y.1, hmc y.1 y.2⟩, (m.continuous.comp continuous_subtype_val).subtype_mk _⟩

def puncturedOpenCubeMapToInterCompl : TopCat.of ↥(puncturedCube n ∩ (Cube.boundary (Fin n))ᶜ) ⟶ TopCat.of ↥(U ∩ Aᶜ) :=
  TopCat.ofHom ⟨fun y => ⟨m y.1, hmU y.2.1, hmc y.1 y.2.2⟩, (m.continuous.comp continuous_subtype_val).subtype_mk _⟩

omit hmA in
lemma interInclusionRight_comp_openCubeMapToCompl : interInclusionRight (X := cubeTopCat n) (puncturedCube n) (Cube.boundary (Fin n))ᶜ ≫ openCubeMapToCompl n Y m hmc =
    puncturedOpenCubeMapToInterCompl n Y m hmU hmc ≫ interInclusionRight (X := Y) U Aᶜ := rfl

theorem cubeRelativeHomologyLocalizationIso_hom_naturality (k : ℕ) :
    (cubeRelativeHomologyLocalizationIso n C R k).hom ≫
        relativeSingularHomologyMap C R _ _ (puncturedOpenCubeMapToInterCompl n Y m hmU hmc) (openCubeMapToCompl n Y m hmc) (interInclusionRight_comp_openCubeMapToCompl n Y m hmU hmc) k =
      relativeSingularHomologyMapOfMapsTo C R m hmA k ≫ (relativeSingularHomologyLocalizationIso C R Y hA hU hAU hH k).hom := by
  let E := relativeSingularHomologyMap C R (interInclusionRight (X := Y) U Aᶜ) (subspaceInclusion Y U) (subspaceInclusionOfSubset Set.inter_subset_left)
    (subspaceInclusion Y Aᶜ) rfl k
  haveI : IsIso E := by
    change IsIso (relativeSingularHomologyMap C R _ _ _ _ _ k)
    rw [← excisionIso_hom C R Y U Aᶜ hU hA.isOpen_compl (union_compl_eq_univ_of_subset Y hAU) k]
    infer_instance
  rw [← cancel_mono E, Category.assoc, Category.assoc]
  have h₂ : (relativeSingularHomologyLocalizationIso C R Y hA hU hAU hH k).hom ≫ E = relativeSingularHomologyMapOfSubset C R Y hAU k :=
    relativeSingularHomologyLocalizationIso_hom_comp_excision C R Y hA hU hAU hH k
  have h₁ : (cubeRelativeHomologyLocalizationIso n C R k).hom ≫ cubeExcisionMap n C R k =
      relativeSingularHomologyMapOfSubset C R (cubeTopCat n) (boundary_subset_puncturedCube n) k :=
    relativeSingularHomologyLocalizationIso_hom_comp_excision C R (cubeTopCat n) (isClosed_cube_boundary n) (isOpen_puncturedCube n)
      (boundary_subset_puncturedCube n) (isIso_singularHomologyMap_boundary_subset_puncturedCube n C R) k
  have h₃ : relativeSingularHomologyMap C R _ _ (puncturedOpenCubeMapToInterCompl n Y m hmU hmc) (openCubeMapToCompl n Y m hmc) (interInclusionRight_comp_openCubeMapToCompl n Y m hmU hmc) k ≫ E =
      cubeExcisionMap n C R k ≫ relativeSingularHomologyMapOfMapsTo C R m hmU k := by
    change relativeSingularHomologyMap C R _ _ _ _ _ k ≫ relativeSingularHomologyMap C R _ _ _ _ _ k = _
    rw [cubeExcisionMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp]
    · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k
    all_goals rfl
  rw [h₂, h₃, reassoc_of% h₁, relativeSingularHomologyMapOfSubset, relativeSingularHomologyMapOfSubset, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo,
    relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k
  all_goals rfl

end

section

variable (Z : Type) [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)] (n : ℕ)
  (β : cell (univ : Set Z) n)

def cubeCharacteristicMap : C(I^ Fin n, ↥(cellularSkeleton Z (n + 1))) where
  toFun y := ⟨map n β (cubeHomeomorphClosedBall n y).1,
    closedCell_subset_skeletonLT_succ univ n β ⟨_, (cubeHomeomorphClosedBall n y).2, rfl⟩⟩
  continuous_toFun := ((RelCWComplex.continuousOn n β).comp_continuous
    (continuous_subtype_val.comp (cubeHomeomorphClosedBall n).continuous)
    (fun y => (cubeHomeomorphClosedBall n y).2)).subtype_mk _

@[simp] lemma cubeCharacteristicMap_apply_coe (y : I^ Fin n) :
    (cubeCharacteristicMap Z n β y : Z) = map n β (cubeHomeomorphClosedBall n y).1 := rfl

lemma cubeCharacteristicMap_mapsTo_lowerSkeleton : MapsTo (cubeCharacteristicMap Z n β) (Cube.boundary (Fin n)) (lowerSkeleton Z n) := by
  intro y hy
  rw [mem_lowerSkeleton, cubeCharacteristicMap_apply_coe]
  exact cellFrontier_subset_skeletonLT n β ⟨_, mem_sphere_zero_iff_norm.mpr
    ((norm_cubeHomeomorphClosedBall_eq_one_iff n y).mpr hy), rfl⟩

lemma cubeCharacteristicMap_notMem_lowerSkeleton (y : I^ Fin n) (hy : y ∉ Cube.boundary (Fin n)) : cubeCharacteristicMap Z n β y ∉ lowerSkeleton Z n := by
  rw [mem_lowerSkeleton, cubeCharacteristicMap_apply_coe]
  intro h
  exact Set.disjoint_left.mp (disjoint_skeletonLT_openCell_same_dim univ n β) h
    ⟨_, mem_ball_zero_iff.mpr (norm_cubeHomeomorphClosedBall_lt_one_of_notMem n hy), rfl⟩

lemma cubeCharacteristicMap_mapsTo_puncturedSkeleton : MapsTo (cubeCharacteristicMap Z n β) (puncturedCube n) (puncturedSkeleton Z n) := by
  intro y hy
  rw [mem_puncturedSkeleton, cubeCharacteristicMap_apply_coe]
  refine ⟨closedCell_subset_skeletonLT_succ univ n β ⟨_, (cubeHomeomorphClosedBall n y).2, rfl⟩, fun h => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp h
  rw [mem_singleton_iff] at hj
  by_cases hyb : y ∈ Cube.boundary (Fin n)
  · have hsk : map n β (cubeHomeomorphClosedBall n y).1 ∈ cellularSkeleton Z n :=
      (cubeCharacteristicMap_mapsTo_lowerSkeleton Z n β hyb :)
    rw [hj] at hsk
    exact map_zero_not_mem_skeletonLT j hsk
  · have hyball : (cubeHomeomorphClosedBall n y).1 ∈ ball (0 : Fin n → ℝ) 1 :=
      mem_ball_zero_iff.mpr (norm_cubeHomeomorphClosedBall_lt_one_of_notMem n hyb)
    obtain ⟨rfl, h0⟩ := eq_of_map_eq_map hyball (mem_ball_self one_pos) hj
    exact hy ((cubeHomeomorphClosedBall_eq_zero_iff n y).mp h0)

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

abbrev characteristicRelativeHomologyMap (k : ℕ) :
    relativeSingularHomologyCube C R n k ⟶ relativeSingularHomology C R (subspaceInclusion (skeletonTopCat Z (n + 1)) (lowerSkeleton Z n)) k :=
  relativeSingularHomologyMapOfMapsTo C R (cubeCharacteristicMap Z n β) (cubeCharacteristicMap_mapsTo_lowerSkeleton Z n β) k

abbrev cellClass : R ⟶ relativeSingularHomology C R (subspaceInclusion (skeletonTopCat Z (n + 1)) (lowerSkeleton Z n)) n :=
  cubeFundamentalClass C R n ≫ characteristicRelativeHomologyMap Z n β C R n

end

section

variable (Z : Type) [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)]
  [RelCWComplex.FiniteType (univ : Set Z)] (n : ℕ)
  (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

def lowerSkeletonRelativeHomologyIsoBiproduct (k : ℕ) :
    relativeSingularHomology C R (subspaceInclusion (skeletonTopCat Z (n + 1)) (lowerSkeleton Z n)) k ≅ ⨁ fun _ : cell (univ : Set Z) n => relativeSingularHomologyOpenBall C R n k :=
  relativeSingularHomologyLocalizationIso C R (skeletonTopCat Z (n + 1)) (isClosed_lowerSkeleton Z n) (isOpen_puncturedSkeleton Z n)
      (lowerSkeleton_subset_puncturedSkeleton Z n) (isIso_singularHomologyMap_lowerSkeleton_puncturedSkeleton Z C R n) k ≪≫
    relativeSingularHomologyIsoOfIsIsoPair C R (interInclusionRight (X := skeletonTopCat Z (n + 1)) (puncturedSkeleton Z n) (lowerSkeleton Z n)ᶜ)
      (subspaceInclusion (skeletonLayerTopCat Z n) (puncturedSkeletonLayer Z n))
      (TopCat.isoOfHomeo (puncturedInterComplHomeomorphPuncturedLayer Z n)).hom
      (TopCat.isoOfHomeo (lowerSkeletonComplHomeomorphLayer Z n)).hom (interInclusionRight_puncturedSkeleton_comm Z n)
      (interInclusionRight_injective (X := skeletonTopCat Z (n + 1)) (puncturedSkeleton Z n) (lowerSkeleton Z n)ᶜ)
      (subspaceInclusion_injective _ _) k ≪≫
    relativeSingularHomologyIsoBiproductOfClopenPartition C R (skeletonLayerTopCat Z n) (openCellInLayer Z n) (isClopen_openCellInLayer Z n)
      (disjoint_openCellInLayer Z n) (exists_mem_openCellInLayer Z n) (puncturedSkeletonLayer Z n) k ≪≫
    biproduct.mapIso fun i => (relativeSingularHomologyOpenBallIsoCell Z n i C R k).symm

lemma layerHomologyIsoBiproduct_eq_isoOfIsIsoPair_trans (k : ℕ) : layerHomologyIsoBiproduct Z n C R k =
    relativeSingularHomologyIsoOfIsIsoPair C R (skeletonSuccInclusion Z n) (subspaceInclusion (skeletonTopCat Z (n + 1)) (lowerSkeleton Z n))
      (TopCat.isoOfHomeo (skeletonHomeomorphLowerSkeleton Z n)).hom (𝟙 _) rfl
      (CellularFiltration.levelInclusion_injective (X := TopCat.of Z) (cellularSkeleton Z) (skeleton_subset_skeleton_succ Z) n) (subspaceInclusion_injective _ _) k ≪≫
    lowerSkeletonRelativeHomologyIsoBiproduct Z n C R k := rfl

variable (β : cell (univ : Set Z) n)

omit [RelCWComplex.FiniteType (univ : Set Z)] in
lemma relativeHomologyMap_localizedCubeCharacteristicMap_eq (k : ℕ) :
    relativeSingularHomologyMap C R _ _ (puncturedOpenCubeMapToInterCompl n (skeletonTopCat Z (n + 1)) (cubeCharacteristicMap Z n β) (cubeCharacteristicMap_mapsTo_puncturedSkeleton Z n β) (cubeCharacteristicMap_notMem_lowerSkeleton Z n β))
        (openCubeMapToCompl n (skeletonTopCat Z (n + 1)) (cubeCharacteristicMap Z n β) (cubeCharacteristicMap_notMem_lowerSkeleton Z n β))
        (interInclusionRight_comp_openCubeMapToCompl n (skeletonTopCat Z (n + 1)) (cubeCharacteristicMap Z n β) (cubeCharacteristicMap_mapsTo_puncturedSkeleton Z n β) (cubeCharacteristicMap_notMem_lowerSkeleton Z n β)) k ≫
      (relativeSingularHomologyIsoOfIsIsoPair C R (interInclusionRight (X := skeletonTopCat Z (n + 1)) (puncturedSkeleton Z n) (lowerSkeleton Z n)ᶜ)
        (subspaceInclusion (skeletonLayerTopCat Z n) (puncturedSkeletonLayer Z n))
        (TopCat.isoOfHomeo (puncturedInterComplHomeomorphPuncturedLayer Z n)).hom
        (TopCat.isoOfHomeo (lowerSkeletonComplHomeomorphLayer Z n)).hom (interInclusionRight_puncturedSkeleton_comm Z n)
        (interInclusionRight_injective (X := skeletonTopCat Z (n + 1)) (puncturedSkeleton Z n) (lowerSkeleton Z n)ᶜ)
        (subspaceInclusion_injective _ _) k).hom =
    ((relativeSingularHomologyIsoOfIsIsoPair C R _ _ (TopCat.isoOfHomeo (puncturedOpenCubeHomeomorphPuncturedOpenCell n)).hom
        (TopCat.isoOfHomeo (openCubeHomeomorphOpenCell n)).hom (interInclusionRight_comp_openCubeHomeomorphOpenCell n)
        (interInclusionRight_injective (X := cubeTopCat n) _ _) (subspaceInclusion_injective _ _) k).hom ≫
      (relativeSingularHomologyOpenBallIsoCell Z n β C R k).hom) ≫
      relativeSingularHomologyMap C R (subspaceInclusion (TopCat.of ↥(openCellInLayer Z n β)) (traceOnPiece (skeletonLayerTopCat Z n) (openCellInLayer Z n) (puncturedSkeletonLayer Z n) β))
        (subspaceInclusion (skeletonLayerTopCat Z n) (puncturedSkeletonLayer Z n)) (traceOnPieceInclusion (skeletonLayerTopCat Z n) (openCellInLayer Z n) (puncturedSkeletonLayer Z n) β)
        (subspaceInclusion (skeletonLayerTopCat Z n) (openCellInLayer Z n β)) (subspaceInclusion_comp_eq_traceOnPieceInclusion_comp (skeletonLayerTopCat Z n) (openCellInLayer Z n) (puncturedSkeletonLayer Z n) β) k := by
  rw [relativeSingularHomologyIsoOfIsIsoPair, relativeSingularHomologyIsoOfHomologyIso_hom, relativeSingularHomologyIsoOfIsIsoPair, relativeSingularHomologyIsoOfHomologyIso_hom, relativeSingularHomologyOpenBallIsoCell,
    relativeSingularHomologyIsoOfIsIsoPair, relativeSingularHomologyIsoOfHomologyIso_hom, relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp]
  · refine relativeSingularHomologyMap_congr C R _ _ ?_ ?_ _ _ k
    · apply TopCat.ext; intro y; apply Subtype.ext; apply Subtype.ext
      change map n β (cubeHomeomorphClosedBall n y.1).1 =
        (l2NormBallHomeomorphOpenCell univ n β (openCubeHomeomorphOpenCell n ⟨y.1, y.2.2⟩) : Z)
      rw [l2NormBallHomeomorphOpenCell, Homeomorph.trans_apply, openCubeHomeomorphOpenCell,
        Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
      rfl
    · apply TopCat.ext; intro y; apply Subtype.ext
      change map n β (cubeHomeomorphClosedBall n y.1).1 =
        (l2NormBallHomeomorphOpenCell univ n β (openCubeHomeomorphOpenCell n y) : Z)
      rw [l2NormBallHomeomorphOpenCell, Homeomorph.trans_apply, openCubeHomeomorphOpenCell,
        Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
      rfl
  all_goals rfl

theorem characteristicRelativeHomologyMap_comp_isoBiproduct_hom (k : ℕ) :
    characteristicRelativeHomologyMap Z n β C R k ≫ (lowerSkeletonRelativeHomologyIsoBiproduct Z n C R k).hom =
      (relativeSingularHomologyCubeIsoOpenBall n C R k).hom ≫ biproduct.ι (fun _ : cell (univ : Set Z) n => relativeSingularHomologyOpenBall C R n k) β := by
  rw [lowerSkeletonRelativeHomologyIsoBiproduct, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
    ← reassoc_of% (cubeRelativeHomologyLocalizationIso_hom_naturality n C R (skeletonTopCat Z (n + 1)) (isClosed_lowerSkeleton Z n) (isOpen_puncturedSkeleton Z n)
      (lowerSkeleton_subset_puncturedSkeleton Z n) (isIso_singularHomologyMap_lowerSkeleton_puncturedSkeleton Z C R n) (cubeCharacteristicMap Z n β) (cubeCharacteristicMap_mapsTo_lowerSkeleton Z n β)
      (cubeCharacteristicMap_mapsTo_puncturedSkeleton Z n β) (cubeCharacteristicMap_notMem_lowerSkeleton Z n β) k),
    reassoc_of% (relativeHomologyMap_localizedCubeCharacteristicMap_eq Z n C R β k), ← biproductInclusion_comp_relativeHomologyIsoBiproduct_inv,
    Category.assoc, Iso.inv_hom_id_assoc, biproduct.mapIso_hom]
  · erw [biproduct.ι_map]
    rw [Iso.symm_hom, Iso.hom_inv_id_assoc, relativeSingularHomologyCubeIsoOpenBall, Iso.trans_hom, Category.assoc]
  · exact isClopen_openCellInLayer Z n
  · exact disjoint_openCellInLayer Z n
  · exact exists_mem_openCellInLayer Z n

def cellClasses : (⨁ fun _ : cell (univ : Set Z) n => R) ⟶ relativeSingularHomology C R (subspaceInclusion (skeletonTopCat Z (n + 1)) (lowerSkeleton Z n)) n :=
  biproduct.desc fun β => cellClass Z n β C R

lemma cellClasses_comp_isoBiproduct_hom :
    cellClasses Z n C R ≫ (lowerSkeletonRelativeHomologyIsoBiproduct Z n C R n).hom =
      biproduct.map fun _ : cell (univ : Set Z) n => cubeFundamentalClass C R n ≫ (relativeSingularHomologyCubeIsoOpenBall n C R n).hom := by
  apply biproduct.hom_ext'
  intro β
  rw [cellClasses, biproduct.ι_desc_assoc, biproduct.ι_map, cellClass, Category.assoc, characteristicRelativeHomologyMap_comp_isoBiproduct_hom,
    Category.assoc]

theorem isIso_cellClasses : IsIso (cellClasses Z n C R) := by
  have h : cellClasses Z n C R =
      (biproduct.map fun _ : cell (univ : Set Z) n => cubeFundamentalClass C R n ≫ (relativeSingularHomologyCubeIsoOpenBall n C R n).hom) ≫
        (lowerSkeletonRelativeHomologyIsoBiproduct Z n C R n).inv := by
    rw [← cellClasses_comp_isoBiproduct_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  haveI : IsIso (biproduct.map fun _ : cell (univ : Set Z) n => cubeFundamentalClass C R n ≫ (relativeSingularHomologyCubeIsoOpenBall n C R n).hom) := by
    change IsIso (biproduct.mapIso fun _ : cell (univ : Set Z) n =>
      asIso (cubeFundamentalClass C R n) ≪≫ relativeSingularHomologyCubeIsoOpenBall n C R n).hom
    infer_instance
  infer_instance

def cellClassesIso : (⨁ fun _ : cell (univ : Set Z) n => R) ≅ relativeSingularHomology C R (subspaceInclusion (skeletonTopCat Z (n + 1)) (lowerSkeleton Z n)) n :=
  haveI := isIso_cellClasses Z n C R
  asIso (cellClasses Z n C R)

@[simp] lemma biproductInclusion_comp_cellClassesIso_hom (β : cell (univ : Set Z) n) :
    biproduct.ι _ β ≫ (cellClassesIso Z n C R).hom = cellClass Z n β C R :=
  biproduct.ι_desc _ _

omit [RelCWComplex.FiniteType (univ : Set Z)] in
def layerHomologyIsoRelativeHomologyLowerSkeleton (k : ℕ) :
    CellularFiltration.layerHomology C R (X := TopCat.of Z) (cellularSkeleton Z) (skeleton_subset_skeleton_succ Z) n k ≅
      relativeSingularHomology C R (subspaceInclusion (skeletonTopCat Z (n + 1)) (lowerSkeleton Z n)) k :=
  relativeSingularHomologyIsoOfIsIsoPair C R (skeletonSuccInclusion Z n) (subspaceInclusion (skeletonTopCat Z (n + 1)) (lowerSkeleton Z n))
    (TopCat.isoOfHomeo (skeletonHomeomorphLowerSkeleton Z n)).hom (𝟙 _) rfl
    (CellularFiltration.levelInclusion_injective (X := TopCat.of Z) (cellularSkeleton Z) (skeleton_subset_skeleton_succ Z) n) (subspaceInclusion_injective _ _) k

omit [RelCWComplex.FiniteType (univ : Set Z)] in
lemma layerHomologyIsoRelativeHomologyLowerSkeleton_hom (k : ℕ) :
    (layerHomologyIsoRelativeHomologyLowerSkeleton Z n C R k).hom =
      relativeSingularHomologyMap C R (skeletonSuccInclusion Z n) (subspaceInclusion (skeletonTopCat Z (n + 1)) (lowerSkeleton Z n))
        (TopCat.isoOfHomeo (skeletonHomeomorphLowerSkeleton Z n)).hom (𝟙 _) rfl k := rfl

lemma layerHomologyIsoBiproduct_eq_trans (k : ℕ) :
    layerHomologyIsoBiproduct Z n C R k = layerHomologyIsoRelativeHomologyLowerSkeleton Z n C R k ≪≫ lowerSkeletonRelativeHomologyIsoBiproduct Z n C R k := rfl

theorem isZero_relativeSingularHomology_lowerSkeleton (k : ℕ) (hkn : k ≠ n) :
    IsZero (relativeSingularHomology C R (subspaceInclusion (skeletonTopCat Z (n + 1)) (lowerSkeleton Z n)) k) :=
  (isZero_biproduct_of_isZero C (fun _ => isZero_relativeSingularHomologyOpenBall_of_ne C R n k hkn)).of_iso (lowerSkeletonRelativeHomologyIsoBiproduct Z n C R k)

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
