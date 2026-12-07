import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CellularFiltrationHomology
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeHomologyEmptyAndHomeomorph
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.ClopenPartitionAdditivity
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.DiskSphereHomology
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SkeletonDeformationRetract

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology Topology.RelCWComplex
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

attribute [local instance] Abelian.hasFiniteBiproducts

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

instance instIsEmptyPuncturedOpenCellZero : IsEmpty ↥(puncturedOpenCell 0) :=
  ⟨fun x => x.2 (norm_eq_zero.mp (by rw [EuclideanSpace.norm_eq]; simp))⟩

def relativeSingularHomologyOpenBallZeroIso (k : ℕ) : relativeSingularHomologyOpenBall C R 0 k ≅ singularHomology C R (TopCat.of (standardOpenUnitBall 0)) k :=
  (singularHomologyIsoRelativeOfIsEmpty C R (subspaceInclusion (TopCat.of (standardOpenUnitBall 0)) (puncturedOpenCell 0))
    (subspaceInclusion_injective _ _) k).symm

lemma isZero_relativeSingularHomologyOpenBall_zero {k : ℕ} (hk : k ≠ 0) : IsZero (relativeSingularHomologyOpenBall C R 0 k) :=
  (isZero_singularHomology_openCell C R 0 hk).of_iso (relativeSingularHomologyOpenBallZeroIso C R k)

theorem isZero_relativeSingularHomologyOpenBall_of_ne (n k : ℕ) (hkn : k ≠ n) : IsZero (relativeSingularHomologyOpenBall C R n k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isZero_relativeSingularHomologyOpenBall_zero C R hkn
  · exact isZero_relativeSingularHomologyOpenBall C R n k hn hkn

def relativeSingularHomologyOpenBallDimIso (n : ℕ) : relativeSingularHomologyOpenBall C R n n ≅ R :=
  match n with
  | 0 => relativeSingularHomologyOpenBallZeroIso C R 0 ≪≫ singularHomologyZeroOpenCellIso C R 0
  | n + 1 => relativeSingularHomologyOpenBallSelfIso C R (n + 1) (Nat.succ_pos n)

omit [HasCoproducts C] in
lemma isZero_biproduct_of_isZero {J : Type} [Finite J] {f : J → C} (h : ∀ j, IsZero (f j)) :
    IsZero (⨁ f) := by
  rw [IsZero.iff_id_eq_zero]
  apply biproduct.hom_ext
  intro j
  exact (h j).eq_of_tgt _ _

end

section

variable (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

def cellularSkeleton (n : ℕ) : Set X := (skeletonLT (univ : Set X) (n : ℕ∞) : Set X)

lemma skeleton_def (n : ℕ) : cellularSkeleton X n = (skeletonLT (univ : Set X) (n : ℕ∞) : Set X) := rfl

lemma skeleton_succ (n : ℕ) : cellularSkeleton X (n + 1) = (skeletonLT (univ : Set X) ((n : ℕ∞) + 1) : Set X) := rfl

lemma skeleton_subset_skeleton_succ (n : ℕ) : cellularSkeleton X n ⊆ cellularSkeleton X (n + 1) := skeletonLT_subset_skeletonLT_succ univ n

lemma skeleton_zero : cellularSkeleton X 0 = ∅ := CWComplex.skeletonLT_zero_eq_empty

lemma isClosed_skeleton (n : ℕ) : IsClosed (cellularSkeleton X n) := isClosed_skeletonLT univ n

abbrev skeletonTopCat (n : ℕ) : TopCat.{0} := TopCat.of ↥(cellularSkeleton X n)

abbrev skeletonSuccInclusion (n : ℕ) : skeletonTopCat X n ⟶ skeletonTopCat X (n + 1) :=
  CellularFiltration.levelInclusion (X := TopCat.of X) (cellularSkeleton X) (skeleton_subset_skeleton_succ X) n

def lowerSkeleton (n : ℕ) : Set ↥(cellularSkeleton X (n + 1)) := Subtype.val ⁻¹' cellularSkeleton X n

def puncturedSkeleton (n : ℕ) : Set ↥(cellularSkeleton X (n + 1)) := Subtype.val ⁻¹' skeletonMinusCellCenters (univ : Set X) n

@[simp] lemma mem_lowerSkeleton {n : ℕ} {y : ↥(cellularSkeleton X (n + 1))} : y ∈ lowerSkeleton X n ↔ (y : X) ∈ cellularSkeleton X n :=
  Iff.rfl

@[simp] lemma mem_puncturedSkeleton {n : ℕ} {y : ↥(cellularSkeleton X (n + 1))} :
    y ∈ puncturedSkeleton X n ↔ (y : X) ∈ skeletonMinusCellCenters (univ : Set X) n := Iff.rfl

lemma lowerSkeleton_subset_puncturedSkeleton (n : ℕ) : lowerSkeleton X n ⊆ puncturedSkeleton X n :=
  fun _ hy => skeletonLT_subset_skeletonMinusCellCenters n hy

lemma isClosed_lowerSkeleton (n : ℕ) : IsClosed (lowerSkeleton X n) :=
  (isClosed_skeleton X n).preimage continuous_subtype_val

def cellCenters (n : ℕ) : Set X := ⋃ i : cell (univ : Set X) n, {map n i 0}

lemma skeletonMinusCellCenters_eq (n : ℕ) : skeletonMinusCellCenters (univ : Set X) n = cellularSkeleton X (n + 1) \ cellCenters X n :=
  rfl

lemma isClosed_cellCenters [RelCWComplex.FiniteType (univ : Set X)] (n : ℕ) : IsClosed (cellCenters X n) := by
  have : cellCenters X n = Set.range fun i : cell (univ : Set X) n => map n i 0 := by
    ext x; simp [cellCenters, eq_comm]
  rw [this]
  exact (Set.finite_range _).isClosed

lemma puncturedSkeleton_eq (n : ℕ) : puncturedSkeleton X n = (Subtype.val ⁻¹' cellCenters X n)ᶜ := by
  ext y
  simp only [mem_puncturedSkeleton, skeletonMinusCellCenters_eq, mem_diff, mem_compl_iff, mem_preimage]
  exact ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩

lemma isOpen_puncturedSkeleton [RelCWComplex.FiniteType (univ : Set X)] (n : ℕ) : IsOpen (puncturedSkeleton X n) := by
  rw [puncturedSkeleton_eq]
  exact ((isClosed_cellCenters X n).preimage continuous_subtype_val).isOpen_compl

def skeletonHomeomorphLowerSkeleton (n : ℕ) : ↥(cellularSkeleton X n) ≃ₜ ↥(lowerSkeleton X n) where
  toFun x := ⟨⟨x.1, skeleton_subset_skeleton_succ X n x.2⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def skeletonMinusCellCentersHomeomorphPuncturedSkeleton (n : ℕ) :
    ↥(skeletonMinusCellCenters (univ : Set X) n) ≃ₜ ↥(puncturedSkeleton X n) where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

lemma subspaceInclusionOfSubset_lowerSkeleton_puncturedSkeleton (n : ℕ) :
    subspaceInclusionOfSubset (X := skeletonTopCat X (n + 1)) (lowerSkeleton_subset_puncturedSkeleton X n) =
      (TopCat.isoOfHomeo (skeletonHomeomorphLowerSkeleton X n)).inv ≫
        subspaceInclusionOfSubset (X := TopCat.of X) (skeletonLT_subset_skeletonMinusCellCenters (C := univ) n) ≫
          (TopCat.isoOfHomeo (skeletonMinusCellCentersHomeomorphPuncturedSkeleton X n)).hom :=
  rfl

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

lemma isIso_singularHomologyMap_lowerSkeleton_puncturedSkeleton [RelCWComplex.FiniteType (univ : Set X)] (n k : ℕ) :
    IsIso (singularHomologyMap C R (subspaceInclusionOfSubset (X := skeletonTopCat X (n + 1)) (lowerSkeleton_subset_puncturedSkeleton X n)) k) := by
  rw [subspaceInclusionOfSubset_lowerSkeleton_puncturedSkeleton, singularHomologyMap_comp, singularHomologyMap_comp]
  haveI := isIso_singularHomologyMap_inclusion_of_homotopyEquiv C R (Y := TopCat.of X)
    (skeletonLT_subset_skeletonMinusCellCenters (C := univ) n) (skeletonHomotopyEquiv univ n) (fun _ => rfl) k
  infer_instance

end

section

variable (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] (n : ℕ)

abbrev skeletonLayer : Set X := skeletonDiff (univ : Set X) n

abbrev skeletonLayerTopCat : TopCat.{0} := TopCat.of ↥(skeletonLayer X n)

def puncturedSkeletonLayer : Set ↥(skeletonLayer X n) := Subtype.val ⁻¹' skeletonMinusCellCenters (univ : Set X) n

@[simp] lemma mem_puncturedSkeletonLayer {z : ↥(skeletonLayer X n)} :
    z ∈ puncturedSkeletonLayer X n ↔ (z : X) ∈ skeletonMinusCellCenters (univ : Set X) n := Iff.rfl

def openCellInLayer (i : cell (univ : Set X) n) : Set ↥(skeletonLayer X n) := Subtype.val ⁻¹' openCell n i

@[simp] lemma mem_openCellInLayer {i : cell (univ : Set X) n} {z : ↥(skeletonLayer X n)} :
    z ∈ openCellInLayer X n i ↔ (z : X) ∈ openCell n i := Iff.rfl

lemma isClopen_openCellInLayer (i : cell (univ : Set X) n) : IsClopen (openCellInLayer X n i) :=
  isClopen_preimage_openCell_skeletonDiff univ n i

lemma disjoint_openCellInLayer (i j : cell (univ : Set X) n) (h : i ≠ j) :
    Disjoint (openCellInLayer X n i) (openCellInLayer X n j) :=
  (pairwise_disjoint_openCell univ n h).preimage Subtype.val

lemma exists_mem_openCellInLayer (z : ↥(skeletonLayer X n)) : ∃ i, z ∈ openCellInLayer X n i :=
  mem_skeletonLT_succ_diff_iff.mp z.2

def lowerSkeletonComplHomeomorphLayer : ↥((lowerSkeleton X n)ᶜ) ≃ₜ ↥(skeletonLayer X n) where
  toFun y := ⟨y.1.1, ⟨y.1.2, y.2⟩⟩
  invFun z := ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def puncturedInterComplHomeomorphPuncturedLayer :
    ↥(puncturedSkeleton X n ∩ (lowerSkeleton X n)ᶜ) ≃ₜ ↥(puncturedSkeletonLayer X n) where
  toFun y := ⟨⟨y.1.1, ⟨y.1.2, y.2.2⟩⟩, y.2.1⟩
  invFun z := ⟨⟨z.1.1, z.1.2.1⟩, ⟨z.2, z.1.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

lemma interInclusionRight_puncturedSkeleton_comm :
    interInclusionRight (X := skeletonTopCat X (n + 1)) (puncturedSkeleton X n) (lowerSkeleton X n)ᶜ ≫
        (TopCat.isoOfHomeo (lowerSkeletonComplHomeomorphLayer X n)).hom =
      (TopCat.isoOfHomeo (puncturedInterComplHomeomorphPuncturedLayer X n)).hom ≫
        subspaceInclusion (skeletonLayerTopCat X n) (puncturedSkeletonLayer X n) :=
  rfl

variable (i : cell (univ : Set X) n)

def openCellHomeomorphCellInLayer : standardOpenUnitBall n ≃ₜ ↥(openCellInLayer X n i) :=
  (l2NormBallHomeomorphOpenCell univ n i).trans
    { toFun := fun z => ⟨⟨z.1, openCell_subset_skeletonDiff univ n i z.2⟩, z.2⟩
      invFun := fun p => ⟨p.1.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

@[simp] lemma openCellHomeomorphCellInLayer_coe_coe (x : standardOpenUnitBall n) :
    ((openCellHomeomorphCellInLayer X n i x : ↥(skeletonLayer X n)) : X) = l2NormBallHomeomorphOpenCell univ n i x :=
  rfl

lemma mem_puncturedOpenCell_iff (x : standardOpenUnitBall n) :
    x ∈ puncturedOpenCell n ↔
      openCellHomeomorphCellInLayer X n i x ∈ (Subtype.val ⁻¹' puncturedSkeletonLayer X n : Set ↥(openCellInLayer X n i)) := by
  change (x : EuclideanSpace ℝ (Fin n)) ≠ 0 ↔
    (l2NormBallHomeomorphOpenCell univ n i x : X) ∈ skeletonMinusCellCenters (univ : Set X) n
  constructor
  · intro hx
    refine ⟨openCell_subset_skeletonLT_succ univ n i (l2NormBallHomeomorphOpenCell univ n i x).2,
      fun hmem => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    rw [mem_singleton_iff] at hj
    by_cases hji : j = i
    · subst hji
      apply hx
      have h0 : l2NormBallHomeomorphOpenCell univ n j x =
          l2NormBallHomeomorphOpenCell univ n j ⟨0, Metric.mem_ball_self one_pos⟩ :=
        Subtype.ext (hj.trans (l2NormBallHomeomorphOpenCell_zero univ n j).symm)
      exact congrArg Subtype.val ((l2NormBallHomeomorphOpenCell univ n j).injective h0)
    · exact Set.disjoint_left.mp (pairwise_disjoint_openCell univ n hji) (center_mem_openCell univ n j)
        (hj ▸ (l2NormBallHomeomorphOpenCell univ n i x).2)
  · rintro h hx0
    have : x = ⟨0, Metric.mem_ball_self one_pos⟩ := Subtype.ext hx0
    subst this
    rw [l2NormBallHomeomorphOpenCell_zero] at h
    exact map_zero_not_mem_skeletonMinusCellCenters i h

def puncturedOpenCellHomeomorphPuncturedCell :
    ↥(puncturedOpenCell n) ≃ₜ ↥(Subtype.val ⁻¹' puncturedSkeletonLayer X n : Set ↥(openCellInLayer X n i)) :=
  (openCellHomeomorphCellInLayer X n i).subtype (mem_puncturedOpenCell_iff X n i)

lemma subspaceInclusion_puncturedOpenCell_comm :
    subspaceInclusion (TopCat.of (standardOpenUnitBall n)) (puncturedOpenCell n) ≫
        (TopCat.isoOfHomeo (openCellHomeomorphCellInLayer X n i)).hom =
      (TopCat.isoOfHomeo (puncturedOpenCellHomeomorphPuncturedCell X n i)).hom ≫
        subspaceInclusion (TopCat.of ↥(openCellInLayer X n i)) (Subtype.val ⁻¹' puncturedSkeletonLayer X n) :=
  rfl

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

def relativeSingularHomologyOpenBallIsoCell (k : ℕ) :
    relativeSingularHomologyOpenBall C R n k ≅
      relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥(openCellInLayer X n i))
        (traceOnPiece (skeletonLayerTopCat X n) (openCellInLayer X n) (puncturedSkeletonLayer X n) i)) k :=
  relativeSingularHomologyIsoOfIsIsoPair C R (subspaceInclusion (TopCat.of (standardOpenUnitBall n)) (puncturedOpenCell n))
    (subspaceInclusion (TopCat.of ↥(openCellInLayer X n i)) (Subtype.val ⁻¹' puncturedSkeletonLayer X n))
    (TopCat.isoOfHomeo (puncturedOpenCellHomeomorphPuncturedCell X n i)).hom (TopCat.isoOfHomeo (openCellHomeomorphCellInLayer X n i)).hom
    (subspaceInclusion_puncturedOpenCell_comm X n i) (subspaceInclusion_injective _ _) (subspaceInclusion_injective _ _) k

omit i

variable [RelCWComplex.FiniteType (univ : Set X)]

def layerHomologyIsoBiproduct (k : ℕ) :
    CellularFiltration.layerHomology C R (X := TopCat.of X) (cellularSkeleton X) (skeleton_subset_skeleton_succ X) n k ≅
      ⨁ fun _ : cell (univ : Set X) n => relativeSingularHomologyOpenBall C R n k :=
  relativeSingularHomologyIsoOfIsIsoPair C R (skeletonSuccInclusion X n) (subspaceInclusion (skeletonTopCat X (n + 1)) (lowerSkeleton X n))
      (TopCat.isoOfHomeo (skeletonHomeomorphLowerSkeleton X n)).hom (𝟙 _) rfl
      (CellularFiltration.levelInclusion_injective (X := TopCat.of X) (cellularSkeleton X) (skeleton_subset_skeleton_succ X) n) (subspaceInclusion_injective _ _) k ≪≫
    relativeSingularHomologyLocalizationIso C R (skeletonTopCat X (n + 1)) (isClosed_lowerSkeleton X n) (isOpen_puncturedSkeleton X n)
      (lowerSkeleton_subset_puncturedSkeleton X n) (isIso_singularHomologyMap_lowerSkeleton_puncturedSkeleton X C R n) k ≪≫
    relativeSingularHomologyIsoOfIsIsoPair C R (interInclusionRight (X := skeletonTopCat X (n + 1)) (puncturedSkeleton X n) (lowerSkeleton X n)ᶜ)
      (subspaceInclusion (skeletonLayerTopCat X n) (puncturedSkeletonLayer X n))
      (TopCat.isoOfHomeo (puncturedInterComplHomeomorphPuncturedLayer X n)).hom
      (TopCat.isoOfHomeo (lowerSkeletonComplHomeomorphLayer X n)).hom (interInclusionRight_puncturedSkeleton_comm X n)
      (interInclusionRight_injective (X := skeletonTopCat X (n + 1)) (puncturedSkeleton X n) (lowerSkeleton X n)ᶜ)
      (subspaceInclusion_injective _ _) k ≪≫
    relativeSingularHomologyIsoBiproductOfClopenPartition C R (skeletonLayerTopCat X n) (openCellInLayer X n) (isClopen_openCellInLayer X n)
      (disjoint_openCellInLayer X n) (exists_mem_openCellInLayer X n) (puncturedSkeletonLayer X n) k ≪≫
    biproduct.mapIso fun i => (relativeSingularHomologyOpenBallIsoCell X n i C R k).symm

theorem isZero_layerHomology (k : ℕ) (hkn : k ≠ n) :
    IsZero (CellularFiltration.layerHomology C R (X := TopCat.of X) (cellularSkeleton X) (skeleton_subset_skeleton_succ X) n k) :=
  (isZero_biproduct_of_isZero C (fun _ => isZero_relativeSingularHomologyOpenBall_of_ne C R n k hkn)).of_iso (layerHomologyIsoBiproduct X n C R k)

def layerHomologyIsoFreeOnCells :
    CellularFiltration.layerHomology C R (X := TopCat.of X) (cellularSkeleton X) (skeleton_subset_skeleton_succ X) n n ≅
      ⨁ fun _ : cell (univ : Set X) n => R :=
  layerHomologyIsoBiproduct X n C R n ≪≫ biproduct.mapIso fun _ => relativeSingularHomologyOpenBallDimIso C R n

end

section

variable (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.FiniteType (univ : Set X)]
  (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

theorem cellLike_skeleton : CellularFiltration.HasConcentratedRelativeHomology C R (X := TopCat.of X) (cellularSkeleton X) (skeleton_subset_skeleton_succ X) :=
  fun n k hkn => isZero_layerHomology X n C R k hkn

theorem isZero_singularHomology_of_skeleton_eq_univ {d : ℕ} (hd : cellularSkeleton X d = univ) (k : ℕ) (hk : d ≤ k) :
    IsZero (singularHomology C R (TopCat.of X) k) :=
  CellularFiltration.isZero_singularHomology_of_le (cellLike_skeleton X C R) (skeleton_zero X) hd k hk

def cellularHomologyIsoSingularHomology {d : ℕ} (hd : cellularSkeleton X d = univ) (n : ℕ) :
    (CellularFiltration.cellularShortComplex (C := C) (R := R) (X := TopCat.of X) (G := cellularSkeleton X) (hmono := skeleton_subset_skeleton_succ X) n).homology ≅
      singularHomology C R (TopCat.of X) (n + 1) :=
  CellularFiltration.cellularHomologyIso (cellLike_skeleton X C R) (skeleton_zero X) hd n

def cellularHomologyIsoSingularHomologyZero {d : ℕ} (hd : cellularSkeleton X d = univ) :
    (CellularFiltration.cellularShortComplexZero (C := C) (R := R) (X := TopCat.of X) (G := cellularSkeleton X) (hmono := skeleton_subset_skeleton_succ X)).homology ≅
      singularHomology C R (TopCat.of X) 0 :=
  CellularFiltration.cellularHomologyIsoZero (cellLike_skeleton X C R) (skeleton_zero X) hd

def cellularShortComplexMiddleIso (n : ℕ) :
    (CellularFiltration.cellularShortComplex (C := C) (R := R) (X := TopCat.of X) (G := cellularSkeleton X) (hmono := skeleton_subset_skeleton_succ X) n).X₂ ≅
      ⨁ fun _ : cell (univ : Set X) (n + 1) => R :=
  layerHomologyIsoFreeOnCells X (n + 1) C R

omit [RelCWComplex.FiniteType (univ : Set X)] in
theorem exists_skeleton_eq_univ [RelCWComplex.FiniteDimensional (univ : Set X)] : ∃ d : ℕ, cellularSkeleton X d = univ :=
  exists_skeletonLT_eq_univ X

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
