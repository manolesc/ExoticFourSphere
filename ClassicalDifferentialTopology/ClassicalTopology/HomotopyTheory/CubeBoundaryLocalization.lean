import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CubeRelativeHomology
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeHomotopyGroup
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SkeletonDeformationRetract
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CylinderProjectionHomology

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Metric
open scoped unitInterval Topology Topology.Homotopy
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

variable (n : ℕ)

def cubeCenter : I^ Fin n := fun _ => ⟨2⁻¹, by norm_num, by norm_num⟩

@[simp] lemma cubeCenter_apply (i : Fin n) : ((cubeCenter n i : I) : ℝ) = 2⁻¹ := rfl

def cubeHomeomorphClosedBall : (I^ Fin n) ≃ₜ (closedBall (0 : Fin n → ℝ) 1) where
  toFun y := ⟨fun i => 2 * (y i : ℝ) - 1, mem_closedBall_zero_iff.mpr
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [Real.norm_eq_abs]; exact abs_two_mul_sub_one_le (y i))⟩
  invFun x := fun i => ⟨(x.1 i + 1) / 2, by
    have h : |x.1 i| ≤ 1 := by
      have := norm_le_pi_norm x.1 i
      rw [Real.norm_eq_abs] at this
      exact this.trans (mem_closedBall_zero_iff.mp x.2)
    rw [abs_le] at h
    constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_one (by norm_num)]; linarith⟩
  left_inv y := by funext i; apply Subtype.ext; simp only; ring
  right_inv x := by apply Subtype.ext; funext i; simp only; ring
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const
  continuous_invFun := by
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    exact (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const _

@[simp] lemma cubeHomeomorphClosedBall_apply_coe (y : I^ Fin n) (i : Fin n) :
    (cubeHomeomorphClosedBall n y : Fin n → ℝ) i = 2 * (y i : ℝ) - 1 := rfl

@[simp] lemma cubeHomeomorphClosedBall_cubeCenter :
    (cubeHomeomorphClosedBall n (cubeCenter n) : Fin n → ℝ) = 0 := by
  funext i; simp

lemma cubeHomeomorphClosedBall_eq_zero_iff (y : I^ Fin n) :
    (cubeHomeomorphClosedBall n y : Fin n → ℝ) = 0 ↔ y = cubeCenter n := by
  constructor
  · intro h
    funext i
    apply Subtype.ext
    have := congrFun h i
    simp only [cubeHomeomorphClosedBall_apply_coe, Pi.zero_apply] at this
    simp only [cubeCenter_apply]
    linarith
  · rintro rfl; exact cubeHomeomorphClosedBall_cubeCenter n

lemma norm_cubeHomeomorphClosedBall_eq_one_iff (y : I^ Fin n) :
    ‖(cubeHomeomorphClosedBall n y : Fin n → ℝ)‖ = 1 ↔ y ∈ Cube.boundary (Fin n) :=
  norm_two_mul_sub_one_eq_one_iff n y

def puncturedCube : Set (I^ Fin n) := {cubeCenter n}ᶜ

lemma isOpen_puncturedCube : IsOpen (puncturedCube n) := isOpen_compl_singleton

lemma boundary_subset_puncturedCube : Cube.boundary (Fin n) ⊆ puncturedCube n := by
  intro y hy h
  rw [mem_singleton_iff] at h
  subst h
  obtain ⟨i, hi | hi⟩ := hy <;>
  · have := congrArg (fun t : I => (t : ℝ)) hi
    simp [cubeCenter] at this

lemma isClosed_cube_boundary : IsClosed (Cube.boundary (Fin n)) := by
  have : Cube.boundary (Fin n) = ⋃ i : Fin n, ({y | y i = 0} ∪ {y | y i = 1}) := by
    ext y; simp [Cube.boundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    ((isClosed_singleton.preimage (continuous_apply i)).union
      (isClosed_singleton.preimage (continuous_apply i)))

def sphereHomotopyEquivPuncturedClosedBall :
    ContinuousMap.HomotopyEquiv (sphere (0 : Fin n → ℝ) 1)
      ↥({x : closedBall (0 : Fin n → ℝ) 1 | (x : Fin n → ℝ) ≠ 0}) where
  toFun := ⟨fun x => ⟨⟨x.1, sphere_subset_closedBall x.2⟩, ne_zero_of_mem_unit_sphere x⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  invFun := ⟨fun z => ⟨radialProjection z.1.1, radialProjection_mem_sphere z.2⟩,
    (continuousOn_radialProjection.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      fun z => z.2).subtype_mk _⟩
  left_inv := by
    refine ⟨ContinuousMap.Homotopy.refl _ |>.cast ?_ rfl⟩
    ext x : 1
    exact (Subtype.ext (radialProjection_of_mem_sphere x.2)).symm
  right_inv := ⟨
    { toFun := fun p => ⟨⟨radialHomotopy (1 - (p.1 : ℝ)) p.2.1.1,
          radialHomotopy_mem_closedBall ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩ p.2.1.2 p.2.2⟩,
        radialHomotopy_ne_zero ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩ p.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuousOn_radialHomotopy.comp_continuous
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
            ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd))
          fun p => ⟨mem_univ _, p.2.2⟩
      map_zero_left := fun z => by
        apply Subtype.ext; apply Subtype.ext
        change radialHomotopy (1 - 0) z.1.1 = radialProjection z.1.1
        rw [sub_zero, radialHomotopy_one]
      map_one_left := fun z => by
        apply Subtype.ext; apply Subtype.ext
        change radialHomotopy (1 - 1) z.1.1 = z.1.1
        rw [sub_self, radialHomotopy_zero] }⟩

@[simp] lemma sphereHomotopyEquivPuncturedClosedBall_apply (x : sphere (0 : Fin n → ℝ) 1) :
    ((sphereHomotopyEquivPuncturedClosedBall n x : closedBall (0 : Fin n → ℝ) 1) : Fin n → ℝ) = x :=
  rfl

end

section

variable (n : ℕ)

lemma cubeHomeomorphClosedBall_ne_zero {y : I^ Fin n} (hy : y ∈ puncturedCube n) :
    (cubeHomeomorphClosedBall n y : Fin n → ℝ) ≠ 0 :=
  fun h => hy ((cubeHomeomorphClosedBall_eq_zero_iff n y).mp h)

lemma cubeHomeomorphClosedBall_symm_mem_boundary_of_norm_eq_one {z : closedBall (0 : Fin n → ℝ) 1} (hz : ‖(z : Fin n → ℝ)‖ = 1) :
    (cubeHomeomorphClosedBall n).symm z ∈ Cube.boundary (Fin n) := by
  rw [← norm_cubeHomeomorphClosedBall_eq_one_iff, Homeomorph.apply_symm_apply]
  exact hz

def cubeRadialProjection : C(↥(puncturedCube n), ↥(Cube.boundary (Fin n))) where
  toFun y := ⟨(cubeHomeomorphClosedBall n).symm
      ⟨radialProjection (cubeHomeomorphClosedBall n y.1 : Fin n → ℝ),
        sphere_subset_closedBall (radialProjection_mem_sphere (cubeHomeomorphClosedBall_ne_zero n y.2))⟩,
    cubeHomeomorphClosedBall_symm_mem_boundary_of_norm_eq_one n (norm_radialProjection (cubeHomeomorphClosedBall_ne_zero n y.2))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((cubeHomeomorphClosedBall n).symm.continuous.comp
      (Continuous.subtype_mk ?_ _)) _
    exact continuousOn_radialProjection.comp_continuous
      (continuous_subtype_val.comp ((cubeHomeomorphClosedBall n).continuous.comp continuous_subtype_val))
      fun y => cubeHomeomorphClosedBall_ne_zero n y.2

lemma cubeRadialProjection_of_mem_boundary (y : ↥(puncturedCube n)) (hy : y.1 ∈ Cube.boundary (Fin n)) :
    (cubeRadialProjection n y : I^ Fin n) = y.1 := by
  change (cubeHomeomorphClosedBall n).symm _ = _
  rw [Homeomorph.symm_apply_eq]
  apply Subtype.ext
  exact radialProjection_of_norm_eq_one ((norm_cubeHomeomorphClosedBall_eq_one_iff n y.1).mpr hy)

def cubeRadialHomotopy :
    ContinuousMap.Homotopy
      ((⟨Set.inclusion (boundary_subset_puncturedCube n), continuous_inclusion _⟩ :
          C(↥(Cube.boundary (Fin n)), ↥(puncturedCube n))).comp (cubeRadialProjection n))
      (ContinuousMap.id ↥(puncturedCube n)) where
  toFun p := ⟨(cubeHomeomorphClosedBall n).symm
      ⟨radialHomotopy (1 - (p.1 : ℝ)) (cubeHomeomorphClosedBall n p.2.1 : Fin n → ℝ),
        radialHomotopy_mem_closedBall ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩
          (cubeHomeomorphClosedBall n p.2.1).2 (cubeHomeomorphClosedBall_ne_zero n p.2.2)⟩, by
      intro h
      rw [mem_singleton_iff, Homeomorph.symm_apply_eq] at h
      have h' := congrArg Subtype.val h
      rw [cubeHomeomorphClosedBall_cubeCenter] at h'
      exact radialHomotopy_ne_zero ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩
        (cubeHomeomorphClosedBall_ne_zero n p.2.2) h'⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((cubeHomeomorphClosedBall n).symm.continuous.comp
      (Continuous.subtype_mk ?_ _)) _
    exact continuousOn_radialHomotopy.comp_continuous
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp ((cubeHomeomorphClosedBall n).continuous.comp
          (continuous_subtype_val.comp continuous_snd))))
      fun p => ⟨mem_univ _, cubeHomeomorphClosedBall_ne_zero n p.2.2⟩
  map_zero_left y := by
    apply Subtype.ext
    change (cubeHomeomorphClosedBall n).symm _ = ((cubeRadialProjection n y : ↥(Cube.boundary (Fin n))) : I^ Fin n)
    congr 1
    apply Subtype.ext
    change radialHomotopy (1 - 0) _ = radialProjection _
    rw [sub_zero, radialHomotopy_one]
  map_one_left y := by
    apply Subtype.ext
    change (cubeHomeomorphClosedBall n).symm _ = y.1
    rw [Homeomorph.symm_apply_eq]
    apply Subtype.ext
    change radialHomotopy (1 - 1) _ = _
    rw [sub_self, radialHomotopy_zero]

def cubeBoundaryHomotopyEquivPuncturedCube :
    ContinuousMap.HomotopyEquiv ↥(Cube.boundary (Fin n)) ↥(puncturedCube n) where
  toFun := ⟨Set.inclusion (boundary_subset_puncturedCube n), continuous_inclusion _⟩
  invFun := cubeRadialProjection n
  left_inv := by
    have h : (cubeRadialProjection n).comp ⟨Set.inclusion (boundary_subset_puncturedCube n), continuous_inclusion _⟩ =
        ContinuousMap.id _ := by
      ext y : 1
      exact Subtype.ext (cubeRadialProjection_of_mem_boundary n _ y.2)
    rw [h]
  right_inv := ⟨cubeRadialHomotopy n⟩

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

lemma isIso_singularHomologyMap_boundary_subset_puncturedCube (k : ℕ) :
    IsIso (singularHomologyMap C R (subspaceInclusionOfSubset (X := cubeTopCat n) (boundary_subset_puncturedCube n)) k) :=
  isIso_singularHomologyMap_inclusion_of_homotopyEquiv C R (Y := cubeTopCat n) (boundary_subset_puncturedCube n)
    (cubeBoundaryHomotopyEquivPuncturedCube n) (fun _ => rfl) k

end

section

variable (m : ℕ)

abbrev UnitCubeFrontier : Type := ↥(Cube.boundary (Fin (m + 1)))

abbrev cubeBoundaryTopCat : TopCat.{0} := TopCat.of (UnitCubeFrontier m)

def topAndSideFaces : Set (UnitCubeFrontier m) :=
  {y | y.1 (Fin.last m) = 1 ∨ Cube.init y.1 ∈ Cube.boundary (Fin m)}

lemma mem_topAndSideFaces_iff (y : UnitCubeFrontier m) :
    y ∈ topAndSideFaces m ↔ y.1 (Fin.last m) = 1 ∨ Cube.init y.1 ∈ Cube.boundary (Fin m) := Iff.rfl

lemma isClosed_topAndSideFaces : IsClosed (topAndSideFaces m) := by
  have : topAndSideFaces m = Subtype.val ⁻¹' ({y : I^ Fin (m + 1) | y (Fin.last m) = 1} ∪
      {y | Cube.init y ∈ Cube.boundary (Fin m)}) := rfl
  rw [this]
  exact ((isClosed_singleton.preimage (continuous_apply _)).union
    ((isClosed_cube_boundary m).preimage Cube.continuous_init)).preimage continuous_subtype_val

def bottomFaceMap : C(I^ Fin m, UnitCubeFrontier m) :=
  ⟨fun u => ⟨Cube.snoc u 0, Cube.snoc_zero_mem_boundary u⟩,
    (Cube.continuous_snoc.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

@[simp] lemma bottomFaceMap_apply_coe (u : I^ Fin m) : (bottomFaceMap m u : I^ Fin (m + 1)) = Cube.snoc u 0 := rfl

lemma bottomFaceMap_mapsTo_topAndSideFaces : MapsTo (bottomFaceMap m) (Cube.boundary (Fin m)) (topAndSideFaces m) :=
  fun u hu => Or.inr (by simpa using hu)

lemma bottomFaceMap_mem_topAndSideFaces_iff (u : I^ Fin m) : bottomFaceMap m u ∈ topAndSideFaces m ↔ u ∈ Cube.boundary (Fin m) := by
  simp [mem_topAndSideFaces_iff, bottomFaceMap]

def bottomFaceCenter : UnitCubeFrontier m := bottomFaceMap m (cubeCenter m)

lemma bottomFaceCenter_notMem_topAndSideFaces : bottomFaceCenter m ∉ topAndSideFaces m := by
  rw [bottomFaceCenter, bottomFaceMap_mem_topAndSideFaces_iff]
  exact fun h => boundary_subset_puncturedCube m h rfl

def puncturedCubeBoundary : Set (UnitCubeFrontier m) := {bottomFaceCenter m}ᶜ

lemma isOpen_puncturedCubeBoundary : IsOpen (puncturedCubeBoundary m) := isOpen_compl_singleton

lemma topAndSideFaces_subset_puncturedCubeBoundary : topAndSideFaces m ⊆ puncturedCubeBoundary m := by
  intro y hy h
  rw [mem_singleton_iff] at h
  exact bottomFaceCenter_notMem_topAndSideFaces m (h ▸ hy)

lemma bottomFaceMap_mem_puncturedCubeBoundary {u : I^ Fin m} (hu : u ∈ puncturedCube m) : bottomFaceMap m u ∈ puncturedCubeBoundary m := by
  intro h
  rw [mem_singleton_iff, bottomFaceCenter] at h
  exact hu (by simpa using congrArg (fun y : UnitCubeFrontier m => Cube.init y.1) h)

lemma last_eq_zero_of_notMem_topAndSideFaces {y : UnitCubeFrontier m} (hy : y ∉ topAndSideFaces m) : y.1 (Fin.last m) = 0 := by
  rcases (Cube.mem_boundary_succ_iff y.1).mp y.2 with (h | h) | h
  · exact h
  · exact absurd (Or.inl h) hy
  · exact absurd (Or.inr h) hy

def topAndSideFacesHomotopyEquivCube : ContinuousMap.HomotopyEquiv ↥(topAndSideFaces m) (I^ Fin m) where
  toFun := ⟨fun y => Cube.init y.1.1, Cube.continuous_init.comp
    (continuous_subtype_val.comp continuous_subtype_val)⟩
  invFun := ⟨fun u => ⟨⟨Cube.snoc u 1, Cube.snoc_one_mem_boundary u⟩, Or.inl (by simp)⟩,
    ((Cube.continuous_snoc.comp (continuous_id.prodMk continuous_const)).subtype_mk _).subtype_mk _⟩
  left_inv := ⟨
    { toFun := fun p => ⟨⟨Cube.snoc (Cube.init p.2.1.1)
          ⟨(1 - (p.1 : ℝ)) + p.1 * (p.2.1.1 (Fin.last m) : ℝ), by
            constructor <;> nlinarith [p.1.2.1, p.1.2.2, (p.2.1.1 (Fin.last m)).2.1,
              (p.2.1.1 (Fin.last m)).2.2]⟩, by
          rcases p.2.2 with h | h
          · have : ((1 - (p.1 : ℝ)) + p.1 * (p.2.1.1 (Fin.last m) : ℝ)) = 1 := by
              rw [h]; push_cast; ring
            convert Cube.snoc_one_mem_boundary (Cube.init p.2.1.1) using 2
            exact Subtype.ext this
          · exact Cube.snoc_mem_boundary_of_mem h _⟩, by
          rcases p.2.2 with h | h
          · left
            change Cube.snoc _ _ (Fin.last m) = 1
            rw [Cube.snoc_last]
            apply Subtype.ext
            change (1 - (p.1 : ℝ)) + p.1 * (p.2.1.1 (Fin.last m) : ℝ) = 1
            rw [h]; push_cast; ring
          · right
            change Cube.init (Cube.snoc _ _) ∈ _
            rw [Cube.init_snoc]
            exact h⟩
      continuous_toFun := by
        have hs : Continuous fun p : I × ↥(topAndSideFaces m) =>
            (1 - (p.1 : ℝ)) + p.1 * (p.2.1.1 (Fin.last m) : ℝ) :=
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
            ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp ((continuous_apply _).comp
                ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd))))
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact Cube.continuous_snoc.comp ((Cube.continuous_init.comp
          ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd)).prodMk
            (hs.subtype_mk _))
      map_zero_left := fun y => by
        apply Subtype.ext; apply Subtype.ext
        change Cube.snoc (Cube.init y.1.1) _ = Cube.snoc (Cube.init y.1.1) 1
        congr 1
        apply Subtype.ext
        change (1 - (0 : ℝ)) + 0 * _ = 1
        ring
      map_one_left := fun y => by
        apply Subtype.ext; apply Subtype.ext
        change Cube.snoc (Cube.init y.1.1) _ = y.1.1
        conv_rhs => rw [← Cube.snoc_init_self y.1.1]
        congr 1
        apply Subtype.ext
        change (1 - (1 : ℝ)) + 1 * _ = _
        ring }⟩
  right_inv := by
    have h : (⟨fun y : ↥(topAndSideFaces m) => Cube.init y.1.1, Cube.continuous_init.comp
        (continuous_subtype_val.comp continuous_subtype_val)⟩ : C(↥(topAndSideFaces m), I^ Fin m)).comp
        ⟨fun u => ⟨⟨Cube.snoc u 1, Cube.snoc_one_mem_boundary u⟩, Or.inl (by simp)⟩,
          ((Cube.continuous_snoc.comp (continuous_id.prodMk continuous_const)).subtype_mk _).subtype_mk _⟩ =
        ContinuousMap.id _ := by
      ext u : 1
      exact Cube.init_snoc u 1
    rw [h]

instance instContractibleSpaceTopAndSideFaces : ContractibleSpace ↥(topAndSideFaces m) := (topAndSideFacesHomotopyEquivCube m).contractibleSpace

def puncturedCubeBoundaryHomeomorphSphereAwayFrom :
    ↥(puncturedCubeBoundary m) ≃ₜ ↥(unitSphere.awayFrom (cubeBoundaryHomeomorphUnitSphere m (bottomFaceCenter m))) :=
  (cubeBoundaryHomeomorphUnitSphere m).subtype fun y => by
    change y ≠ bottomFaceCenter m ↔ cubeBoundaryHomeomorphUnitSphere m y ≠ _
    rw [(cubeBoundaryHomeomorphUnitSphere m).injective.ne_iff]

instance instContractibleSpacePuncturedCubeBoundary : ContractibleSpace ↥(puncturedCubeBoundary m) :=
  (puncturedCubeBoundaryHomeomorphSphereAwayFrom m).contractibleSpace

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

lemma isIso_singularHomologyMap_of_contractibleSpace {A B : TopCat.{0}} [ContractibleSpace A] [ContractibleSpace B]
    (f : A ⟶ B) (k : ℕ) : IsIso (singularHomologyMap C R f k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isIso_singularHomologyMap_zero C R f
  · exact ⟨⟨0, (isZero_singularHomology_of_contractibleSpace C R A (Nat.pos_iff_ne_zero.mp hk)).eq_of_src _ _,
      (isZero_singularHomology_of_contractibleSpace C R B (Nat.pos_iff_ne_zero.mp hk)).eq_of_src _ _⟩⟩

lemma isIso_singularHomologyMap_topAndSideFaces_punctured (k : ℕ) :
    IsIso (singularHomologyMap C R (subspaceInclusionOfSubset (X := cubeBoundaryTopCat m) (topAndSideFaces_subset_puncturedCubeBoundary m)) k) :=
  isIso_singularHomologyMap_of_contractibleSpace C R _ k

end

section

variable (m : ℕ)

def openCubeHomeomorphOpenBottomFace : ↥((Cube.boundary (Fin m))ᶜ) ≃ₜ ↥((topAndSideFaces m)ᶜ) where
  toFun y := ⟨bottomFaceMap m y.1, fun h => y.2 ((bottomFaceMap_mem_topAndSideFaces_iff m y.1).mp h)⟩
  invFun z := ⟨Cube.init z.1.1, fun h => z.2 (Or.inr h)⟩
  left_inv y := Subtype.ext (Cube.init_snoc y.1 0)
  right_inv z := by
    apply Subtype.ext; apply Subtype.ext
    change Cube.snoc (Cube.init z.1.1) 0 = z.1.1
    conv_rhs => rw [← Cube.snoc_init_self z.1.1, last_eq_zero_of_notMem_topAndSideFaces m z.2]
  continuous_toFun := ((bottomFaceMap m).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Cube.continuous_init.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

def puncturedOpenCubeHomeomorphOpenBottomFace :
    ↥(puncturedCube m ∩ (Cube.boundary (Fin m))ᶜ) ≃ₜ ↥(puncturedCubeBoundary m ∩ (topAndSideFaces m)ᶜ) where
  toFun y := ⟨bottomFaceMap m y.1, bottomFaceMap_mem_puncturedCubeBoundary m y.2.1,
    fun h => y.2.2 ((bottomFaceMap_mem_topAndSideFaces_iff m y.1).mp h)⟩
  invFun z := ⟨Cube.init z.1.1, fun h => z.2.1 (by
      rw [mem_singleton_iff] at h ⊢
      apply Subtype.ext
      change z.1.1 = Cube.snoc (cubeCenter m) 0
      rw [← h, ← last_eq_zero_of_notMem_topAndSideFaces m z.2.2, Cube.snoc_init_self]),
    fun h => z.2.2 (Or.inr h)⟩
  left_inv y := Subtype.ext (Cube.init_snoc y.1 0)
  right_inv z := by
    apply Subtype.ext; apply Subtype.ext
    change Cube.snoc (Cube.init z.1.1) 0 = z.1.1
    conv_rhs => rw [← Cube.snoc_init_self z.1.1, last_eq_zero_of_notMem_topAndSideFaces m z.2.2]
  continuous_toFun := ((bottomFaceMap m).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Cube.continuous_init.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

lemma interInclusionRight_comp_openCubeHomeomorphOpenBottomFace :
    interInclusionRight (X := cubeTopCat m) (puncturedCube m) (Cube.boundary (Fin m))ᶜ ≫
        (TopCat.isoOfHomeo (openCubeHomeomorphOpenBottomFace m)).hom =
      (TopCat.isoOfHomeo (puncturedOpenCubeHomeomorphOpenBottomFace m)).hom ≫
        interInclusionRight (X := cubeBoundaryTopCat m) (puncturedCubeBoundary m) (topAndSideFaces m)ᶜ :=
  rfl

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

abbrev bottomFaceRelativeHomologyMap (k : ℕ) :
    relativeSingularHomologyCube C R m k ⟶ relativeSingularHomology C R (subspaceInclusion (cubeBoundaryTopCat m) (topAndSideFaces m)) k :=
  relativeSingularHomologyMapOfMapsTo C R (bottomFaceMap m) (bottomFaceMap_mapsTo_topAndSideFaces m) k

def cubeRelativeHomologyLocalizationIso (k : ℕ) :
    relativeSingularHomologyCube C R m k ≅
      relativeSingularHomology C R (interInclusionRight (X := cubeTopCat m) (puncturedCube m) (Cube.boundary (Fin m))ᶜ) k :=
  relativeSingularHomologyLocalizationIso C R (cubeTopCat m) (isClosed_cube_boundary m) (isOpen_puncturedCube m)
    (boundary_subset_puncturedCube m) (isIso_singularHomologyMap_boundary_subset_puncturedCube m C R) k

def cubeBoundaryRelativeHomologyLocalizationIso (k : ℕ) :
    relativeSingularHomology C R (subspaceInclusion (cubeBoundaryTopCat m) (topAndSideFaces m)) k ≅
      relativeSingularHomology C R (interInclusionRight (X := cubeBoundaryTopCat m) (puncturedCubeBoundary m) (topAndSideFaces m)ᶜ) k :=
  relativeSingularHomologyLocalizationIso C R (cubeBoundaryTopCat m) (isClosed_topAndSideFaces m) (isOpen_puncturedCubeBoundary m)
    (topAndSideFaces_subset_puncturedCubeBoundary m) (isIso_singularHomologyMap_topAndSideFaces_punctured m C R) k

def openCubeRelativeHomologyIso (k : ℕ) :
    relativeSingularHomology C R (interInclusionRight (X := cubeTopCat m) (puncturedCube m) (Cube.boundary (Fin m))ᶜ) k ≅
      relativeSingularHomology C R (interInclusionRight (X := cubeBoundaryTopCat m) (puncturedCubeBoundary m) (topAndSideFaces m)ᶜ) k :=
  relativeSingularHomologyIsoOfIsIsoPair C R _ _ (TopCat.isoOfHomeo (puncturedOpenCubeHomeomorphOpenBottomFace m)).hom
    (TopCat.isoOfHomeo (openCubeHomeomorphOpenBottomFace m)).hom (interInclusionRight_comp_openCubeHomeomorphOpenBottomFace m)
    (interInclusionRight_injective (X := cubeTopCat m) _ _) (interInclusionRight_injective (X := cubeBoundaryTopCat m) _ _) k

lemma mapsTo_bottomFaceMap_puncturedCube : MapsTo (bottomFaceMap m) (puncturedCube m) (puncturedCubeBoundary m) :=
  fun _ hu => bottomFaceMap_mem_puncturedCubeBoundary m hu

abbrev cubeExcisionMap (k : ℕ) :
    relativeSingularHomology C R (interInclusionRight (X := cubeTopCat m) (puncturedCube m) (Cube.boundary (Fin m))ᶜ) k ⟶
      relativeSingularHomology C R (subspaceInclusion (cubeTopCat m) (puncturedCube m)) k :=
  relativeSingularHomologyMap C R (interInclusionRight (X := cubeTopCat m) (puncturedCube m) (Cube.boundary (Fin m))ᶜ)
    (subspaceInclusion (cubeTopCat m) (puncturedCube m)) (subspaceInclusionOfSubset Set.inter_subset_left)
    (subspaceInclusion (cubeTopCat m) (Cube.boundary (Fin m))ᶜ) rfl k

abbrev cubeBoundaryExcisionMap (k : ℕ) :
    relativeSingularHomology C R (interInclusionRight (X := cubeBoundaryTopCat m) (puncturedCubeBoundary m) (topAndSideFaces m)ᶜ) k ⟶
      relativeSingularHomology C R (subspaceInclusion (cubeBoundaryTopCat m) (puncturedCubeBoundary m)) k :=
  relativeSingularHomologyMap C R (interInclusionRight (X := cubeBoundaryTopCat m) (puncturedCubeBoundary m) (topAndSideFaces m)ᶜ)
    (subspaceInclusion (cubeBoundaryTopCat m) (puncturedCubeBoundary m)) (subspaceInclusionOfSubset Set.inter_subset_left)
    (subspaceInclusion (cubeBoundaryTopCat m) (topAndSideFaces m)ᶜ) rfl k

lemma isIso_cubeBoundaryExcisionMap (k : ℕ) : IsIso (cubeBoundaryExcisionMap m C R k) := by
  rw [cubeBoundaryExcisionMap, ← excisionIso_hom C R (cubeBoundaryTopCat m) (puncturedCubeBoundary m) (topAndSideFaces m)ᶜ (isOpen_puncturedCubeBoundary m)
    (isClosed_topAndSideFaces m).isOpen_compl (union_compl_eq_univ_of_subset (cubeBoundaryTopCat m) (topAndSideFaces_subset_puncturedCubeBoundary m)) k]
  infer_instance

abbrev bottomFaceRelativeHomologyMapPunctured (k : ℕ) :
    relativeSingularHomology C R (subspaceInclusion (cubeTopCat m) (puncturedCube m)) k ⟶ relativeSingularHomology C R (subspaceInclusion (cubeBoundaryTopCat m) (puncturedCubeBoundary m)) k :=
  relativeSingularHomologyMapOfMapsTo C R (bottomFaceMap m) (mapsTo_bottomFaceMap_puncturedCube m) k

lemma openCubeRelativeHomologyIso_hom_comp_excisionMap (k : ℕ) :
    (openCubeRelativeHomologyIso m C R k).hom ≫ cubeBoundaryExcisionMap m C R k = cubeExcisionMap m C R k ≫ bottomFaceRelativeHomologyMapPunctured m C R k := by
  rw [openCubeRelativeHomologyIso, relativeSingularHomologyIsoOfIsIsoPair, relativeSingularHomologyIsoOfHomologyIso_hom,
    cubeBoundaryExcisionMap, cubeExcisionMap, bottomFaceRelativeHomologyMapPunctured, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp,
    relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k
  all_goals rfl

lemma relativeSingularHomologyMapOfSubset_comp_bottomFace (k : ℕ) :
    relativeSingularHomologyMapOfSubset C R (cubeTopCat m) (boundary_subset_puncturedCube m) k ≫ bottomFaceRelativeHomologyMapPunctured m C R k =
      bottomFaceRelativeHomologyMap m C R k ≫ relativeSingularHomologyMapOfSubset C R (cubeBoundaryTopCat m) (topAndSideFaces_subset_puncturedCubeBoundary m) k := by
  rw [relativeSingularHomologyMapOfSubset, relativeSingularHomologyMapOfSubset, bottomFaceRelativeHomologyMapPunctured, bottomFaceRelativeHomologyMap, relativeSingularHomologyMapOfMapsTo,
    relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k
  all_goals rfl

lemma localizationIso_hom_comp_openCubeRelativeHomologyIso_hom (k : ℕ) :
    (cubeRelativeHomologyLocalizationIso m C R k).hom ≫ (openCubeRelativeHomologyIso m C R k).hom =
      bottomFaceRelativeHomologyMap m C R k ≫ (cubeBoundaryRelativeHomologyLocalizationIso m C R k).hom := by
  haveI := isIso_cubeBoundaryExcisionMap m C R k
  rw [← cancel_mono (cubeBoundaryExcisionMap m C R k), Category.assoc, Category.assoc,
    openCubeRelativeHomologyIso_hom_comp_excisionMap]
  have h₂ : (cubeBoundaryRelativeHomologyLocalizationIso m C R k).hom ≫ cubeBoundaryExcisionMap m C R k =
      relativeSingularHomologyMapOfSubset C R (cubeBoundaryTopCat m) (topAndSideFaces_subset_puncturedCubeBoundary m) k :=
    relativeSingularHomologyLocalizationIso_hom_comp_excision C R (cubeBoundaryTopCat m) (isClosed_topAndSideFaces m) (isOpen_puncturedCubeBoundary m)
      (topAndSideFaces_subset_puncturedCubeBoundary m) (isIso_singularHomologyMap_topAndSideFaces_punctured m C R) k
  have h₁ : (cubeRelativeHomologyLocalizationIso m C R k).hom ≫ cubeExcisionMap m C R k =
      relativeSingularHomologyMapOfSubset C R (cubeTopCat m) (boundary_subset_puncturedCube m) k :=
    relativeSingularHomologyLocalizationIso_hom_comp_excision C R (cubeTopCat m) (isClosed_cube_boundary m) (isOpen_puncturedCube m)
      (boundary_subset_puncturedCube m) (isIso_singularHomologyMap_boundary_subset_puncturedCube m C R) k
  rw [h₂, reassoc_of% h₁, relativeSingularHomologyMapOfSubset_comp_bottomFace]

theorem isIso_bottomFaceRelativeHomologyMap (k : ℕ) : IsIso (bottomFaceRelativeHomologyMap m C R k) := by
  have h : bottomFaceRelativeHomologyMap m C R k = (cubeRelativeHomologyLocalizationIso m C R k).hom ≫ (openCubeRelativeHomologyIso m C R k).hom ≫
      (cubeBoundaryRelativeHomologyLocalizationIso m C R k).inv := by
    rw [← Category.assoc, localizationIso_hom_comp_openCubeRelativeHomologyIso_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [h]
  infer_instance

def bottomFaceRelativeHomologyIso (k : ℕ) : relativeSingularHomologyCube C R m k ≅ relativeSingularHomology C R (subspaceInclusion (cubeBoundaryTopCat m) (topAndSideFaces m)) k :=
  haveI := isIso_bottomFaceRelativeHomologyMap m C R k
  asIso (bottomFaceRelativeHomologyMap m C R k)

@[simp] lemma bottomFaceRelativeHomologyIso_hom (k : ℕ) : (bottomFaceRelativeHomologyIso m C R k).hom = bottomFaceRelativeHomologyMap m C R k := rfl

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)
  (Y : TopCat.{0}) (A : Set Y) [ContractibleSpace ↥A]

lemma mono_singularHomologyMap_subspaceInclusion_zero : Mono (singularHomologyMap C R (subspaceInclusion Y A) 0) := by
  haveI : Mono (homologyZeroAugmentation C R (TopCat.of ↥A)) := by
    rw [← homologyZeroIsoOfPathConnected_hom]; infer_instance
  exact mono_of_mono_fac (singularHomologyMap_homologyZeroAugmentation C R (subspaceInclusion Y A))

lemma mono_toRelativeSingularHomology_of_contractible {k : ℕ} (hk : k ≠ 0) : Mono (toRelativeSingularHomology C R (subspaceInclusion Y A) k) :=
  (exact_singularHomologyMap_toRelativeSingularHomology C R (subspaceInclusion Y A) (subspaceInclusion_injective _ _) k).mono_g
    ((isZero_singularHomology_of_contractibleSpace C R (↥A) hk).eq_of_src _ _)

lemma epi_toRelativeSingularHomology_of_contractible (k : ℕ) : Epi (toRelativeSingularHomology C R (subspaceInclusion Y A) (k + 1)) := by
  refine (exact_toRelativeSingularHomology_pairConnectingHom C R (subspaceInclusion Y A) (subspaceInclusion_injective _ _) (k + 1) k rfl).epi_f ?_
  change pairConnectingHom C R (subspaceInclusion Y A) (subspaceInclusion_injective _ _) (k + 1) k rfl = 0
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · haveI := mono_singularHomologyMap_subspaceInclusion_zero C R Y A
    exact zero_of_comp_mono (singularHomologyMap C R (subspaceInclusion Y A) 0)
      ((pairShortComplex_shortExact C R _ (subspaceInclusion_injective _ _)).δ_comp 1 0 _)
  · exact (isZero_singularHomology_of_contractibleSpace C R (↥A) (Nat.pos_iff_ne_zero.mp hk)).eq_of_tgt _ _

lemma isIso_toRelativeSingularHomology_of_contractible (k : ℕ) (hk : 1 ≤ k) : IsIso (toRelativeSingularHomology C R (subspaceInclusion Y A) k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  haveI := mono_toRelativeSingularHomology_of_contractible C R Y A (Nat.succ_ne_zero j)
  haveI := epi_toRelativeSingularHomology_of_contractible C R Y A j
  exact isIso_of_mono_of_epi _

def singularHomologyIsoRelativeOfContractible (k : ℕ) (hk : 1 ≤ k) : singularHomology C R Y k ≅ relativeSingularHomology C R (subspaceInclusion Y A) k :=
  haveI := isIso_toRelativeSingularHomology_of_contractible C R Y A k hk
  asIso (toRelativeSingularHomology C R (subspaceInclusion Y A) k)

@[simp] lemma singularHomologyIsoRelativeOfContractible_hom (k : ℕ) (hk : 1 ≤ k) :
    (singularHomologyIsoRelativeOfContractible C R Y A k hk).hom = toRelativeSingularHomology C R (subspaceInclusion Y A) k := rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
