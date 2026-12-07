import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SphereHomologyVanishing

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits ContinuousMap Set

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

lemma epi_toRelativeSingularHomology_zero {A X : TopCat.{0}} (i : A ⟶ X) : Epi (toRelativeSingularHomology C R i 0) :=
  HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (by simp [ComplexShape.down_Rel])

lemma epi_homologyZeroAugmentation (A : TopCat.{0}) [Nonempty A] : Epi (homologyZeroAugmentation C R A) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  haveI : IsSplitEpi (codiagonal C R (ZerothHomotopy A)) :=
    IsSplitEpi.mk' ⟨Sigma.ι (fun _ => R) (Quotient.mk (pathSetoid A) a), Sigma.ι_desc _ _⟩
  rw [← homologyZeroIsoCoprodPathComponents_hom_codiagonal]
  exact epi_comp _ _

lemma epi_singularHomologyMap_zero {A X : TopCat.{0}} [Nonempty A] [PathConnectedSpace X] (f : A ⟶ X) :
    Epi (singularHomologyMap C R f 0) := by
  have h : singularHomologyMap C R f 0 = homologyZeroAugmentation C R A ≫ (homologyZeroIsoOfPathConnected C R X).inv := by
    rw [Iso.eq_comp_inv, homologyZeroIsoOfPathConnected_hom, singularHomologyMap_homologyZeroAugmentation]
  haveI := epi_homologyZeroAugmentation C R A
  rw [h]
  exact epi_comp _ _

lemma singularHomologyMap_zero_eq_codiagonal {A X : TopCat.{0}} [PathConnectedSpace X] (f : A ⟶ X)
    (ε : ZerothHomotopy A ≃ Bool) :
    singularHomologyMap C R f 0 = ((homologyZeroIsoCoprodPathComponents C R A).hom ≫ (coprodIsoBiprodOfEquivBool C R ε).hom) ≫
      biprod.desc (𝟙 R) (𝟙 R) ≫ (homologyZeroIsoOfPathConnected C R X).inv := by
  rw [Category.assoc, coprodIsoBiprodOfEquivBool_hom_desc_assoc, ← Category.assoc,
    homologyZeroIsoCoprodPathComponents_hom_codiagonal, Iso.eq_comp_inv, homologyZeroIsoOfPathConnected_hom, singularHomologyMap_homologyZeroAugmentation]

def kernelHomologyMapZeroIsoOfTwoComponents {A X : TopCat.{0}} [PathConnectedSpace X] (f : A ⟶ X)
    (ε : ZerothHomotopy A ≃ Bool) : kernel (singularHomologyMap C R f 0) ≅ R :=
  kernelIsoOfEq (singularHomologyMap_zero_eq_codiagonal C R f ε) ≪≫ kernelIsIsoComp _ _ ≪≫ kernelCompMono _ _ ≪≫
    kernelCodiagonalIso R

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)
  (Y : Type) [TopologicalSpace Y] [ContractibleSpace Y] (A : Set Y)

abbrev pairInclusion : TopCat.of ↥A ⟶ TopCat.of Y := subspaceInclusion (TopCat.of Y) A

abbrev pairRelativeHomology (k : ℕ) : C := relativeSingularHomology C R (pairInclusion Y A) k

def pairRelativeHomologyIsoOfContractible (k : ℕ) : pairRelativeHomology C R Y A (k + 2) ≅ singularHomology C R (TopCat.of ↥A) (k + 1) :=
  pairConnectingIso C R (pairInclusion Y A) (subspaceInclusion_injective (TopCat.of Y) A) (k + 2) (k + 1) rfl
    (isZero_singularHomology_of_contractibleSpace C R Y (Nat.succ_ne_zero _))
    (isZero_singularHomology_of_contractibleSpace C R Y (Nat.succ_ne_zero _))

lemma mono_pairConnectingHom_one :
    Mono (pairConnectingHom C R (pairInclusion Y A) (subspaceInclusion_injective (TopCat.of Y) A) 1 0 rfl) :=
  (exact_toRelativeSingularHomology_pairConnectingHom C R (pairInclusion Y A) (subspaceInclusion_injective (TopCat.of Y) A) 1 0 rfl).mono_g
    ((isZero_singularHomology_of_contractibleSpace C R Y one_ne_zero).eq_of_src _ _)

def relativeSingularHomologyOneIsoKernel : pairRelativeHomology C R Y A 1 ≅ kernel (singularHomologyMap C R (pairInclusion Y A) 0) :=
  haveI := mono_pairConnectingHom_one C R Y A
  IsLimit.conePointUniqueUpToIso
    (exact_pairConnectingHom_singularHomologyMap C R (pairInclusion Y A) (subspaceInclusion_injective (TopCat.of Y) A) 1 0 rfl).fIsKernel (limit.isLimit _)

lemma isZero_pairRelativeHomology_zero [Nonempty ↥A] : IsZero (pairRelativeHomology C R Y A 0) := by
  haveI := epi_toRelativeSingularHomology_zero C R (pairInclusion Y A)
  haveI : Epi (inclusionHomologyMap C R (pairInclusion Y A) 0) := epi_singularHomologyMap_zero C R (pairInclusion Y A)
  exact IsZero.of_epi_eq_zero (toRelativeSingularHomology C R (pairInclusion Y A) 0)
    (zero_of_epi_comp (inclusionHomologyMap C R (pairInclusion Y A) 0) (singularHomologyMap_toRelativeSingularHomology_eq_zero C R _ 0))

lemma isZero_pairRelativeHomology_one_of_pathConnectedSpace [PathConnectedSpace ↥A] : IsZero (pairRelativeHomology C R Y A 1) :=
  haveI := isIso_singularHomologyMap_zero C R (pairInclusion Y A)
  (isZero_kernel_of_mono (singularHomologyMap C R (pairInclusion Y A) 0)).of_iso (relativeSingularHomologyOneIsoKernel C R Y A)

def relativeSingularHomologyOneIsoOfTwoComponents (ε : ZerothHomotopy ↥A ≃ Bool) : pairRelativeHomology C R Y A 1 ≅ R :=
  relativeSingularHomologyOneIsoKernel C R Y A ≪≫ kernelHomologyMapZeroIsoOfTwoComponents C R (pairInclusion Y A) ε

end

section

abbrev disk (n : ℕ) : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

def diskBoundary (n : ℕ) : Set (disk n) := {x | ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1}

@[simp] lemma mem_diskBoundary {n : ℕ} {x : disk n} :
    x ∈ diskBoundary n ↔ ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := Iff.rfl

instance instContractibleSpaceDisk (n : ℕ) : ContractibleSpace (disk n) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩

def diskBoundaryHomeomorphUnitSphere (m : ℕ) : ↥(diskBoundary (m + 1)) ≃ₜ unitSphere m where
  toFun x := ⟨x.1.1, mem_sphere_zero_iff_norm.mpr x.2⟩
  invFun y := ⟨⟨y.1, mem_closedBall_zero_iff.mpr (norm_eq_of_mem_sphere y).le⟩,
    norm_eq_of_mem_sphere y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

instance instNonemptyDiskBoundary (m : ℕ) : Nonempty ↥(diskBoundary (m + 1)) :=
  ⟨(diskBoundaryHomeomorphUnitSphere m).symm (unitSphere.northPole m)⟩

instance instPathConnectedSpaceDiskBoundary (m : ℕ) : PathConnectedSpace ↥(diskBoundary (m + 2)) :=
  (diskBoundaryHomeomorphUnitSphere (m + 1)).symm.surjective.pathConnectedSpace
    (diskBoundaryHomeomorphUnitSphere (m + 1)).symm.continuous

def zerothHomotopyDiskBoundaryOneEquivBool : ZerothHomotopy ↥(diskBoundary 1) ≃ Bool :=
  (zerothHomotopyEquivOfHomotopyEquiv (diskBoundaryHomeomorphUnitSphere 0).toHomotopyEquiv).trans
    (zerothHomotopyEquivOfTotallyDisconnectedSpace.trans unitSphere.zeroEquivBool)

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

lemma isZero_singularHomology_disk (n : ℕ) {k : ℕ} (hk : k ≠ 0) : IsZero (singularHomology C R (TopCat.of (disk n)) k) :=
  isZero_singularHomology_of_contractibleSpace C R _ hk

def singularHomologyZeroDiskIso (n : ℕ) : singularHomology C R (TopCat.of (disk n)) 0 ≅ R := singularHomologyZeroIsoOfContractibleSpace C R _

def singularHomologyDiskBoundaryIso (m k : ℕ) :
    singularHomology C R (TopCat.of ↥(diskBoundary (m + 1))) k ≅ singularHomology C R (TopCat.of (unitSphere m)) k :=
  singularHomologyIsoOfHomeomorph C R (diskBoundaryHomeomorphUnitSphere m) k

abbrev relativeSingularHomologyDisk (n k : ℕ) : C := relativeSingularHomology C R (subspaceInclusion (TopCat.of (disk n)) (diskBoundary n)) k

def relativeSingularHomologyDiskIsoSphere (m k : ℕ) : relativeSingularHomologyDisk C R (m + 1) (k + 2) ≅ singularHomology C R (TopCat.of (unitSphere m)) (k + 1) :=
  pairRelativeHomologyIsoOfContractible C R (disk (m + 1)) (diskBoundary (m + 1)) k ≪≫ singularHomologyDiskBoundaryIso C R m (k + 1)

theorem isZero_relativeSingularHomologyDisk (n k : ℕ) (hn : 1 ≤ n) (hkn : k ≠ n) : IsZero (relativeSingularHomologyDisk C R n k) := by
  match n, k, hn, hkn with
  | m + 1, 0, _, _ => exact isZero_pairRelativeHomology_zero C R (disk (m + 1)) (diskBoundary (m + 1))
  | 0 + 1, 1, _, hkn => exact absurd rfl hkn
  | m + 2, 1, _, _ =>
    exact isZero_pairRelativeHomology_one_of_pathConnectedSpace C R (disk (m + 2)) (diskBoundary (m + 2))
  | m + 1, k + 2, _, hkn =>
    exact (isZero_singularHomology_sphere C R (n := m) (k := k + 1) (Nat.succ_ne_zero _)
      (by omega)).of_iso (relativeSingularHomologyDiskIsoSphere C R m k)

def relativeSingularHomologyDiskSelfIso (n : ℕ) (hn : 1 ≤ n) : relativeSingularHomologyDisk C R n n ≅ R :=
  match n, hn with
  | 0 + 1, _ =>
    relativeSingularHomologyOneIsoOfTwoComponents C R (disk (0 + 1)) (diskBoundary (0 + 1)) zerothHomotopyDiskBoundaryOneEquivBool
  | m + 2, _ =>
    relativeSingularHomologyDiskIsoSphere C R (m + 1) m ≪≫ singularHomologySphereSelfIso C R (m + 1) (Nat.succ_ne_zero _)

end

section

variable (F : Type*) [NormedAddCommGroup F]

abbrev openUnitBall : Type _ := Metric.ball (0 : F) 1

def puncturedBall : Set (openUnitBall F) := {x | (x : F) ≠ 0}

@[simp] lemma mem_puncturedBall {x : openUnitBall F} : x ∈ puncturedBall F ↔ (x : F) ≠ 0 := Iff.rfl

variable [NormedSpace ℝ F]

instance instContractibleSpaceOpenUnitBall : ContractibleSpace (openUnitBall F) :=
  (convex_ball (0 : F) 1).contractibleSpace ⟨0, Metric.mem_ball_self zero_lt_one⟩

def puncturedBallToSphere : C(↥(puncturedBall F), Metric.sphere (0 : F) 1) where
  toFun x := ⟨‖(x : F)‖⁻¹ • (x : F), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.smul ?_
      (continuous_subtype_val.comp continuous_subtype_val)) _
    exact (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
      fun x => norm_ne_zero_iff.mpr x.2

lemma half_smul_mem_ball (y : Metric.sphere (0 : F) 1) : (2⁻¹ : ℝ) • (y : F) ∈ Metric.ball (0 : F) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eq_of_mem_sphere y]
  norm_num

lemma half_smul_ne_zero (y : Metric.sphere (0 : F) 1) : (2⁻¹ : ℝ) • (y : F) ≠ 0 :=
  smul_ne_zero (by norm_num) (ne_zero_of_mem_unit_sphere y)

def sphereToPuncturedBall : C(Metric.sphere (0 : F) 1, ↥(puncturedBall F)) where
  toFun y := ⟨⟨(2⁻¹ : ℝ) • (y : F), half_smul_mem_ball F y⟩, half_smul_ne_zero F y⟩
  continuous_toFun := ((continuous_const.smul continuous_subtype_val).subtype_mk _).subtype_mk _

lemma puncturedBallToSphere_comp_sphereToPuncturedBall :
    (puncturedBallToSphere F).comp (sphereToPuncturedBall F) = ContinuousMap.id _ := by
  ext y : 1
  apply Subtype.ext
  change ‖(2⁻¹ : ℝ) • (y : F)‖⁻¹ • (2⁻¹ : ℝ) • (y : F) = y
  rw [norm_smul, norm_eq_of_mem_sphere y, mul_one, norm_inv, Real.norm_ofNat, inv_inv, smul_smul,
    mul_inv_cancel₀ (by norm_num), one_smul]

def puncturedBallRadialHomotopy :
    ((sphereToPuncturedBall F).comp (puncturedBallToSphere F)).Homotopy (ContinuousMap.id _) where
  toFun p := ⟨⟨((1 - (p.1 : ℝ)) * (2⁻¹ * ‖(p.2 : F)‖⁻¹) + p.1) • (p.2 : F), by
      have hx : (p.2 : F) ≠ 0 := p.2.2
      have hb : ‖(p.2 : F)‖ < 1 := by
        have := p.2.1.2; rwa [Metric.mem_ball, dist_zero_right] at this
      have hn : 0 < ‖(p.2 : F)‖ := norm_pos_iff.mpr hx
      have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (by positivity)) ht0),
        add_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hn.ne']
      have h₁ : (p.1 : ℝ) * ‖(p.2 : F)‖ ≤ (p.1 : ℝ) := mul_le_of_le_one_right ht0 hb.le
      have h₂ : (p.1 : ℝ) * ‖(p.2 : F)‖ ≤ ‖(p.2 : F)‖ := mul_le_of_le_one_left hn.le ht1
      nlinarith⟩, by
      have hx : (p.2 : F) ≠ 0 := p.2.2
      have ha : 0 < 2⁻¹ * ‖(p.2 : F)‖⁻¹ := by
        have := norm_pos_iff.mpr hx; positivity
      have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
      refine smul_ne_zero (ne_of_gt ?_) hx
      rcases ht0.eq_or_lt with h | h
      · rw [← h]; simpa using ha
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) ha.le) h⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.smul ?_
      ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd)) _) _
    refine Continuous.add (Continuous.mul ?_ (continuous_const.mul ?_))
      (continuous_subtype_val.comp continuous_fst)
    · exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    · exact ((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
        fun x => norm_ne_zero_iff.mpr x.2).comp continuous_snd
  map_zero_left x := by
    apply Subtype.ext; apply Subtype.ext
    change ((1 - 0) * (2⁻¹ * ‖(x : F)‖⁻¹) + 0) • (x : F) = (2⁻¹ : ℝ) • ‖(x : F)‖⁻¹ • (x : F)
    rw [sub_zero, one_mul, add_zero, smul_smul]
  map_one_left x := by
    apply Subtype.ext; apply Subtype.ext
    change ((1 - 1) * (2⁻¹ * ‖(x : F)‖⁻¹) + 1) • (x : F) = x
    rw [sub_self, zero_mul, zero_add, one_smul]

def puncturedBallHomotopyEquivSphere : ↥(puncturedBall F) ≃ₕ Metric.sphere (0 : F) 1 where
  toFun := puncturedBallToSphere F
  invFun := sphereToPuncturedBall F
  left_inv := ⟨puncturedBallRadialHomotopy F⟩
  right_inv := by rw [puncturedBallToSphere_comp_sphereToPuncturedBall]

end

section

lemma pathConnectedSpace_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) [PathConnectedSpace Y] : PathConnectedSpace X := by
  rw [pathConnectedSpace_iff_zerothHomotopy]
  haveI := uniqueZerothHomotopy (X := Y)
  exact ⟨⟨(zerothHomotopyEquivOfHomotopyEquiv e).symm default⟩,
    (zerothHomotopyEquivOfHomotopyEquiv e).injective.subsingleton⟩

abbrev standardOpenUnitBall (n : ℕ) : Type := openUnitBall (EuclideanSpace ℝ (Fin n))

abbrev puncturedOpenCell (n : ℕ) : Set (standardOpenUnitBall n) := puncturedBall (EuclideanSpace ℝ (Fin n))

def puncturedOpenCellHomotopyEquivUnitSphere (m : ℕ) : ↥(puncturedOpenCell (m + 1)) ≃ₕ unitSphere m :=
  puncturedBallHomotopyEquivSphere _

instance instNonemptyPuncturedOpenCell (m : ℕ) : Nonempty ↥(puncturedOpenCell (m + 1)) :=
  ⟨(puncturedOpenCellHomotopyEquivUnitSphere m).invFun (unitSphere.northPole m)⟩

instance instPathConnectedSpacePuncturedOpenCell (m : ℕ) : PathConnectedSpace ↥(puncturedOpenCell (m + 2)) :=
  pathConnectedSpace_of_homotopyEquiv (puncturedOpenCellHomotopyEquivUnitSphere (m + 1))

def zerothHomotopyPuncturedOpenCellOneEquivBool : ZerothHomotopy ↥(puncturedOpenCell 1) ≃ Bool :=
  (zerothHomotopyEquivOfHomotopyEquiv (puncturedOpenCellHomotopyEquivUnitSphere 0)).trans
    (zerothHomotopyEquivOfTotallyDisconnectedSpace.trans unitSphere.zeroEquivBool)

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

lemma isZero_singularHomology_openCell (n : ℕ) {k : ℕ} (hk : k ≠ 0) : IsZero (singularHomology C R (TopCat.of (standardOpenUnitBall n)) k) :=
  isZero_singularHomology_of_contractibleSpace C R _ hk

def singularHomologyZeroOpenCellIso (n : ℕ) : singularHomology C R (TopCat.of (standardOpenUnitBall n)) 0 ≅ R := singularHomologyZeroIsoOfContractibleSpace C R _

def singularHomologyPuncturedOpenCellIso (m k : ℕ) :
    singularHomology C R (TopCat.of ↥(puncturedOpenCell (m + 1))) k ≅ singularHomology C R (TopCat.of (unitSphere m)) k :=
  singularHomologyIsoOfHomotopyEquiv C R (puncturedOpenCellHomotopyEquivUnitSphere m) k

abbrev relativeSingularHomologyOpenBall (n k : ℕ) : C :=
  relativeSingularHomology C R (subspaceInclusion (TopCat.of (standardOpenUnitBall n)) (puncturedOpenCell n)) k

def relativeSingularHomologyOpenBallIsoSphere (m k : ℕ) :
    relativeSingularHomologyOpenBall C R (m + 1) (k + 2) ≅ singularHomology C R (TopCat.of (unitSphere m)) (k + 1) :=
  pairRelativeHomologyIsoOfContractible C R (standardOpenUnitBall (m + 1)) (puncturedOpenCell (m + 1)) k ≪≫ singularHomologyPuncturedOpenCellIso C R m (k + 1)

theorem isZero_relativeSingularHomologyOpenBall (n k : ℕ) (hn : 1 ≤ n) (hkn : k ≠ n) : IsZero (relativeSingularHomologyOpenBall C R n k) := by
  match n, k, hn, hkn with
  | m + 1, 0, _, _ => exact isZero_pairRelativeHomology_zero C R (standardOpenUnitBall (m + 1)) (puncturedOpenCell (m + 1))
  | 0 + 1, 1, _, hkn => exact absurd rfl hkn
  | m + 2, 1, _, _ =>
    exact isZero_pairRelativeHomology_one_of_pathConnectedSpace C R (standardOpenUnitBall (m + 2)) (puncturedOpenCell (m + 2))
  | m + 1, k + 2, _, hkn =>
    exact (isZero_singularHomology_sphere C R (n := m) (k := k + 1) (Nat.succ_ne_zero _)
      (by omega)).of_iso (relativeSingularHomologyOpenBallIsoSphere C R m k)

def relativeSingularHomologyOpenBallSelfIso (n : ℕ) (hn : 1 ≤ n) : relativeSingularHomologyOpenBall C R n n ≅ R :=
  match n, hn with
  | 0 + 1, _ =>
    relativeSingularHomologyOneIsoOfTwoComponents C R (standardOpenUnitBall (0 + 1)) (puncturedOpenCell (0 + 1)) zerothHomotopyPuncturedOpenCellOneEquivBool
  | m + 2, _ =>
    relativeSingularHomologyOpenBallIsoSphere C R (m + 1) m ≪≫ singularHomologySphereSelfIso C R (m + 1) (Nat.succ_ne_zero _)

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
