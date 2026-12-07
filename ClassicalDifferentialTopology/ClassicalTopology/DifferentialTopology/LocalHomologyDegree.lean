import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.DiskRelativeHomology
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CylinderProjectionHomology
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CoordinateNegationHomology
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CubeBoundaryLocalization

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Set Metric Topology
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C) (n : ℕ)

abbrev puncturedSpace : Set (EuclideanSpace ℝ (Fin n)) := {0}ᶜ

abbrev puncturedInclusion : TopCat.of ↥(puncturedSpace n) ⟶ TopCat.of (EuclideanSpace ℝ (Fin n)) :=
  subspaceInclusion (TopCat.of (EuclideanSpace ℝ (Fin n))) (puncturedSpace n)

abbrev localHomology (k : ℕ) : C := relativeSingularHomology C R (puncturedInclusion n) k

def diskInclusion : C(disk n, EuclideanSpace ℝ (Fin n)) := ⟨Subtype.val, continuous_subtype_val⟩

lemma diskInclusion_mapsTo : MapsTo (diskInclusion n) (diskBoundary n) (puncturedSpace n) := fun x hx h0 => by
  have : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := hx
  rw [show (x : EuclideanSpace ℝ (Fin n)) = 0 from h0, norm_zero] at this
  exact zero_ne_one this

abbrev diskToLocalHomology (k : ℕ) : relativeSingularHomologyDisk C R n k ⟶ localHomology C R n k :=
  relativeSingularHomologyMapOfMapsTo C R (diskInclusion n) (diskInclusion_mapsTo n) k

def puncturedRadialRetraction : C(↥(puncturedSpace n), ↥(diskBoundary n)) where
  toFun v := ⟨⟨‖(v : EuclideanSpace ℝ (Fin n))‖⁻¹ • (v : EuclideanSpace ℝ (Fin n)), by
      rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 v.2)]⟩, by
      show ‖‖(v : EuclideanSpace ℝ (Fin n))‖⁻¹ • (v : EuclideanSpace ℝ (Fin n))‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 v.2)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact ((continuous_subtype_val.norm).inv₀ fun v => norm_ne_zero_iff.2 v.2).smul continuous_subtype_val

def diskBoundaryHomotopyEquivPunctured : ContinuousMap.HomotopyEquiv ↥(diskBoundary n) ↥(puncturedSpace n) where
  toFun := ⟨fun x => ⟨(x : disk n).1, diskInclusion_mapsTo n x.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  invFun := puncturedRadialRetraction n
  left_inv := by
    refine ⟨ContinuousMap.Homotopy.refl _ |>.cast ?_ rfl⟩
    ext x : 3
    have hx : ‖((x : disk n) : EuclideanSpace ℝ (Fin n))‖ = 1 := x.2
    simp [puncturedRadialRetraction, hx]
  right_inv := by
    refine ⟨{ toFun := fun q => ⟨((1 - (q.1 : ℝ)) * ‖(q.2 : EuclideanSpace ℝ (Fin n))‖⁻¹ + q.1) • (q.2 : EuclideanSpace ℝ (Fin n)), ?_⟩
              continuous_toFun := ?_
              map_zero_left := fun v => ?_
              map_one_left := fun v => ?_ }⟩
    · have hv : (q.2 : EuclideanSpace ℝ (Fin n)) ≠ 0 := q.2.2
      have hpos : 0 < (1 - (q.1 : ℝ)) * ‖(q.2 : EuclideanSpace ℝ (Fin n))‖⁻¹ + q.1 := by
        rcases eq_or_lt_of_le (unitInterval.le_one q.1) with h1 | h1
        · rw [h1]; norm_num
        · have : 0 < (1 - (q.1 : ℝ)) * ‖(q.2 : EuclideanSpace ℝ (Fin n))‖⁻¹ :=
            mul_pos (by linarith) (inv_pos.2 (norm_pos_iff.2 hv))
          linarith [unitInterval.nonneg q.1]
      show _ ∈ puncturedSpace n
      rw [mem_compl_singleton_iff, smul_ne_zero_iff]; exact ⟨hpos.ne', hv⟩
    · refine Continuous.subtype_mk ?_ _
      exact ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_subtype_val.comp continuous_snd).norm.inv₀ fun q => norm_ne_zero_iff.2 q.2.2)).add
        (continuous_subtype_val.comp continuous_fst)).smul (continuous_subtype_val.comp continuous_snd))
    · ext : 1; simp [puncturedRadialRetraction]
    · ext : 1; simp

lemma norm_smul_le_one {n : ℕ} (t : unitInterval) (v : disk n) : ‖(t : ℝ) • (v : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := by
  have h := v.2; rw [mem_closedBall, dist_zero_right] at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg t)]
  exact (mul_le_mul (unitInterval.le_one t) h (norm_nonneg _) zero_le_one).trans (by simp)

lemma smul_mem_closedBall {n : ℕ} (q : unitInterval × disk n) :
    (q.1 : ℝ) • (q.2 : EuclideanSpace ℝ (Fin n)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [mem_closedBall, dist_zero_right]; exact norm_smul_le_one q.1 q.2

def diskRadialContraction : C(unitInterval × disk n, disk n) :=
  ⟨fun q => ⟨(q.1 : ℝ) • (q.2 : EuclideanSpace ℝ (Fin n)), smul_mem_closedBall q⟩,
    ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk smul_mem_closedBall⟩

def diskHomotopyEquivRealSpace : ContinuousMap.HomotopyEquiv (disk n) (EuclideanSpace ℝ (Fin n)) where
  toFun := diskInclusion n
  invFun := ContinuousMap.const _ ⟨0, by simp⟩
  left_inv :=
    ⟨{ toFun := diskRadialContraction n
       continuous_toFun := (diskRadialContraction n).continuous
       map_zero_left := fun v => by ext : 1; simp [diskRadialContraction]
       map_one_left := fun v => by ext : 1; simp [diskRadialContraction] }⟩
  right_inv := by
    refine ⟨{ toFun := fun q => (q.1 : ℝ) • q.2
              continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul continuous_snd
              map_zero_left := fun v => by simp [diskInclusion]
              map_one_left := fun v => by simp }⟩

theorem isIso_diskToLocalHomology (k : ℕ) : IsIso (diskToLocalHomology C R n k) := by
  refine isIso_relativeSingularHomologyMap C R _ _ _ _ _ (subspaceInclusion_injective _ _) (subspaceInclusion_injective _ _) (fun j => ?_) (fun j => ?_) k
  · exact (inferInstance : IsIso (singularHomologyIsoOfHomotopyEquiv C R (diskBoundaryHomotopyEquivPunctured n) j).hom)
  · exact (inferInstance : IsIso (singularHomologyIsoOfHomotopyEquiv C R (diskHomotopyEquivRealSpace n) j).hom)

def relativeHomologyDiskIsoLocalHomology (k : ℕ) : relativeSingularHomologyDisk C R n k ≅ localHomology C R n k :=
  haveI := isIso_diskToLocalHomology C R n k
  asIso (diskToLocalHomology C R n k)

def localHomologyTopIso : localHomology C R n n ≅ R := (relativeHomologyDiskIsoLocalHomology C R n n).symm ≪≫ relativeTopHomologyDiskIso C R n

section

open Matrix

variable {n}

def matrixContinuousMap (M : Matrix (Fin n) (Fin n) ℝ) : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) :=
  ⟨Matrix.toLpLin 2 2 M, LinearMap.continuous_of_finiteDimensional _⟩

@[simp] lemma matrixContinuousMap_apply (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matrixContinuousMap M v = Matrix.toLpLin 2 2 M v := rfl

lemma matrixContinuousMap_one : matrixContinuousMap (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousMap.id _ := by
  ext v : 1; simp [matrixContinuousMap]

lemma matrixContinuousMap_mul (A B : Matrix (Fin n) (Fin n) ℝ) : matrixContinuousMap (A * B) = (matrixContinuousMap A).comp (matrixContinuousMap B) := by
  ext v : 1
  simp only [matrixContinuousMap_apply, ContinuousMap.comp_apply, Matrix.toLpLin_mul (q := 2), LinearMap.comp_apply]

lemma matrixContinuousMap_mapsTo_puncturedSpace {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) : MapsTo (matrixContinuousMap M) (puncturedSpace n) (puncturedSpace n) := by
  intro v hv h0
  apply hv
  have h1 : M *ᵥ (WithLp.ofLp v) = 0 := by
    have := congrArg WithLp.ofLp h0
    simpa [Matrix.toLpLin_apply] using this
  have hinj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 (isUnit_iff_isUnit_det _ |>.2 hM.isUnit)
  have : WithLp.ofLp v = 0 := hinj (by rw [h1, Matrix.mulVec_zero])
  exact (WithLp.ofLp_eq_zero 2).1 this

def localHomologyMapOfMatrix {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) (k : ℕ) : localHomology C R n k ⟶ localHomology C R n k :=
  relativeSingularHomologyMapOfMapsTo C R (matrixContinuousMap M) (matrixContinuousMap_mapsTo_puncturedSpace hM) k

end

section

open Matrix

variable {n}

lemma localHomologyMapOfMatrix_congr {M N : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) (hN : N.det ≠ 0) (h : M = N) (k : ℕ) :
    localHomologyMapOfMatrix C R hM k = localHomologyMapOfMatrix C R hN k := by subst h; rfl

lemma localHomologyMapOfMatrix_one (k : ℕ) : localHomologyMapOfMatrix C R (M := (1 : Matrix (Fin n) (Fin n) ℝ)) (by simp) k = 𝟙 _ := by
  rw [localHomologyMapOfMatrix, relativeSingularHomologyMapOfMapsTo_congr C R matrixContinuousMap_one _ (mapsTo_id _) k,
    relativeSingularHomologyMapOfMapsTo_id]

lemma localHomologyMapOfMatrix_mul {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) (k : ℕ) :
    localHomologyMapOfMatrix C R (M := A * B) (by rw [det_mul]; exact mul_ne_zero hA hB) k = localHomologyMapOfMatrix C R hB k ≫ localHomologyMapOfMatrix C R hA k := by
  rw [localHomologyMapOfMatrix, relativeSingularHomologyMapOfMapsTo_congr C R (matrixContinuousMap_mul A B) _ ((matrixContinuousMap_mapsTo_puncturedSpace hA).comp (matrixContinuousMap_mapsTo_puncturedSpace hB)) k,
    relativeSingularHomologyMapOfMapsTo_comp]
  rfl

theorem localHomologyMapOfMatrix_eq_of_path (γ : C(unitInterval, Matrix (Fin n) (Fin n) ℝ)) (hγ : ∀ t, (γ t).det ≠ 0) (k : ℕ) :
    localHomologyMapOfMatrix C R (hγ 0) k = localHomologyMapOfMatrix C R (hγ 1) k := by
  refine relativeSingularHomologyMapOfMapsTo_eq_of_homotopy C R _ _ _ _
    { toFun := fun q => matrixContinuousMap (γ q.1) q.2
      continuous_toFun := ?_
      map_zero_left := fun v => rfl
      map_one_left := fun v => rfl } (fun t v hv => matrixContinuousMap_mapsTo_puncturedSpace (hγ t) hv) k
  have h1 : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin n) => WithLp.ofLp q.2 :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp continuous_snd
  have h2 : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin n) => (γ q.1) *ᵥ WithLp.ofLp q.2 :=
    (γ.continuous.comp continuous_fst).matrix_mulVec h1
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp h2

theorem localHomologyMapOfMatrix_transvection (t : TransvectionStruct (Fin n) ℝ) (k : ℕ) :
    localHomologyMapOfMatrix C R (M := t.toMatrix) (by rw [t.det]; exact one_ne_zero) k = 𝟙 _ := by
  let τ : unitInterval → TransvectionStruct (Fin n) ℝ := fun s => ⟨t.i, t.j, t.hij, (s : ℝ) * t.c⟩
  let γ : C(unitInterval, Matrix (Fin n) (Fin n) ℝ) :=
    ⟨fun s => (τ s).toMatrix, by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      simp only [τ, TransvectionStruct.toMatrix, transvection, Matrix.add_apply, Matrix.single_apply]
      split_ifs <;> fun_prop⟩
  have hγ : ∀ s, (γ s).det ≠ 0 := fun s => by
    show (τ s).toMatrix.det ≠ 0
    rw [TransvectionStruct.det]; exact one_ne_zero
  have h0 : γ 0 = 1 := by
    show (τ 0).toMatrix = 1
    simp only [τ, TransvectionStruct.toMatrix, Set.Icc.coe_zero, zero_mul, transvection_zero]
  have h1 : γ 1 = t.toMatrix := by
    show (τ 1).toMatrix = t.toMatrix
    simp only [τ, TransvectionStruct.toMatrix, Set.Icc.coe_one, one_mul]
  rw [localHomologyMapOfMatrix_congr C R _ (hγ 1) h1.symm, ← localHomologyMapOfMatrix_eq_of_path C R γ hγ, localHomologyMapOfMatrix_congr C R (hγ 0) _ h0, localHomologyMapOfMatrix_one]
  simp

def signDiagonal (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => if d i < 0 then -1 else 1

lemma det_signDiagonal_ne_zero (d : Fin n → ℝ) : (signDiagonal d).det ≠ 0 := by
  rw [signDiagonal, det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> norm_num

theorem localHomologyMapOfMatrix_diagonal_eq_signDiagonal (d : Fin n → ℝ) (hd : (diagonal d).det ≠ 0) (k : ℕ) :
    localHomologyMapOfMatrix C R hd k = localHomologyMapOfMatrix C R (det_signDiagonal_ne_zero d) k := by
  have hdi : ∀ i, d i ≠ 0 := fun i h => hd (by rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) h)
  let γ : C(unitInterval, Matrix (Fin n) (Fin n) ℝ) :=
    ⟨fun s => diagonal fun i => (1 - (s : ℝ)) * d i + s * (if d i < 0 then -1 else 1), by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      simp only [diagonal_apply]
      split_ifs <;> fun_prop⟩
  have hγ : ∀ s, (γ s).det ≠ 0 := fun s => by
    show (diagonal fun i => (1 - (s : ℝ)) * d i + s * (if d i < 0 then -1 else 1)).det ≠ 0
    rw [det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    have hs0 := unitInterval.nonneg s; have hs1 := unitInterval.le_one s
    rcases lt_or_gt_of_ne (hdi i) with h | h
    · rw [if_pos h]; intro h0
      rcases hs0.eq_or_lt with hs | hs
      · rw [← hs] at h0; simp at h0; exact hdi i h0
      · have : (1 - (s : ℝ)) * d i ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨by linarith, h.le⟩)
        linarith
    · rw [if_neg (not_lt.2 h.le)]; intro h0
      rcases hs0.eq_or_lt with hs | hs
      · rw [← hs] at h0; simp at h0; exact hdi i h0
      · have : 0 ≤ (1 - (s : ℝ)) * d i := mul_nonneg (by linarith) h.le
        linarith
  have h0 : γ 0 = diagonal d := by ext a b; simp [γ, diagonal_apply]
  have h1 : γ 1 = signDiagonal d := by ext a b; simp [γ, signDiagonal, diagonal_apply]
  rw [localHomologyMapOfMatrix_congr C R hd (hγ 0) h0.symm, localHomologyMapOfMatrix_eq_of_path C R γ hγ, localHomologyMapOfMatrix_congr C R (hγ 1) _ h1]

end

section

open Matrix ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
open scoped unitInterval Topology

variable {n}

def sphereRadialRetraction (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : C(↥({0}ᶜ : Set E), ↥(sphere (0 : E) 1)) where
  toFun v := ⟨‖(v : E)‖⁻¹ • (v : E), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 v.2)]⟩
  continuous_toFun :=
    (((continuous_subtype_val.norm).inv₀ fun v => norm_ne_zero_iff.2 v.2).smul continuous_subtype_val).subtype_mk _

lemma sphere_subset_compl_zero (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    sphere (0 : E) 1 ⊆ ({0}ᶜ : Set E) :=
  fun v hv h0 => by rw [mem_sphere_zero_iff_norm, show v = 0 from h0, norm_zero] at hv; exact zero_ne_one hv

lemma normalizeHomotopy_coeff_pos {E : Type} [NormedAddCommGroup E] (q : I × ↥({0}ᶜ : Set E)) :
    0 < (1 - (q.1 : ℝ)) * ‖(q.2 : E)‖⁻¹ + q.1 := by
  have hv : (q.2 : E) ≠ 0 := q.2.2
  rcases eq_or_lt_of_le (unitInterval.le_one q.1) with h1 | h1
  · rw [h1]; norm_num
  · have : 0 < (1 - (q.1 : ℝ)) * ‖(q.2 : E)‖⁻¹ := mul_pos (by linarith) (inv_pos.2 (norm_pos_iff.2 hv))
    linarith [unitInterval.nonneg q.1]

lemma normalizeHomotopy_mem_compl_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : I × ↥({0}ᶜ : Set E)) :
    ((1 - (q.1 : ℝ)) * ‖(q.2 : E)‖⁻¹ + q.1) • (q.2 : E) ∈ ({0}ᶜ : Set E) := by
  rw [mem_compl_singleton_iff, smul_ne_zero_iff]; exact ⟨(normalizeHomotopy_coeff_pos q).ne', q.2.2⟩

def sphereHomotopyEquivComplZero (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousMap.HomotopyEquiv ↥(sphere (0 : E) 1) ↥({0}ᶜ : Set E) where
  toFun := ⟨Set.inclusion (sphere_subset_compl_zero E), continuous_inclusion _⟩
  invFun := sphereRadialRetraction E
  left_inv := by
    refine ⟨ContinuousMap.Homotopy.refl _ |>.cast ?_ rfl⟩
    ext x : 2
    have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    simp [sphereRadialRetraction, hx]
  right_inv :=
    ⟨{ toFun := fun q => ⟨((1 - (q.1 : ℝ)) * ‖(q.2 : E)‖⁻¹ + q.1) • (q.2 : E), normalizeHomotopy_mem_compl_zero q⟩
       continuous_toFun := ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
         ((continuous_subtype_val.comp continuous_snd).norm.inv₀ fun q => norm_ne_zero_iff.2 q.2.2)).add
         (continuous_subtype_val.comp continuous_fst)).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk normalizeHomotopy_mem_compl_zero
       map_zero_left := fun v => by ext : 1; simp [sphereRadialRetraction]
       map_one_left := fun v => by ext : 1; simp }⟩

def cubeToRealSpace : C(I^ Fin n, EuclideanSpace ℝ (Fin n)) :=
  ⟨fun y => WithLp.toLp 2 (cubeHomeomorphClosedBall n y : Fin n → ℝ),
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
      (continuous_subtype_val.comp (cubeHomeomorphClosedBall n).continuous)⟩

lemma cubeToRealSpace_apply (y : I^ Fin n) :
    cubeToRealSpace y = WithLp.toLp 2 (cubeHomeomorphClosedBall n y : Fin n → ℝ) := rfl

lemma cubeToRealSpace_mapsTo : MapsTo (cubeToRealSpace (n := n)) (Cube.boundary (Fin n)) (puncturedSpace n) := by
  intro y hy h0
  have h1 : ‖(cubeHomeomorphClosedBall n y : Fin n → ℝ)‖ = 1 := (norm_cubeHomeomorphClosedBall_eq_one_iff n y).2 hy
  have : (cubeHomeomorphClosedBall n y : Fin n → ℝ) = 0 := by
    have := congrArg WithLp.ofLp h0; simpa [cubeToRealSpace] using this
  rw [this, norm_zero] at h1; exact zero_ne_one h1

theorem isIso_relativeSingularHomologyMap_cubeToRealSpace (k : ℕ) :
    IsIso (relativeSingularHomologyMapOfMapsTo C R (cubeToRealSpace (n := n)) cubeToRealSpace_mapsTo k) := by
  refine isIso_relativeSingularHomologyMap C R _ _ _ _ _ (subspaceInclusion_injective _ _) (subspaceInclusion_injective _ _) (fun j => ?_) (fun j => ?_) k
  · let e₁ : ↥(Cube.boundary (Fin n)) ≃ₜ ↥(sphere (0 : Fin n → ℝ) 1) :=
      { toFun := fun y => ⟨cubeHomeomorphClosedBall n y.1,
          mem_sphere_zero_iff_norm.2 ((norm_cubeHomeomorphClosedBall_eq_one_iff n y.1).2 y.2)⟩
        invFun := fun x => ⟨(cubeHomeomorphClosedBall n).symm ⟨x.1, sphere_subset_closedBall x.2⟩,
          (norm_cubeHomeomorphClosedBall_eq_one_iff n _).1
            (by rw [Homeomorph.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 x.2)⟩
        left_inv := fun y => by ext : 1; simp
        right_inv := fun x => by ext : 1; simp
        continuous_toFun := (continuous_subtype_val.comp
          ((cubeHomeomorphClosedBall n).continuous.comp continuous_subtype_val)).subtype_mk _
        continuous_invFun := ((cubeHomeomorphClosedBall n).symm.continuous.comp
          (continuous_subtype_val.subtype_mk fun x => sphere_subset_closedBall x.2)).subtype_mk _ }
    let e₃ : ↥({0}ᶜ : Set (Fin n → ℝ)) ≃ₜ ↥(puncturedSpace n) :=
      { toFun := fun v => ⟨WithLp.toLp 2 v.1, fun h => v.2 (by have := congrArg WithLp.ofLp h; simpa using this)⟩
        invFun := fun w => ⟨WithLp.ofLp w.1, fun h => w.2 (by have := congrArg (WithLp.toLp 2) h; simpa using this)⟩
        left_inv := fun v => rfl
        right_inv := fun w => rfl
        continuous_toFun := ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp continuous_subtype_val).subtype_mk _ }
    have hfac : restrictMapsToHom (cubeToRealSpace (n := n)) cubeToRealSpace_mapsTo =
        TopCat.ofHom (e₁ : C(_, _)) ≫ TopCat.ofHom (sphereHomotopyEquivComplZero (Fin n → ℝ)).toFun ≫ TopCat.ofHom (e₃ : C(_, _)) := by
      apply TopCat.ext; intro y; rfl
    show IsIso (singularHomologyMap C R (restrictMapsToHom (cubeToRealSpace (n := n)) cubeToRealSpace_mapsTo) j)
    rw [hfac, singularHomologyMap_comp, singularHomologyMap_comp, ← singularHomologyIsoOfHomeomorph_hom, ← singularHomologyIsoOfHomeomorph_hom, ← singularHomologyIsoOfHomotopyEquiv_hom]
    infer_instance
  · exact isIso_singularHomologyMap_of_contractibleSpace C R _ j

lemma matrixContinuousMap_signDiagonal_cubeToRealSpace (d : Fin n → ℝ) (y : I^ Fin n) :
    matrixContinuousMap (signDiagonal d) (cubeToRealSpace y) = cubeToRealSpace (cubeReflectionOfFinset n (Finset.univ.filter fun i => d i < 0) y) := by
  rw [cubeToRealSpace_apply, cubeToRealSpace_apply, matrixContinuousMap_apply, Matrix.toLpLin_toLp, cubeHomeomorphClosedBall_cubeReflectionOfFinset]
  congr 1
  funext j
  simp only [Matrix.toLin'_apply, signDiagonal, mulVec_diagonal, negCoordsOn_apply, Finset.mem_filter, Finset.mem_univ,
    true_and]
  split_ifs <;> ring

theorem localHomologyMapOfMatrix_signDiagonal (d : Fin n → ℝ) :
    localHomologyMapOfMatrix C R (det_signDiagonal_ne_zero d) n = ((-1 : ℤ) ^ (Finset.univ.filter fun i => d i < 0).card) • 𝟙 _ := by
  set s := Finset.univ.filter fun i => d i < 0
  have := isIso_relativeSingularHomologyMap_cubeToRealSpace C R (n := n) n
  have hnat : relativeSingularHomologyMapOfMapsTo C R (cubeToRealSpace (n := n)) cubeToRealSpace_mapsTo n ≫ localHomologyMapOfMatrix C R (det_signDiagonal_ne_zero d) n =
      relativeSingularHomologyMapOfMapsTo C R (cubeReflectionOfFinset n s) (mapsTo_cubeReflectionOfFinset_boundary n s) n ≫
        relativeSingularHomologyMapOfMapsTo C R (cubeToRealSpace (n := n)) cubeToRealSpace_mapsTo n := by
    rw [localHomologyMapOfMatrix, ← relativeSingularHomologyMapOfMapsTo_comp, ← relativeSingularHomologyMapOfMapsTo_comp]
    exact relativeSingularHomologyMapOfMapsTo_congr C R (by ext y : 1; exact matrixContinuousMap_signDiagonal_cubeToRealSpace d y) _ _ n
  rw [relativeSingularHomologyMapOfMapsTo_cubeReflectionOfFinset, Preadditive.zsmul_comp, Category.id_comp] at hnat
  rw [← cancel_epi (relativeSingularHomologyMapOfMapsTo C R (cubeToRealSpace (n := n)) cubeToRealSpace_mapsTo n), hnat, Preadditive.comp_zsmul,
    Category.comp_id]

end

section

open Matrix ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

variable {n}

def signDet (M : Matrix (Fin n) (Fin n) ℝ) : ℤ := (SignType.sign M.det : ℤ)

lemma signDet_mul (A B : Matrix (Fin n) (Fin n) ℝ) : signDet (A * B) = signDet A * signDet B := by
  simp [signDet, det_mul, sign_mul]

lemma signDet_of_pos {M : Matrix (Fin n) (Fin n) ℝ} (h : 0 < M.det) : signDet M = 1 := by simp [signDet, sign_pos h]

lemma sign_prod_eq_neg_one_pow_card (s : Finset (Fin n)) (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (SignType.sign (∏ i ∈ s, d i) : ℤ) = (-1 : ℤ) ^ (s.filter fun i => d i < 0).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, sign_mul, SignType.coe_mul, ih, Finset.filter_insert]
    rcases lt_or_gt_of_ne (hd j) with h | h
    · rw [sign_neg h, if_pos h, Finset.card_insert_of_notMem (fun hm => hj (Finset.mem_filter.1 hm).1), pow_succ]
      simp
    · rw [sign_pos h, if_neg (not_lt.2 h.le)]; simp

lemma signDet_diagonal (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    signDet (diagonal d) = (-1 : ℤ) ^ (Finset.univ.filter fun i => d i < 0).card := by
  rw [signDet, det_diagonal]; exact sign_prod_eq_neg_one_pow_card _ d hd

theorem localHomologyMapOfMatrix_eq_signDet_smul {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) : localHomologyMapOfMatrix C R hM n = signDet M • 𝟙 _ := by
  have key : ∀ N : Matrix (Fin n) (Fin n) ℝ, N.det ≠ 0 → ∀ hN : N.det ≠ 0, localHomologyMapOfMatrix C R hN n = signDet N • 𝟙 _ := by
    intro N hN0
    refine diagonal_transvection_induction_of_det_ne_zero
      (fun N => ∀ hN : N.det ≠ 0, localHomologyMapOfMatrix C R hN n = signDet N • 𝟙 _) N hN0 ?_ ?_ ?_
    · intro d hd hd'
      have hdi : ∀ i, d i ≠ 0 := fun i h =>
        hd (by rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) h)
      rw [localHomologyMapOfMatrix_diagonal_eq_signDiagonal, localHomologyMapOfMatrix_signDiagonal, signDet_diagonal d hdi]
    · intro t ht
      rw [localHomologyMapOfMatrix_congr C R ht (by rw [t.det]; exact one_ne_zero) rfl, localHomologyMapOfMatrix_transvection,
        signDet_of_pos (by rw [t.det]; exact one_pos), one_smul]
    · intro A B hA hB ihA ihB hAB
      rw [localHomologyMapOfMatrix_congr C R hAB (by rw [det_mul]; exact mul_ne_zero hA hB) rfl, localHomologyMapOfMatrix_mul C R hA hB, ihA hA, ihB hB,
        signDet_mul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.comp_id, smul_smul, mul_comm]
  exact key M hM hM

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology
