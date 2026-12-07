import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SingleCellAttachment
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CWComplexOfHomeomorph
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.HomotopyInvariance

open Set Metric Topology Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open RelCWComplex AdjunctionSpace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.unitSphere

section

variable {n : ℕ}

abbrev toPiLpTwo (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm y

@[simp] lemma toPiLpTwo_apply (y : Fin n → ℝ) (i : Fin n) : toPiLpTwo y i = y i := rfl

lemma toPiLpTwo_eq_zero_iff {y : Fin n → ℝ} : toPiLpTwo y = 0 ↔ y = 0 :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.map_eq_zero_iff (x := y)

def radialSupNormToL2 (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) := (‖y‖ / ‖toPiLpTwo y‖) • toPiLpTwo y

@[simp] lemma radialSupNormToL2_zero : radialSupNormToL2 (0 : Fin n → ℝ) = 0 := by simp [radialSupNormToL2]

lemma norm_radialSupNormToL2 (y : Fin n → ℝ) : ‖radialSupNormToL2 y‖ = ‖y‖ := by
  by_cases hy : y = 0
  · subst hy; simp
  · have h : ‖toPiLpTwo y‖ ≠ 0 := by rwa [norm_ne_zero_iff, Ne, toPiLpTwo_eq_zero_iff]
    rw [radialSupNormToL2, norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ h]

lemma continuous_radialSupNormToL2 : Continuous (radialSupNormToL2 (n := n)) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    rw [ContinuousAt, radialSupNormToL2_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_radialSupNormToL2]
    exact continuous_norm.tendsto' 0 0 norm_zero
  · have h : ‖toPiLpTwo y‖ ≠ 0 := by rwa [norm_ne_zero_iff, Ne, toPiLpTwo_eq_zero_iff]
    exact ((continuous_norm.continuousAt.div (continuous_norm.continuousAt.comp
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.continuousAt) h).smul
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.continuousAt)

def radialL2ToSupNorm (z : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  (‖z‖ / ‖EuclideanSpace.equiv (Fin n) ℝ z‖) • EuclideanSpace.equiv (Fin n) ℝ z

lemma norm_radialL2ToSupNorm (z : EuclideanSpace ℝ (Fin n)) : ‖radialL2ToSupNorm z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; simp [radialL2ToSupNorm]
  · have h : ‖EuclideanSpace.equiv (Fin n) ℝ z‖ ≠ 0 := by
      rwa [norm_ne_zero_iff, Ne, (EuclideanSpace.equiv (Fin n) ℝ).map_eq_zero_iff]
    rw [radialL2ToSupNorm, norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ h]

lemma radialSupNormToL2_radialL2ToSupNorm (z : EuclideanSpace ℝ (Fin n)) : radialSupNormToL2 (radialL2ToSupNorm z) = z := by
  by_cases hz : z = 0
  · subst hz; simp [radialL2ToSupNorm]
  · have h : ‖EuclideanSpace.equiv (Fin n) ℝ z‖ ≠ 0 := by
      rwa [norm_ne_zero_iff, Ne, (EuclideanSpace.equiv (Fin n) ℝ).map_eq_zero_iff]
    have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [radialSupNormToL2, norm_radialL2ToSupNorm]
    have : toPiLpTwo (radialL2ToSupNorm z) = (‖z‖ / ‖EuclideanSpace.equiv (Fin n) ℝ z‖) • z := by
      simp only [radialL2ToSupNorm, toPiLpTwo, map_smul, ContinuousLinearEquiv.symm_apply_apply]
    rw [this, norm_smul, norm_div, norm_norm, norm_norm, smul_smul]
    rw [show ‖z‖ / (‖z‖ / ‖(EuclideanSpace.equiv (Fin n) ℝ) z‖ * ‖z‖) *
        (‖z‖ / ‖(EuclideanSpace.equiv (Fin n) ℝ) z‖) = 1 by field_simp]
    rw [one_smul]

lemma radialL2ToSupNorm_radialSupNormToL2 (y : Fin n → ℝ) : radialL2ToSupNorm (radialSupNormToL2 y) = y := by
  by_cases hy : y = 0
  · subst hy; simp [radialL2ToSupNorm]
  · have h : ‖toPiLpTwo y‖ ≠ 0 := by rwa [norm_ne_zero_iff, Ne, toPiLpTwo_eq_zero_iff]
    have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    rw [radialL2ToSupNorm, norm_radialSupNormToL2]
    have : EuclideanSpace.equiv (Fin n) ℝ (radialSupNormToL2 y) = (‖y‖ / ‖toPiLpTwo y‖) • y := by
      simp only [radialSupNormToL2, toPiLpTwo, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    rw [this, norm_smul, norm_div, norm_norm, norm_norm, smul_smul]
    rw [show ‖y‖ / (‖y‖ / ‖toPiLpTwo y‖ * ‖y‖) * (‖y‖ / ‖toPiLpTwo y‖) = 1 by field_simp]
    rw [one_smul]

lemma continuous_radialL2ToSupNorm : Continuous (radialL2ToSupNorm (n := n)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, show radialL2ToSupNorm (0 : EuclideanSpace ℝ (Fin n)) = 0 by simp [radialL2ToSupNorm],
      tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_radialL2ToSupNorm]
    exact continuous_norm.tendsto' 0 0 norm_zero
  · have h : ‖EuclideanSpace.equiv (Fin n) ℝ z‖ ≠ 0 := by
      rwa [norm_ne_zero_iff, Ne, (EuclideanSpace.equiv (Fin n) ℝ).map_eq_zero_iff]
    exact ((continuous_norm.continuousAt.div (continuous_norm.continuousAt.comp
      (EuclideanSpace.equiv (Fin n) ℝ).continuous.continuousAt) h).smul
      (EuclideanSpace.equiv (Fin n) ℝ).continuous.continuousAt)

lemma radialSupNormToL2_injective : Injective (radialSupNormToL2 (n := n)) :=
  LeftInverse.injective radialL2ToSupNorm_radialSupNormToL2

end

section

variable {n : ℕ}

def collapseBallToSphere (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
    (Fin.snoc (fun i => 2 * √(1 - ‖z‖ ^ 2) * z i) (2 * ‖z‖ ^ 2 - 1))

@[simp] lemma collapseBallToSphere_apply_last (z : EuclideanSpace ℝ (Fin n)) :
    collapseBallToSphere z (Fin.last n) = 2 * ‖z‖ ^ 2 - 1 := by
  unfold collapseBallToSphere
  show Fin.snoc (α := fun _ => ℝ) (fun i => 2 * √(1 - ‖z‖ ^ 2) * z i) (2 * ‖z‖ ^ 2 - 1) (Fin.last n) = _
  rw [Fin.snoc_last]

@[simp] lemma collapseBallToSphere_apply_castSucc (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    collapseBallToSphere z (Fin.castSucc i) = 2 * √(1 - ‖z‖ ^ 2) * z i := by
  unfold collapseBallToSphere
  show Fin.snoc (α := fun _ => ℝ) (fun i => 2 * √(1 - ‖z‖ ^ 2) * z i) (2 * ‖z‖ ^ 2 - 1) (Fin.castSucc i) = _
  rw [Fin.snoc_castSucc]

lemma continuous_collapseBallToSphere : Continuous (collapseBallToSphere (n := n)) := by
  refine (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; fun_prop
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact ((continuous_const.mul (by fun_prop)).mul ((EuclideanSpace.proj j).continuous))

lemma norm_sq_collapseBallToSphere (z : EuclideanSpace ℝ (Fin n)) (hz : ‖z‖ ≤ 1) : ‖collapseBallToSphere z‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [collapseBallToSphere_apply_castSucc, collapseBallToSphere_apply_last, Real.norm_eq_abs, sq_abs]
  have h1 : (0 : ℝ) ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsum : ∑ i : Fin n, (2 * √(1 - ‖z‖ ^ 2) * z i) ^ 2 = 4 * (1 - ‖z‖ ^ 2) * ‖z‖ ^ 2 := by
    have : ∑ i : Fin n, (2 * √(1 - ‖z‖ ^ 2) * z i) ^ 2 = (2 * √(1 - ‖z‖ ^ 2)) ^ 2 * ∑ i : Fin n, ‖z i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]; ring
    rw [this, ← EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt h1]; ring
  rw [hsum]; ring

lemma norm_collapseBallToSphere (z : EuclideanSpace ℝ (Fin n)) (hz : ‖z‖ ≤ 1) : ‖collapseBallToSphere z‖ = 1 := by
  have h := norm_sq_collapseBallToSphere z hz
  nlinarith [norm_nonneg (collapseBallToSphere z)]

lemma collapseBallToSphere_of_norm_eq_one (z : EuclideanSpace ℝ (Fin n)) (hz : ‖z‖ = 1) :
    collapseBallToSphere z = (northPole n : EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [northPole_coe]
  ext i
  induction i using Fin.lastCases with
  | last => simp [hz]; norm_num
  | cast j =>
    rw [collapseBallToSphere_apply_castSucc, hz]
    simp [Fin.castSucc_lt_last j |>.ne]

lemma collapseBallToSphere_injOn_ball : InjOn (collapseBallToSphere (n := n)) (ball 0 1) := by
  intro z hz z' hz' h
  rw [mem_ball_zero_iff] at hz hz'
  have hlast := congrArg (fun v => v (Fin.last n)) h
  simp only [collapseBallToSphere_apply_last] at hlast
  have hnorm : ‖z‖ = ‖z'‖ := by nlinarith [norm_nonneg z, norm_nonneg z']
  have hpos : 0 < √(1 - ‖z‖ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg z])
  ext i
  have hi := congrArg (fun v => v (Fin.castSucc i)) h
  simp only [collapseBallToSphere_apply_castSucc, ← hnorm] at hi
  have := mul_left_cancel₀ (by positivity : (2 : ℝ) * √(1 - ‖z‖ ^ 2) ≠ 0) hi
  exact this

lemma collapseBallToSphere_eq_northPole_iff (z : EuclideanSpace ℝ (Fin n)) (hz : ‖z‖ ≤ 1) :
    collapseBallToSphere z = (northPole n : EuclideanSpace ℝ (Fin (n + 1))) ↔ ‖z‖ = 1 := by
  refine ⟨fun h => ?_, collapseBallToSphere_of_norm_eq_one z⟩
  have := congrArg (fun v => v (Fin.last n)) h
  simp only [collapseBallToSphere_apply_last, northPole_coe, PiLp.single_apply, if_true] at this
  nlinarith [norm_nonneg z]

lemma exists_collapseBallToSphere_eq (p : unitSphere n) (hp : p ≠ northPole n) :
    ∃ z : EuclideanSpace ℝ (Fin n), ‖z‖ < 1 ∧ collapseBallToSphere z = p := by
  set s : ℝ := (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) with hs
  let w : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i)
  have hw : ∀ i, w i = (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i) := fun i => rfl
  have hnorm : ‖w‖ ^ 2 + s ^ 2 = 1 := by
    have h1 : ‖(p : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simpa using p.2
    have h2 := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin (n + 1)))
    rw [h1, Fin.sum_univ_castSucc] at h2
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, hw] at h2 ⊢
    linarith
  have hs1 : s ≤ 1 := by nlinarith [norm_nonneg w]
  have hs1' : s ≠ 1 := by
    intro h1
    apply hp
    have hw0 : w = 0 := by
      have : ‖w‖ ^ 2 = 0 := by nlinarith
      exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp this)
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [← hs, h1, northPole_coe]; simp
    · rw [← hw j, hw0, northPole_coe]
      simp [Fin.castSucc_lt_last j |>.ne]
  have hlt : s < 1 := lt_of_le_of_ne hs1 hs1'
  have h2pos : 0 < 2 * (1 - s) := by linarith
  have hw2 : ‖w‖ ^ 2 = 1 - s ^ 2 := by linarith
  have hne : (1 : ℝ) - s ≠ 0 := by linarith
  refine ⟨(1 / √(2 * (1 - s))) • w, ?_, ?_⟩
  · rw [norm_smul, norm_div, norm_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hws : ‖w‖ ^ 2 < 2 * (1 - s) := by rw [hw2]; nlinarith
    have hsq : ‖w‖ < √(2 * (1 - s)) := by
      calc ‖w‖ = √(‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ < √(2 * (1 - s)) := Real.sqrt_lt_sqrt (sq_nonneg _) hws
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (Real.sqrt_pos.mpr h2pos)]
    exact hsq
  · have hz2 : ‖(1 / √(2 * (1 - s))) • w‖ ^ 2 = (1 + s) / 2 := by
      rw [norm_smul, mul_pow, norm_div, norm_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        one_pow, Real.sq_sqrt h2pos.le, hw2]
      field_simp
      ring
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [collapseBallToSphere_apply_last, hz2, ← hs]; ring
    · rw [collapseBallToSphere_apply_castSucc, hz2, ← hw j]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hroot : √(1 - (1 + s) / 2) * (1 / √(2 * (1 - s))) = 1 / 2 := by
        rw [show 1 - (1 + s) / 2 = (1 - s) / 2 by ring]
        rw [mul_one_div, div_eq_iff (Real.sqrt_pos.mpr h2pos).ne']
        rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1 / 2), ← Real.sqrt_mul (by norm_num)]
        congr 1; ring
      calc 2 * √(1 - (1 + s) / 2) * (1 / √(2 * (1 - s)) * w j)
          = 2 * (√(1 - (1 + s) / 2) * (1 / √(2 * (1 - s)))) * w j := by ring
        _ = w j := by rw [hroot]; ring

def sphereCharacteristicMap (n : ℕ) : C(SupNormUnitClosedBall n, unitSphere n) where
  toFun y := ⟨collapseBallToSphere (radialSupNormToL2 (y : Fin n → ℝ)), by
    rw [mem_sphere_zero_iff_norm]
    exact norm_collapseBallToSphere _ (by rw [norm_radialSupNormToL2]; exact mem_closedBall_zero_iff.mp y.2)⟩
  continuous_toFun := (continuous_collapseBallToSphere.comp (continuous_radialSupNormToL2.comp continuous_subtype_val)).subtype_mk _

lemma coe_sphereCharacteristicMap (y : SupNormUnitClosedBall n) : (sphereCharacteristicMap n y : EuclideanSpace ℝ (Fin (n + 1))) = collapseBallToSphere (radialSupNormToL2 (y : Fin n → ℝ)) := rfl

lemma sphereCharacteristicMap_eq_northPole_iff (y : SupNormUnitClosedBall n) : sphereCharacteristicMap n y = northPole n ↔ y ∈ boundarySphere n := by
  rw [mem_boundarySphere_iff, ← Subtype.coe_inj, coe_sphereCharacteristicMap, collapseBallToSphere_eq_northPole_iff _
    (by rw [norm_radialSupNormToL2]; exact mem_closedBall_zero_iff.mp y.2), norm_radialSupNormToL2]

lemma sphereCharacteristicMap_injOn_compl_boundarySphere : InjOn (sphereCharacteristicMap n) (boundarySphere n)ᶜ := by
  intro y hy y' hy' h
  rw [compl_boundarySphere_eq] at hy hy'
  have h1 : collapseBallToSphere (radialSupNormToL2 (y : Fin n → ℝ)) = collapseBallToSphere (radialSupNormToL2 (y' : Fin n → ℝ)) :=
    congrArg Subtype.val h
  have h2 := collapseBallToSphere_injOn_ball (by rw [mem_ball_zero_iff, norm_radialSupNormToL2]; exact mem_ball_zero_iff.mp hy)
    (by rw [mem_ball_zero_iff, norm_radialSupNormToL2]; exact mem_ball_zero_iff.mp hy') h1
  exact Subtype.ext (radialSupNormToL2_injective h2)

lemma exists_sphereCharacteristicMap_eq (p : unitSphere n) (hp : p ≠ northPole n) : ∃ y : SupNormUnitClosedBall n, y ∉ boundarySphere n ∧ sphereCharacteristicMap n y = p := by
  obtain ⟨z, hz, hzp⟩ := exists_collapseBallToSphere_eq p hp
  refine ⟨⟨radialL2ToSupNorm z, by rw [mem_closedBall_zero_iff, norm_radialL2ToSupNorm]; exact hz.le⟩, ?_, ?_⟩
  · rw [mem_boundarySphere_iff, norm_radialL2ToSupNorm]; exact hz.ne
  · ext1; rw [coe_sphereCharacteristicMap]; simp only [radialSupNormToL2_radialL2ToSupNorm]; exact hzp

end

section

variable (n : ℕ)

def sphereAttachingMap : C(boundarySphere n, Unit) := ContinuousMap.const _ ()

lemma range_sphereAttachingMap_subset : range (sphereAttachingMap n) ⊆ (skeletonLT (univ : Set Unit) n : Set Unit) := by
  rcases n with _ | n
  · rintro _ ⟨y, rfl⟩
    exfalso
    have : ‖(y : Fin 0 → ℝ)‖ = 0 := by rw [Subsingleton.elim (y : Fin 0 → ℝ) 0, norm_zero]
    have h1 := (mem_boundarySphere_iff y.1).mp y.2
    linarith
  · intro u _
    have : u ∈ (skeletonLT (univ : Set Unit) 1 : Set Unit) := by
      rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
      simp only [mem_iUnion, exists_prop]
      exact ⟨0, by norm_num, (), ⟨0, Metric.mem_ball_self one_pos, Subsingleton.elim _ _⟩⟩
    exact skeletonLT_mono (by exact_mod_cast Nat.le_add_left 1 n) this

abbrev SphereCellModel : Type := DiskAdjunctionSpace (sphereAttachingMap n)

instance instCWComplexUnivSphereCellModel : CWComplex (univ : Set (SphereCellModel n)) :=
  DiskAdjunctionSpace.cwComplex (sphereAttachingMap n) (range_sphereAttachingMap_subset n)

instance instRelCWComplexFiniteUnivSphereCellModel : RelCWComplex.Finite (univ : Set (SphereCellModel n)) :=
  DiskAdjunctionSpace.finite (sphereAttachingMap n) (range_sphereAttachingMap_subset n)

def sphereCellModelMap : C(SphereCellModel n, unitSphere n) :=
  AdjunctionSpace.lift (boundarySphere n) (sphereAttachingMap n) (ContinuousMap.const _ (northPole n)) (sphereCharacteristicMap n)
    (fun s => by simpa using (sphereCharacteristicMap_eq_northPole_iff s.1).mpr s.2)

lemma sphereCellModelMap_bijective : Bijective (sphereCellModelMap n) := by
  constructor
  · intro x x' h
    rcases eq_inl_or_eq_inr (boundarySphere n) (sphereAttachingMap n) x with ⟨⟨⟩, rfl⟩ | ⟨d, hd, rfl⟩ <;>
      rcases eq_inl_or_eq_inr (boundarySphere n) (sphereAttachingMap n) x' with ⟨⟨⟩, rfl⟩ | ⟨d', hd', rfl⟩
    · rfl
    · exfalso
      simp only [sphereCellModelMap, lift_inl, lift_inr, ContinuousMap.const_apply] at h
      exact hd' ((sphereCharacteristicMap_eq_northPole_iff d').mp h.symm)
    · exfalso
      simp only [sphereCellModelMap, lift_inl, lift_inr, ContinuousMap.const_apply] at h
      exact hd ((sphereCharacteristicMap_eq_northPole_iff d).mp h)
    · simp only [sphereCellModelMap, lift_inr] at h
      rw [sphereCharacteristicMap_injOn_compl_boundarySphere hd hd' h]
  · intro p
    by_cases hp : p = northPole n
    · exact ⟨inl (boundarySphere n) (sphereAttachingMap n) (), by simp [sphereCellModelMap, hp]⟩
    · obtain ⟨y, -, hy⟩ := exists_sphereCharacteristicMap_eq p hp
      exact ⟨inr (boundarySphere n) (sphereAttachingMap n) y, by simpa [sphereCellModelMap] using hy⟩

def sphereCellModelHomeomorph : SphereCellModel n ≃ₜ unitSphere n :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (sphereCellModelMap_bijective n))
    (sphereCellModelMap n).continuous

@[simp] lemma sphereCellModelHomeomorph_apply (x : SphereCellModel n) :
    sphereCellModelHomeomorph n x = sphereCellModelMap n x := rfl

end

instance instCWComplexUnivUnitSphere (n : ℕ) : CWComplex (univ : Set (unitSphere n)) :=
  cwComplexOfHomeomorph (sphereCellModelHomeomorph n)

instance instRelCWComplexFiniteUnivUnitSphere (n : ℕ) : RelCWComplex.Finite (univ : Set (unitSphere n)) :=
  finite_cwComplexOfHomeomorph (sphereCellModelHomeomorph n)

lemma cell_unitSphere (n m : ℕ) :
    cell (univ : Set (unitSphere n)) m = (PointCWComplex.cell m ⊕ ULift (PLift (n = m))) := rfl

lemma map_zero_unitSphere (n : ℕ) (y : Fin 0 → ℝ) :
    map (C := (univ : Set (unitSphere n))) 0 (Sum.inl ()) y = northPole n := by
  show sphereCellModelHomeomorph n (baseCellMap (sphereAttachingMap n) 0 () y) = northPole n
  rw [sphereCellModelHomeomorph_apply, baseCellMap_apply]
  simp [sphereCellModelMap]

lemma eq_zero_or_eq_of_cell_unitSphere (n : ℕ) {m : ℕ} (c : cell (univ : Set (unitSphere n)) m) : m = 0 ∨ m = n := by
  rcases c with c | h
  · rcases m with _ | m
    · exact Or.inl rfl
    · exact c.elim
  · exact Or.inr h.down.down.symm

lemma openCell_zero_unitSphere (n : ℕ) :
    openCell (C := (univ : Set (unitSphere n))) 0 (Sum.inl ()) = {northPole n} := by
  show (map (C := (univ : Set (unitSphere n))) 0 (Sum.inl ())) '' ball 0 1 = _
  have hne : (ball (0 : Fin 0 → ℝ) 1).Nonempty := ⟨0, by simp⟩
  have : (fun y => map (C := (univ : Set (unitSphere n))) 0 (Sum.inl ()) y) = fun _ => northPole n :=
    funext (map_zero_unitSphere n)
  rw [show (map (C := (univ : Set (unitSphere n))) 0 (Sum.inl ()) : (Fin 0 → ℝ) → unitSphere n) =
    fun _ => northPole n from this]
  exact hne.image_const _

lemma northPole_mem_skeletonLT_one (n : ℕ) : northPole n ∈ (skeletonLT (univ : Set (unitSphere n)) 1 : Set _) := by
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
  simp only [mem_iUnion, exists_prop]
  exact ⟨0, by norm_num, Sum.inl (), by rw [openCell_zero_unitSphere]; rfl⟩

lemma skeletonLT_one_unitSphere {n : ℕ} (hn : 1 ≤ n) :
    (skeletonLT (univ : Set (unitSphere n)) 1 : Set _) = {northPole n} := by
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
  apply Subset.antisymm
  · intro p hp
    simp only [mem_iUnion, exists_prop] at hp
    obtain ⟨m, hm, c, hc⟩ := hp
    have hm0 : m = 0 := by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hm)
    subst hm0
    rcases c with c | h
    · obtain rfl : c = () := rfl
      rwa [openCell_zero_unitSphere] at hc
    · exact absurd h.down.down (by omega)
  · rintro p rfl
    simp only [mem_iUnion, exists_prop]
    exact ⟨0, by norm_num, Sum.inl (), by rw [openCell_zero_unitSphere]; rfl⟩

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
