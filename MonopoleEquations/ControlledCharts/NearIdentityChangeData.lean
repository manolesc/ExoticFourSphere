import MonopoleEquations.ControlledCharts.NearIdentityUniformDerivativeBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.NearIdentityCoordinateChange
open MonopoleEquations.BubbleGluing

structure NearIdentityData (B e0 : ℝ) where
  potential : RealFourSpace → ℝ
  weight : RealFourSpace → ℝ
  map : RealFourSpace → RealFourSpace
  mapDeviation : ℝ
  weightBound : ℝ
  mapDeviation_nonneg : 0 ≤ mapDeviation
  mapDeviation_le : mapDeviation ≤ e0
  weightBound_nonneg : 0 ≤ weightBound
  potential_isSmoothWithDerivBound : IsSmoothWithDerivBound 18 (ball 0 2) potential B
  inner_complexSecondDeriv_ge : ∀ x ∈ ball (0 : RealFourSpace) 2, ∀ v, B⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv potential x v, v⟫
  map_sub_id_isSmoothWithDerivBound : IsSmoothWithDerivBound 17 (ball 0 1) (fun y => map y - y) mapDeviation
  mapsTo_ball : MapsTo map (ball 0 1) (ball 0 2)
  weight_isSmoothWithDerivBound : IsSmoothWithDerivBound 12 (ball 0 1) weight weightBound

abbrev SmallNearIdentityData (B : ℝ) := NearIdentityData B (1 / 2)
variable {B : ℝ}
def unitBallDomain : SmallNearIdentityData B → Set RealFourSpace := fun _ => ball 0 1
def radiusTwoBallDomain : SmallNearIdentityData B → Set RealFourSpace := fun _ => ball 0 2
def logAbsDetFDeriv (i : SmallNearIdentityData B) (y : RealFourSpace) : ℝ := Real.log |(fderiv ℝ i.map y).det|
def transformedPotential (i : SmallNearIdentityData B) (y : RealFourSpace) : ℝ := i.potential (i.map y) + logAbsDetFDeriv i y
def deviation : SmallNearIdentityData B → ℝ := fun i => i.mapDeviation

theorem deviation_le_one_mul_one_apply (i : SmallNearIdentityData B) : deviation i ≤ 1 * (1 : SmallNearIdentityData B → ℝ) i := by
  simp only [deviation, Pi.one_apply, one_mul]; linarith [i.mapDeviation_le]
theorem deviation_le_one_mul_deviation (i : SmallNearIdentityData B) : deviation i ≤ 1 * deviation i := by simp
theorem one_apply_mul_deviation_le (i : SmallNearIdentityData B) : (1 : SmallNearIdentityData B → ℝ) i * deviation i ≤ 1 * deviation i := by simp
theorem deviation_mul_one_apply_le (i : SmallNearIdentityData B) : deviation i * (1 : SmallNearIdentityData B → ℝ) i ≤ 1 * deviation i := by simp

variable [Fact UniformDerivBoundsClosedUnderAlgebra]

theorem hasUniformDerivBounds_potential (hB : 0 ≤ B) : HasUniformDerivBounds 18 (radiusTwoBallDomain (B := B)) 1 fun i => i.potential :=
  ⟨fun i x hx => (i.potential_isSmoothWithDerivBound x hx).1, B, hB, fun i x hx j hj => by simpa using (i.potential_isSmoothWithDerivBound x hx).2 j hj⟩

theorem hasUniformDerivBounds_map_sub_id : HasUniformDerivBounds 17 (unitBallDomain (B := B)) deviation fun i y => i.map y - y :=
  ⟨fun i x hx => (i.map_sub_id_isSmoothWithDerivBound x hx).1, 1, zero_le_one, fun i x hx j hj => by simpa [deviation] using (i.map_sub_id_isSmoothWithDerivBound x hx).2 j hj⟩

theorem hasUniformDerivBounds_map : HasUniformDerivBounds 17 (unitBallDomain (B := B)) 1 fun i => i.map := by
  have h2 := hasUniformDerivBounds_mono 1 17 (hasUniformDerivBounds_map_sub_id (B := B)) le_rfl 1 zero_le_one deviation_le_one_mul_one_apply
  have ha := hasUniformDerivBounds_affine 17 (unitBallDomain (B := B)) 1 (fun _ => (0 : RealFourSpace)) (fun _ => ContinuousLinearMap.id ℝ RealFourSpace)
    ⟨1, fun i => ⟨by simpa using ContinuousLinearMap.norm_id_le, fun x hx => by
      simp only [unitBallDomain, mem_ball_zero_iff] at hx
      simp only [zero_add, ContinuousLinearMap.id_apply, Pi.one_apply, one_mul]; exact hx.le⟩⟩
    (fun _ => zero_le_one)
  exact hasUniformDerivBounds_congr _ (hasUniformDerivBounds_add h2 ha) (fun i x _ => Eventually.of_forall fun y => by simp)

theorem isSmoothNear_map (i : SmallNearIdentityData B) (y : RealFourSpace) (hy : y ∈ ball (0 : RealFourSpace) 1) : IsSmoothNear i.map y := hasUniformDerivBounds_map.1 i y hy

theorem fderiv_map_sub_id (i : SmallNearIdentityData B) (y : RealFourSpace) (hy : y ∈ ball (0 : RealFourSpace) 1) :
    fderiv ℝ (fun y => i.map y - y) y = fderiv ℝ i.map y - 1 :=
  ((differentiableAt_of_contDiffAt (contDiffAt_of_isSmoothNear (isSmoothNear_map i y hy))).hasFDerivAt.sub (hasFDerivAt_id (𝕜 := ℝ) y)).fderiv

theorem hasUniformDerivBounds_fderiv_map_sub_one : HasUniformDerivBounds 16 (unitBallDomain (B := B)) deviation fun i y => fderiv ℝ i.map y - 1 :=
  hasUniformDerivBounds_congr _ (hasUniformDerivBounds_fderiv hasUniformDerivBounds_map_sub_id) (fun i x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (fderiv_map_sub_id i y hy).symm)

theorem hasUniformDerivBounds_fderiv_map : HasUniformDerivBounds 16 (unitBallDomain (B := B)) 1 fun i => fderiv ℝ i.map := hasUniformDerivBounds_fderiv hasUniformDerivBounds_map

theorem hasUniformDerivBounds_fderiv_fderiv_map : HasUniformDerivBounds 15 (unitBallDomain (B := B)) deviation fun i => fderiv ℝ (fderiv ℝ i.map) :=
  hasUniformDerivBounds_congr _ (hasUniformDerivBounds_fderiv hasUniformDerivBounds_fderiv_map_sub_one) (fun i x _ => Eventually.of_forall fun y => by rw [fderiv_sub_const])

theorem norm_fderiv_map_sub_one_le (i : SmallNearIdentityData B) (y : RealFourSpace) (hy : y ∈ ball (0 : RealFourSpace) 1) : ‖fderiv ℝ i.map y - 1‖ ≤ i.mapDeviation := by
  have h := (i.map_sub_id_isSmoothWithDerivBound y hy).2 1 (by norm_num)
  rwa [norm_iteratedFDeriv_one, fderiv_map_sub_id i y hy] at h

theorem half_norm_le_norm_fderiv_map_apply (i : SmallNearIdentityData B) (y : RealFourSpace) (hy : y ∈ ball (0 : RealFourSpace) 1) (v : RealFourSpace) :
    1 / 2 * ‖v‖ ≤ ‖fderiv ℝ i.map y v‖ :=
  half_norm_le_norm_apply_of_norm_sub_one_le_half ((norm_fderiv_map_sub_one_le i y hy).trans i.mapDeviation_le) v

variable [Fact UniformDerivBoundsClosedUnderComp]

theorem hasUniformDerivBounds_potential_comp_map (hB : 0 ≤ B) : HasUniformDerivBounds 17 (unitBallDomain (B := B)) 1 fun i => i.potential ∘ i.map :=
  hasUniformDerivBounds_comp radiusTwoBallDomain (fun i => i.potential) (fun i => i.map) (hasUniformDerivBounds_mono 1 17 (hasUniformDerivBounds_potential hB) (by norm_num) 1 zero_le_one (by simp))
    (fun i => i.mapsTo_ball) isSmoothNear_map hasUniformDerivBounds_fderiv_map
theorem hasUniformDerivBounds_fderiv_potential_comp_map (hB : 0 ≤ B) : HasUniformDerivBounds 17 (unitBallDomain (B := B)) 1 fun i => fderiv ℝ i.potential ∘ i.map :=
  hasUniformDerivBounds_comp radiusTwoBallDomain (fun i => fderiv ℝ i.potential) (fun i => i.map) (hasUniformDerivBounds_fderiv (hasUniformDerivBounds_potential hB)) (fun i => i.mapsTo_ball) isSmoothNear_map hasUniformDerivBounds_fderiv_map
theorem hasUniformDerivBounds_fderiv_fderiv_potential_comp_map (hB : 0 ≤ B) : HasUniformDerivBounds 16 (unitBallDomain (B := B)) 1 fun i => fderiv ℝ (fderiv ℝ i.potential) ∘ i.map :=
  hasUniformDerivBounds_comp radiusTwoBallDomain (fun i => fderiv ℝ (fderiv ℝ i.potential)) (fun i => i.map)
    (hasUniformDerivBounds_mono 1 16 (hasUniformDerivBounds_fderiv (hasUniformDerivBounds_fderiv (hasUniformDerivBounds_potential hB))) le_rfl 1 zero_le_one (by simp)) (fun i => i.mapsTo_ball) isSmoothNear_map
    (hasUniformDerivBounds_mono 1 15 hasUniformDerivBounds_fderiv_map (by norm_num) 1 zero_le_one (by simp))

theorem isSmoothNear_potential_map (hB : 0 ≤ B) (i : SmallNearIdentityData B) (y : RealFourSpace) (hy : y ∈ ball (0 : RealFourSpace) 1) : IsSmoothNear i.potential (i.map y) :=
  (hasUniformDerivBounds_potential hB).1 i (i.map y) (i.mapsTo_ball hy)

end MonopoleEquations.NearIdentityCoordinateChange
