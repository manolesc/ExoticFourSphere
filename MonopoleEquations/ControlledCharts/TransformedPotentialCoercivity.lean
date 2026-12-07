import MonopoleEquations.ControlledCharts.TransformedPotentialDerivBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.NearIdentityCoordinateChange
open MonopoleEquations.BubbleGluing

variable {B : ℝ}

def FirstOrderErrorsSmall (i : SmallNearIdentityData B) : Prop := ∀ y ∈ ball (0 : RealFourSpace) 1,
  ‖complexSecondDeriv (transformedPotential i) y - complexSecondDeriv i.potential (i.map y)‖ ≤ B⁻¹ / 2 ∧ ‖complexLinearPart (fderiv ℝ i.map y).inverse - 1‖ ≤ 1 / 2
abbrev HalfMarginData (B : ℝ) := {i : SmallNearIdentityData B // FirstOrderErrorsSmall i}
def constUnitBall : HalfMarginData B → Set RealFourSpace := fun _ => ball 0 1
def mapDeviationFamily : HalfMarginData B → ℝ := fun j => j.1.mapDeviation
def weightBoundFamily : HalfMarginData B → ℝ := fun j => j.1.weightBound

theorem norm_sq_le_inner_complexSecondDeriv_transformedPotential (hB : 0 ≤ B) (j : HalfMarginData B) (y : RealFourSpace) (hy : y ∈ ball (0 : RealFourSpace) 1) (z : RealFourSpace) :
    B⁻¹ / 2 * ‖z‖ ^ 2 ≤ ⟪complexSecondDeriv (transformedPotential j.1) y z, z⟫ := by
  have h1 := j.1.inner_complexSecondDeriv_ge (j.1.map y) (j.1.mapsTo_ball hy) z
  have h2 := (j.2 y hy).1
  have h3 : |⟪(complexSecondDeriv (transformedPotential j.1) y - complexSecondDeriv j.1.potential (j.1.map y)) z, z⟫| ≤ B⁻¹ / 2 * ‖z‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖(complexSecondDeriv (transformedPotential j.1) y - complexSecondDeriv j.1.potential (j.1.map y)) z‖ * ‖z‖
        ≤ ‖complexSecondDeriv (transformedPotential j.1) y - complexSecondDeriv j.1.potential (j.1.map y)‖ * ‖z‖ * ‖z‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ B⁻¹ / 2 * ‖z‖ * ‖z‖ := by gcongr
      _ = B⁻¹ / 2 * ‖z‖ ^ 2 := by ring
  rw [ContinuousLinearMap.sub_apply, inner_sub_left] at h3
  have := (abs_le.mp h3).1
  linarith

theorem norm_sq_le_inner_complexSecondDeriv_potential_map (hB : 0 ≤ B) (j : HalfMarginData B) (y : RealFourSpace) (hy : y ∈ ball (0 : RealFourSpace) 1) (z : RealFourSpace) :
    B⁻¹ / 2 * ‖z‖ ^ 2 ≤ ⟪complexSecondDeriv j.1.potential (j.1.map y) z, z⟫ := by
  have h1 := j.1.inner_complexSecondDeriv_ge (j.1.map y) (j.1.mapsTo_ball hy) z
  have : 0 ≤ B⁻¹ * ‖z‖ ^ 2 := by positivity
  linarith

theorem mem_posDefOperators_of_coercive {H : RealFourSpace →L[ℝ] RealFourSpace} {c : ℝ} (hc : 0 < c) (hs : ∀ v w, ⟪H v, w⟫ = ⟪v, H w⟫)
    (h : ∀ z, c * ‖z‖ ^ 2 ≤ ⟪H z, z⟫) : H ∈ posDefOperators :=
  ⟨hs, fun v hv => lt_of_lt_of_le (by have := norm_pos_iff.mpr hv; positivity) (h v)⟩

variable [Fact UniformDerivBoundsClosedUnderAlgebra]

theorem hasUniformDerivBounds_constUnitBall_of_unitBallDomain {k : ℕ} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {w : SmallNearIdentityData B → ℝ} {g : SmallNearIdentityData B → RealFourSpace → A}
    (h : HasUniformDerivBounds k unitBallDomain w g) : HasUniformDerivBounds k (constUnitBall (B := B)) (fun j => w j.1) (fun j => g j.1) :=
  hasUniformDerivBounds_reindex Subtype.val h

theorem hasUniformDerivBounds_weight : HasUniformDerivBounds 12 (unitBallDomain (B := B)) (fun i => i.weightBound) (fun i => i.weight) :=
  ⟨fun i x hx => (i.weight_isSmoothWithDerivBound x hx).1, 1, zero_le_one, fun i x hx j hj => by simpa using (i.weight_isSmoothWithDerivBound x hx).2 j hj⟩

theorem one_apply_mul_mapDeviationFamily_le (j : HalfMarginData B) : (1 : HalfMarginData B → ℝ) j * mapDeviationFamily j ≤ 1 * mapDeviationFamily j := by simp

variable [Fact UniformBoundsInvLogDetInvSqrt] [Fact UniformDerivBoundsClosedUnderComp] [Fact OrthogonalComplexStructureFacts]

theorem hasUniformDerivBounds_inv_complexLinearPart_inv : HasUniformDerivBounds 16 (constUnitBall (B := B)) 1 (fun j y => (complexLinearPart (fderiv ℝ j.1.map y).inverse).inverse) ∧
    HasUniformDerivBounds 16 (constUnitBall (B := B)) mapDeviationFamily (fun j y => (complexLinearPart (fderiv ℝ j.1.map y).inverse).inverse - 1) := by
  have hH : HasUniformDerivBounds 16 (constUnitBall (B := B)) 1 (fun j y => complexLinearPart (fderiv ℝ j.1.map y).inverse) := hasUniformDerivBounds_constUnitBall_of_unitBallDomain hasUniformDerivBounds_complexLinearPart_inv.2.1
  have hl : ∀ (j : HalfMarginData B), ∀ x ∈ constUnitBall j, ∀ v : RealFourSpace, 1 / 2 * ‖v‖ ≤ ‖complexLinearPart (fderiv ℝ j.1.map x).inverse v‖ :=
    fun j x hx v => half_norm_le_norm_apply_of_norm_sub_one_le_half (j.2 x hx).2 v
  have hl' : ∀ (j : HalfMarginData B), ∀ x ∈ constUnitBall j, ∀ v : RealFourSpace, 1 / 2 * ‖v‖ ≤ ‖(1 : RealFourSpace →L[ℝ] RealFourSpace) v‖ :=
    fun j x hx v => by rw [ContinuousLinearMap.one_apply]; linarith [norm_nonneg v]
  have h1 : HasUniformDerivBounds 16 (constUnitBall (B := B)) 1 fun _ (_ : RealFourSpace) => (1 : RealFourSpace →L[ℝ] RealFourSpace) := hasUniformDerivBounds_constUnitBall_of_unitBallDomain hasUniformDerivBounds_const_one
  have hd : HasUniformDerivBounds 16 (constUnitBall (B := B)) mapDeviationFamily (fun j y => complexLinearPart (fderiv ℝ j.1.map y).inverse - 1) := hasUniformDerivBounds_constUnitBall_of_unitBallDomain hasUniformDerivBounds_complexLinearPart_inv.2.2
  refine ⟨(hasUniformDerivBounds_inverse_and_logDet (1 / 2) (by norm_num) hH hl).1, ?_⟩
  exact hasUniformDerivBounds_congr _ (hasUniformDerivBounds_inverse_sub_and_logDet_sub (1 / 2) (by norm_num) hH hl h1 hl' hd).1
    (fun j x _ => Eventually.of_forall fun y => by rw [inverse_one])

end MonopoleEquations.NearIdentityCoordinateChange
