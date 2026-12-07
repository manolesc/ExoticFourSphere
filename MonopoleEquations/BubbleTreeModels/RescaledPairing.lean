import MonopoleEquations.BubbleTreeModels.BubbleTreeConvergence
import MonopoleEquations.ConnectionsAndCurvature.FrameStructureCoefficients
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyConcentrationRescaling

theorem unitBallBump_nonneg (w : RealFourSpace) : 0 ≤ unitBallBump w := Real.smoothTransition.nonneg _
theorem unitBallBump_le_one (w : RealFourSpace) : unitBallBump w ≤ 1 := Real.smoothTransition.le_one _
theorem unitBallBump_eq_zero_of_four_le_norm_sq {w : RealFourSpace} (h : 4 ≤ ‖w‖ ^ 2) : unitBallBump w = 0 := by
  unfold unitBallBump smoothStepDown
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg <;> linarith
theorem continuous_unitBallBump : Continuous unitBallBump := by
  unfold unitBallBump smoothStepDown
  exact Real.smoothTransition.continuous.comp (by fun_prop)
theorem norm_le_two_of_unitBallBump_ne_zero {w : RealFourSpace} (h : unitBallBump w ≠ 0) : ‖w‖ ≤ 2 := by
  by_contra h'
  push Not at h'
  exact h (unitBallBump_eq_zero_of_four_le_norm_sq (by nlinarith [norm_nonneg w]))

def bumpMul (h : RealFourSpace → ℝ) (w : RealFourSpace) : ℝ := unitBallBump w * h w
theorem continuous_bumpMul {h : RealFourSpace → ℝ} (hh : Continuous h) : Continuous (bumpMul h) := continuous_unitBallBump.mul hh
theorem norm_le_two_of_bumpMul_ne_zero {h : RealFourSpace → ℝ} {w : RealFourSpace} (hw : bumpMul h w ≠ 0) : ‖w‖ ≤ 2 :=
  norm_le_two_of_unitBallBump_ne_zero (left_ne_zero_of_mul hw)
theorem tsupport_bumpMul_subset_closedBall (h : RealFourSpace → ℝ) : tsupport (bumpMul h) ⊆ closedBall (0 : RealFourSpace) 2 := by
  apply closure_minimal _ isClosed_closedBall
  intro w hw; simpa using norm_le_two_of_bumpMul_ne_zero hw
theorem hasCompactSupport_bumpMul (h : RealFourSpace → ℝ) : HasCompactSupport (bumpMul h) :=
  (isCompact_closedBall (0 : RealFourSpace) 2).of_isClosed_subset (isClosed_tsupport _) (tsupport_bumpMul_subset_closedBall h)
theorem exists_norm_bumpMul_le {h : RealFourSpace → ℝ} (hh : Continuous h) : ∃ C, ∀ w, ‖bumpMul h w‖ ≤ C :=
  (continuous_bumpMul hh).bounded_above_of_compact_support (hasCompactSupport_bumpMul h)

def rescaledPairing (f : RealFourSpace → ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) (y : RealFourSpace) (μ : ℝ) (φ : RealFourSpace → ℝ) : ℝ :=
  ∫ u, φ (μ⁻¹ • L.inverse (u - y)) * f u
def massWeightedVariance (f : RealFourSpace → ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) (y : RealFourSpace) (μ : ℝ) : ℝ :=
  rescaledPairing f L y μ (bumpMul fun _ => 1) * rescaledPairing f L y μ (bumpMul fun w => ‖w‖ ^ 2) -
    ∑ m : Fin 4, rescaledPairing f L y μ (bumpMul fun w => w m) ^ 2

theorem continuous_smul_inverse_sub (L : RealFourSpace →L[ℝ] RealFourSpace) (y : RealFourSpace) (μ : ℝ) : Continuous fun u : RealFourSpace => μ⁻¹ • L.inverse (u - y) :=
  by fun_prop

theorem integrable_bumpMul_comp_mul {f : RealFourSpace → ℝ} (hf : Integrable f) (L : RealFourSpace →L[ℝ] RealFourSpace) (y : RealFourSpace) (μ : ℝ) {h : RealFourSpace → ℝ}
    (hh : Continuous h) : Integrable fun u => bumpMul h (μ⁻¹ • L.inverse (u - y)) * f u := by
  obtain ⟨C, hC⟩ := exists_norm_bumpMul_le hh
  exact hf.bdd_mul ((continuous_bumpMul hh).comp (continuous_smul_inverse_sub L y μ)).aestronglyMeasurable
    (Eventually.of_forall fun u => hC _)

theorem bumpMul_norm_sub_sq_eq (c w : RealFourSpace) : bumpMul (fun w => ‖w - c‖ ^ 2) w = bumpMul (fun w => ‖w‖ ^ 2) w -
    2 * ∑ m : Fin 4, c m * bumpMul (fun w => w m) w + (∑ m : Fin 4, c m ^ 2) * bumpMul (fun _ => 1) w := by
  simp only [bumpMul]
  have h1 : ‖w - c‖ ^ 2 = ∑ m : Fin 4, (w m - c m) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have h2 : ‖w‖ ^ 2 = ∑ m : Fin 4, (w m) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [h1, h2]; simp only [Fin.sum_univ_four]; ring

theorem rescaledPairing_norm_sub_sq_eq {f : RealFourSpace → ℝ} (hf : Integrable f) (L : RealFourSpace →L[ℝ] RealFourSpace) (y : RealFourSpace) (μ : ℝ) (c : RealFourSpace) :
    rescaledPairing f L y μ (bumpMul fun w => ‖w - c‖ ^ 2) = rescaledPairing f L y μ (bumpMul fun w => ‖w‖ ^ 2) -
      2 * ∑ m : Fin 4, c m * rescaledPairing f L y μ (bumpMul fun w => w m) +
      (∑ m : Fin 4, c m ^ 2) * rescaledPairing f L y μ (bumpMul fun _ => 1) := by
  have hc : ∀ m : Fin 4, Continuous fun w : RealFourSpace => w m := fun m => by fun_prop
  have i0 := integrable_bumpMul_comp_mul hf L y μ (h := fun _ => (1 : ℝ)) continuous_const
  have i2 := integrable_bumpMul_comp_mul hf L y μ (h := fun w => ‖w‖ ^ 2) (by fun_prop)
  have i1 := fun m => integrable_bumpMul_comp_mul hf L y μ (hc m)
  simp only [Fin.sum_univ_four] at *
  unfold rescaledPairing
  simp_rw [bumpMul_norm_sub_sq_eq c, Fin.sum_univ_four]
  have e : ∀ u, (bumpMul (fun w => ‖w‖ ^ 2) (μ⁻¹ • L.inverse (u - y)) -
      2 * (c 0 * bumpMul (fun w => w 0) (μ⁻¹ • L.inverse (u - y)) + c 1 * bumpMul (fun w => w 1) (μ⁻¹ • L.inverse (u - y)) +
        c 2 * bumpMul (fun w => w 2) (μ⁻¹ • L.inverse (u - y)) + c 3 * bumpMul (fun w => w 3) (μ⁻¹ • L.inverse (u - y))) +
      (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2) * bumpMul (fun _ => 1) (μ⁻¹ • L.inverse (u - y))) * f u =
      bumpMul (fun w => ‖w‖ ^ 2) (μ⁻¹ • L.inverse (u - y)) * f u -
      (2 * c 0) * (bumpMul (fun w => w 0) (μ⁻¹ • L.inverse (u - y)) * f u) -
      (2 * c 1) * (bumpMul (fun w => w 1) (μ⁻¹ • L.inverse (u - y)) * f u) -
      (2 * c 2) * (bumpMul (fun w => w 2) (μ⁻¹ • L.inverse (u - y)) * f u) -
      (2 * c 3) * (bumpMul (fun w => w 3) (μ⁻¹ • L.inverse (u - y)) * f u) +
      (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2) * (bumpMul (fun _ => 1) (μ⁻¹ • L.inverse (u - y)) * f u) := fun u => by
    ring
  simp_rw [e]
  rw [integral_add, integral_sub, integral_sub, integral_sub, integral_sub]
  · simp only [integral_const_mul]; ring
  all_goals first
    | exact i2
    | exact (i1 _).const_mul _
    | exact i0.const_mul _
    | exact ((((i2.sub ((i1 0).const_mul _)).sub ((i1 1).const_mul _)).sub ((i1 2).const_mul _)).sub ((i1 3).const_mul _))
    | exact (((i2.sub ((i1 0).const_mul _)).sub ((i1 1).const_mul _)).sub ((i1 2).const_mul _))
    | exact ((i2.sub ((i1 0).const_mul _)).sub ((i1 1).const_mul _))
    | exact (i2.sub ((i1 0).const_mul _))

theorem massWeightedVariance_le {f : RealFourSpace → ℝ} (hf : Integrable f) (L : RealFourSpace →L[ℝ] RealFourSpace) (y : RealFourSpace) (μ : ℝ) (c : RealFourSpace) :
    massWeightedVariance f L y μ ≤ rescaledPairing f L y μ (bumpMul fun _ => 1) * rescaledPairing f L y μ (bumpMul fun w => ‖w - c‖ ^ 2) := by
  rw [rescaledPairing_norm_sub_sq_eq hf L y μ c]
  unfold massWeightedVariance
  simp only [Fin.sum_univ_four]
  set P0 := rescaledPairing f L y μ (bumpMul fun _ => 1)
  nlinarith [sq_nonneg (rescaledPairing f L y μ (bumpMul fun w => w 0) - c 0 * P0),
    sq_nonneg (rescaledPairing f L y μ (bumpMul fun w => w 1) - c 1 * P0),
    sq_nonneg (rescaledPairing f L y μ (bumpMul fun w => w 2) - c 2 * P0),
    sq_nonneg (rescaledPairing f L y μ (bumpMul fun w => w 3) - c 3 * P0)]

end EnergyConcentrationRescaling
end MonopoleEquations
