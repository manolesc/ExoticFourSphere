import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
import MonopoleEquations.ConnectionsAndCurvature.ChartIntegrationProperties
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ChartLocalizationBounds

theorem covariantDeriv_zero_congr {e : Frame} {u v : RealFourSpace → ℝ} {x : RealFourSpace} (h : u =ᶠ[𝓝 x] v) :
    covariantDeriv e (0 : Connection ℝ) u x = covariantDeriv e (0 : Connection ℝ) v x := by
  simp only [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem covariantDeriv_zero_of_eventuallyEq_const {e : Frame} {u : RealFourSpace → ℝ} {x : RealFourSpace} {c : ℝ} (h : u =ᶠ[𝓝 x] fun _ => c) :
    covariantDeriv e (0 : Connection ℝ) u x = 0 := by
  rw [covariantDeriv_zero_congr h]
  ext i
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv]

theorem norm_covariantDeriv_zero_le {e : Frame} {u : RealFourSpace → ℝ} {C : ℝ} (hC : 0 ≤ C) (he : ‖e 0‖ ≤ C)
    (hu : ‖fderiv ℝ u 0‖ ≤ C) : ‖covariantDeriv e (0 : Connection ℝ) u 0‖ ≤ 2 * C ^ 2 := by
  have hi : ∀ i, ‖covariantDeriv e (0 : Connection ℝ) u 0 i‖ ≤ C * C := by
    intro i
    have h1 : covariantDeriv e (0 : Connection ℝ) u 0 i = fderiv ℝ u 0 (e 0 (EuclideanSpace.single i 1)) := by
      simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, Frame.basisVector]
    rw [h1]
    calc ‖fderiv ℝ u 0 (e 0 (EuclideanSpace.single i 1))‖
        ≤ ‖fderiv ℝ u 0‖ * ‖e 0 (EuclideanSpace.single i 1)‖ := (fderiv ℝ u 0).le_opNorm _
      _ ≤ C * (‖e 0‖ * ‖(EuclideanSpace.single i (1 : ℝ) : RealFourSpace)‖) :=
          mul_le_mul hu ((e 0).le_opNorm _) (norm_nonneg _) hC
      _ ≤ C * C := by
          rw [EuclideanSpace.norm_single, norm_one, mul_one]
          exact mul_le_mul_of_nonneg_left he hC
  rw [EuclideanSpace.norm_eq]
  rw [Real.sqrt_le_left (by positivity)]
  calc ∑ i, ‖covariantDeriv e (0 : Connection ℝ) u 0 i‖ ^ 2 ≤ ∑ _i : Fin 4, (C * C) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) 2
    _ = (2 * C ^ 2) ^ 2 := by simp; ring

end ChartLocalizationBounds
end MonopoleEquations
