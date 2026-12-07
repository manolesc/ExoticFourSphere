import MonopoleEquations.NeckSplicingLimits.AffineChartForest
import Mathlib
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeMeasureConvergence

lemma finrank_realFourSpace : Module.finrank ℝ RealFourSpace = 4 := by simp

lemma integral_comp_affineRescale (f : RealFourSpace → ℝ) (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) (hlam : 0 < lam) (hL : L.det ≠ 0) :
    ∫ y, f (affineRescale z lam L y) = (lam ^ 4 * |L.det|)⁻¹ * ∫ x, f x := by
  set A : RealFourSpace →L[ℝ] RealFourSpace := lam • L with hAdef
  have hA : LinearMap.det (A : RealFourSpace →ₗ[ℝ] RealFourSpace) = lam ^ 4 * L.det := by
    rw [hAdef, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_realFourSpace]
  have hA0 : LinearMap.det (A : RealFourSpace →ₗ[ℝ] RealFourSpace) ≠ 0 := by rw [hA]; positivity
  have h1 : ∫ y, f (affineRescale z lam L y) = ∫ y, (fun x => f (z + x)) (A y) := by
    simp [affineRescale, A]
  rw [h1]
  have hme : MeasurableEmbedding (A : RealFourSpace → RealFourSpace) :=
    ((A : RealFourSpace →ₗ[ℝ] RealFourSpace).equivOfDetNeZero hA0).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have h2 := hme.integral_map (μ := volume) (fun x => f (z + x))
  rw [← h2, show (A : RealFourSpace → RealFourSpace) = ((A : RealFourSpace →ₗ[ℝ] RealFourSpace) : RealFourSpace → RealFourSpace) from rfl,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hA0, integral_smul_measure,
    integral_add_left_eq_self (fun x => f x) z, hA]
  rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, abs_mul, abs_of_pos (by positivity : 0 < lam ^ 4)]
  rfl

end BubbleTreeMeasureConvergence
end MonopoleEquations
