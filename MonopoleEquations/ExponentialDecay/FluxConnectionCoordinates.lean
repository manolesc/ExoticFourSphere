import MonopoleEquations.ExponentialDecay.FluxBound
import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
import MonopoleEquations.RadialAndCylinderGauges.BranchedExtensionAndTypes
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace FluxCutoffIntegration
open PlanarFieldEquations

theorem bracket_apply_inr (ξ η : GaugeAlgebra) (b : Fin 2) : InfinitesimalGaugeAlgebra.bracket ξ η (.inr b) = 0 := by
  simp [InfinitesimalGaugeAlgebra.bracket, InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, mul_comm]

theorem torusVector_inr_zero (y : Fin 4 → ℝ) : torusVector y (.inr 0) = y 2 := by
  simp [torusVector, InfinitesimalGaugeAlgebra.basisVector]

theorem torusVector_inr_one (y : Fin 4 → ℝ) : torusVector y (.inr 1) = y 3 := by
  simp [torusVector, InfinitesimalGaugeAlgebra.basisVector]

def connectionCoord (i : Fin 4) (α : GaugeAlgebraBasisIndex 2 2) : FieldSpace →L[ℝ] ℝ :=
  EuclideanSpace.proj α ∘L piLpProj GaugeAlgebra i ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace

theorem connectionCoord_apply (i : Fin 4) (α : GaugeAlgebraBasisIndex 2 2) (v : FieldSpace) : connectionCoord i α v = v.fst i α := rfl

theorem abs_fst_apply_le_norm (i : Fin 4) (α : GaugeAlgebraBasisIndex 2 2) (v : FieldSpace) : |v.fst i α| ≤ ‖v‖ := by
  calc |v.fst i α| = ‖v.fst i α‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖v.fst i‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖v.fst‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖v‖ := WithLp.norm_fst_le _ _

theorem derivAlongReal_continuousLinearMap_comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    derivAlongReal (fun x => L (f x)) z = L (derivAlongReal f z) := by
  simp only [derivAlongReal]; rw [show (fun x => L (f x)) = L ∘ f from rfl, (L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]; rfl

theorem derivAlongImag_continuousLinearMap_comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    derivAlongImag (fun x => L (f x)) z = L (derivAlongImag f z) := by
  simp only [derivAlongImag]; rw [show (fun x => L (f x)) = L ∘ f from rfl, (L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]; rfl

theorem potentialRe_add (m : WarpedMetric) (c v : ℂ → FieldSpace) (z : ℂ) : potentialRe m (c + v) z = potentialRe m c z + potentialRe m v z := by
  simp [potentialRe, WithLp.add_fst, smul_add]

theorem potentialIm_add (m : WarpedMetric) (c v : ℂ → FieldSpace) (z : ℂ) : potentialIm m (c + v) z = potentialIm m c z + potentialIm m v z := by
  simp [potentialIm, WithLp.add_fst, smul_add]

theorem abs_le_half_weighted_sq_add_div {a W t : ℝ} (hW : 0 < W) (ht : 0 < t) : |a| ≤ (W * a ^ 2 / t + t / W) / 2 := by
  have h : 2 * |a| * W * t ≤ W ^ 2 * a ^ 2 + t ^ 2 := by
    nlinarith [sq_nonneg (W * |a| - t), sq_abs a]
  rw [div_add_div _ _ ht.ne' hW.ne', le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
  nlinarith

theorem two_mul_le_mul_sq_add_inv {a W : ℝ} (hW : 0 < W) : 2 * a ≤ W * a ^ 2 + 1 / W := by
  have h : 2 * a * W ≤ W ^ 2 * a ^ 2 + 1 := by nlinarith [sq_nonneg (W * a - 1)]
  rw [← sub_nonneg]
  have : W * a ^ 2 + 1 / W - 2 * a = (W ^ 2 * a ^ 2 + 1 - 2 * a * W) / W := by field_simp
  rw [this]; exact div_nonneg (by linarith) hW.le

end FluxCutoffIntegration
end MonopoleEquations
