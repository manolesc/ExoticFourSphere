import MonopoleEquations.BubbleTreeModels.RescaledIntegrandIdentity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem contDiff_rescalingMap (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) : ContDiff ℝ ∞ (rescalingMap e z lam pq) := by
  have : rescalingMap e z lam pq = fun y => z + (lam • (e z ∘L leftRightMulCLM (star pq.1) (star pq.2))) y := by
    funext y; exact rescalingMap_apply e z lam pq y
  rw [this]
  exact contDiff_const.add (ContinuousLinearMap.contDiff _)

theorem rescaledFrame_isSmoothOn [Fact LeftRightMulIsDoubleCover] {e : Frame} {U W : Set RealFourSpace} (he : e.IsSmoothOn U) (hW : IsOpen W) {z : RealFourSpace}
    {lam : ℝ} {pq : ℍ × ℍ} (h1 : ‖pq.1‖ = 1) (h2 : ‖pq.2‖ = 1) (hz : (e z).IsInvertible)
    (hmap : MapsTo (rescalingMap e z lam pq) W U) : (rescaledFrame e z lam pq).IsSmoothOn W := by
  have hO := isInvertible_leftRightMulCLM (p := star pq.1) (q := star pq.2) (by rw [norm_star, h1]) (by rw [norm_star, h2])
  refine ⟨hW, ?_, fun y hy => ?_⟩
  · have hc : ContDiffOn ℝ ∞ (fun y => e (rescalingMap e z lam pq y)) W :=
      he.contDiffOn.comp (contDiff_rescalingMap e z lam pq).contDiffOn hmap
    exact contDiffOn_const.clm_comp (hc.clm_comp contDiffOn_const)
  · exact (hz.comp hO).inverse.comp ((he.isInvertible _ (hmap hy)).comp hO)

theorem contDiffOn_rescaledPotential {e : Frame} {U W : Set RealFourSpace} {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) {z : RealFourSpace} {lam : ℝ}
    {pq : ℍ × ℍ} (hmap : MapsTo (rescalingMap e z lam pq) W U) : ContDiffOn ℝ ∞ (rescaledPotential e A z lam pq) W := by
  have h : ContDiffOn ℝ ∞ (fun y => A (rescalingMap e z lam pq y)) W :=
    hA.comp (contDiff_rescalingMap e z lam pq).contDiffOn hmap
  have h2 := ((pullbackTensorMap (leftRightMulCLM (star pq.1) (star pq.2)) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s))).contDiff.comp_contDiffOn h).const_smul lam
  refine h2.congr fun y _ => ?_
  simp [rescaledPotential, pullbackPotential]

variable (P : QuaternionicRepresentation r s V)

theorem continuousOn_smul_quaternionMul_comp_rescalingMap (hP : P.IsQuaternionicUnitary) {e : Frame} {U W : Set RealFourSpace} {χ : RealFourSpace → V} (hχ : ContinuousOn χ U) {z : RealFourSpace}
    {lam : ℝ} {pq : ℍ × ℍ} (hmap : MapsTo (rescalingMap e z lam pq) W U) :
    ContinuousOn (fun y => lam ^ 2 • P.quaternionMul pq.2 (χ (rescalingMap e z lam pq y))) W := by
  have h : ContinuousOn (fun y => χ (rescalingMap e z lam pq y)) W :=
    hχ.comp (contDiff_rescalingMap e z lam pq).continuous.continuousOn hmap
  exact ((P.quaternionMul pq.2).continuous.comp_continuousOn h).const_smul _

theorem integral_sq_norm_rescaled_le [Fact LeftRightMulIsDoubleCover] (hP : P.IsQuaternionicUnitary) (e : Frame) (zv : RealFourSpace) {lam : ℝ} (hlam : 0 < lam) (S : ℍ × ℍ)
    (h1 : ‖S.1‖ = 1) (h2 : ‖S.2‖ = 1) (hz : (e zv).IsInvertible) {rt β : RealFourSpace → ℝ} {χ : RealFourSpace → V}
    (hH : Integrable (fun x => rt x ^ 2 * ‖χ x‖ ^ 2)) (hβ01 : ∀ y, 0 ≤ β y ∧ β y ≤ 1)
    (hβrt : ∀ y, β y ≠ 0 → rt (rescalingMap e zv lam S y) = 1)
    (hint : Integrable (fun y => β y ^ 2 * ‖lam ^ 2 • P.quaternionMul S.2 (χ (rescalingMap e zv lam S y))‖ ^ 2)) :
    ∫ y, β y ^ 2 * ‖lam ^ 2 • P.quaternionMul S.2 (χ (rescalingMap e zv lam S y))‖ ^ 2 ≤
      |(e zv).det|⁻¹ * ∫ x, rt x ^ 2 * ‖χ x‖ ^ 2 := by
  have hO1 : ‖star S.1‖ = 1 := by rw [norm_star, h1]
  have hO2 : ‖star S.2‖ = 1 := by rw [norm_star, h2]
  obtain ⟨hi, he⟩ := ChartCutoffEstimates.integrable_integral_comp_rescaled_affine hH zv hlam (e zv) (leftRightMulCLM (star S.1) (star S.2))
    (ChartCutoffEstimates.det_ne_zero_of_isInvertible hz) (ChartCutoffEstimates.det_leftRightMulCLM_eq_one hO1 hO2) 1
  have hpt : ∀ y, β y ^ 2 * ‖lam ^ 2 • P.quaternionMul S.2 (χ (rescalingMap e zv lam S y))‖ ^ 2 ≤
      lam ^ 4 * 1 * (fun x => rt x ^ 2 * ‖χ x‖ ^ 2)
        (zv + (lam • ((e zv) ∘L leftRightMulCLM (star S.1) (star S.2))) y) := by
    intro y
    rw [← rescalingMap_apply]
    simp only
    rw [norm_smul, ChartCutoffEstimates.norm_quaternionAction_apply_of_norm_eq_one hP h2, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ lam ^ 2)]
    by_cases hb : β y = 0
    · rw [hb]
      have : 0 ≤ lam ^ 4 * 1 * (rt (rescalingMap e zv lam S y) ^ 2 * ‖χ (rescalingMap e zv lam S y)‖ ^ 2) := by positivity
      simpa using this
    rw [hβrt y hb]
    have := hβ01 y
    have hb2 : β y ^ 2 ≤ 1 := by nlinarith
    have h0 : 0 ≤ (lam ^ 2 * ‖χ (rescalingMap e zv lam S y)‖) ^ 2 := sq_nonneg _
    nlinarith
  calc ∫ y, β y ^ 2 * ‖lam ^ 2 • P.quaternionMul S.2 (χ (rescalingMap e zv lam S y))‖ ^ 2
      ≤ ∫ y, lam ^ 4 * 1 * (fun x => rt x ^ 2 * ‖χ x‖ ^ 2)
        (zv + (lam • ((e zv) ∘L leftRightMulCLM (star S.1) (star S.2))) y) := integral_mono hint hi hpt
    _ = _ := by rw [he, one_mul]

end SampleFunctionalConvergence
end MonopoleEquations
