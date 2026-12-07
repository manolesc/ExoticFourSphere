import MonopoleEquations.RoundFourSphere.ClutchedBundleStatements
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.ConnectionsAndCurvature.ClutchedBundleRoundMetric
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RoundSphereClutching
variable {r s : ℕ}

theorem constantCurvatureModels : ConstantCurvatureModels := @Fact.out ConstantCurvatureModels _
theorem metricConformalChange : MetricConformalChange := @Fact.out MetricConformalChange _
theorem gaugeConformalChange : GaugeConformalChange := @Fact.out GaugeConformalChange _

theorem roundConformalFactor_pos (y : RealFourSpace) : 0 < roundConformalFactor y := by unfold roundConformalFactor; positivity
theorem roundConformalFactor_ne_zero (y : RealFourSpace) : roundConformalFactor y ≠ 0 := (roundConformalFactor_pos y).ne'
theorem contDiff_roundConformalFactor : ContDiff ℝ ∞ roundConformalFactor := by
  show ContDiff ℝ ∞ (fun y : RealFourSpace => (1 + ‖y‖ ^ 2) / 2)
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).div_const _
theorem contDiff_inv_roundConformalFactor : ContDiff ℝ ∞ (fun y => (roundConformalFactor y)⁻¹) := contDiff_roundConformalFactor.inv roundConformalFactor_ne_zero
theorem stereographicSphere_eq_conformalRescale_flat : Frame.stereographicSphere = Frame.flat.conformalRescale roundConformalFactor := rfl
theorem roundConformalFactor_quaternionNegInv_mul_norm_sq {y : RealFourSpace} (hy : y ≠ 0) : roundConformalFactor (quaternionNegInv y) * ‖y‖ ^ 2 = roundConformalFactor y := by
  have h := ClutchingConstruction.norm_quaternionNegInv constantCurvatureModels y
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  simp only [roundConformalFactor, h]
  field_simp
  ring

theorem cotangentTensorMap_smul_left {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (c : ℝ) (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W')
    (w : CotangentTensor W) : pullbackTensorMap (c • O) κ w = c • pullbackTensorMap O κ w := by
  ext i
  simp [cotangentTensorMap_apply, Finset.smul_sum, smul_smul]

theorem gaugeTransform_apply_congr {e : Frame} {g : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {x : RealFourSpace} (h : A x = A' x) :
    gaugeTransform e g A x = gaugeTransform e g A' x := by
  simp only [gaugeTransform, h]

theorem gaugeTransform_conformalRescale_flat (f : RealFourSpace → ℝ) (g : RealFourSpace → GaugeAmbientAlgebra r s) (A : GaugePotential r s) (x : RealFourSpace) :
    gaugeTransform (Frame.flat.conformalRescale f) g (fun z => f z • A z) x = f x • gaugeTransform Frame.flat g A x := by
  ext i
  simp [gaugeTransform, metricConformalChange.directionalDeriv_conformalRescale, smul_mul_assoc, map_smul, smul_sub]

theorem transitionPotential_sub (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid r s) (A A' : GaugePotential r s) (x : RealFourSpace) :
    transitionPotential e ψ k A x - transitionPotential e ψ k A' x =
      pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (A (ψ x) - A' (ψ x)) := by
  ext i
  simp [transitionPotential, gaugeTransform, pullbackPotential, cotangentTensorMap_apply, Finset.sum_sub_distrib, smul_sub]

theorem gaugeTransform_pullbackPotential_add (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) (A B : GaugePotential r s) (ψ : RealFourSpace → RealFourSpace)
    (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (x : RealFourSpace) :
    gaugeTransform e g (pullbackPotential (fun z => A z + B z) ψ O) x =
      gaugeTransform e g (pullbackPotential A ψ O) x + pullbackTensorMap (O x) (InfinitesimalGaugeAlgebra.adjointAction (g x)) (B (ψ x)) := by
  ext i
  simp [gaugeTransform, pullbackPotential, cotangentTensorMap_apply, Finset.sum_add_distrib, smul_add]
  abel

end RoundSphereClutching
end MonopoleEquations
