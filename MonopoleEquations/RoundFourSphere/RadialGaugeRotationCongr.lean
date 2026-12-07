import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.BubblingCompactness.GaugeCovariance
import MonopoleEquations.BubblingCompactness.FieldStrengthPullbackNaturality
import MonopoleEquations.BubblingCompactness.InversionPullbackConformality
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeRotation
variable {r s : ℕ}

theorem fieldStrength_congr (e : Frame) {A A' : GaugePotential r s} {U : Set RealFourSpace} (hU : IsOpen U) (h : EqOn A A' U) {x : RealFourSpace}
    (hx : x ∈ U) : fieldStrength e A x = fieldStrength e A' x := by
  have hd : ∀ i j, e.directionalDeriv i (fun y => A y j) x = e.directionalDeriv i (fun y => A' y j) x := fun i j =>
    GaugeTransformCovariance.directionalDeriv_congr_of_eqOn hU hx (fun y hy => by simp only [h hy]) i
  have hx' : A x = A' x := h hx
  simp only [fieldStrength, hd, hx']

theorem gaugeTransform_congr (e : Frame) (A : GaugePotential r s) {g g' : RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (hU : IsOpen U)
    (h : EqOn g g' U) {x : RealFourSpace} (hx : x ∈ U) : gaugeTransform e g A x = gaugeTransform e g' A x := by
  have hd : ∀ i, e.directionalDeriv i g x = e.directionalDeriv i g' x := fun i => GaugeTransformCovariance.directionalDeriv_congr_of_eqOn hU hx h i
  simp only [gaugeTransform, hd, h hx]

theorem pullbackPotential_pullbackPotential (A : GaugePotential r s) (ψ φ : RealFourSpace → RealFourSpace) (O O' : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (x : RealFourSpace) :
    pullbackPotential (pullbackPotential A ψ O) φ O' x = pullbackPotential A (ψ ∘ φ) (fun y => O (φ y) ∘L O' y) x := by
  refine PiLp.ext fun i => ?_
  simp only [pullbackPotential, QuaternionInversion.cotangentTensorMap_id_apply, Finset.smul_sum, smul_smul, Function.comp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, ← QuaternionInversion.sum_matrixEntry_mul_eq_matrixEntry_comp]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap 1 κ w a = κ (w a) := by
  fin_cases a <;> simp [selfDualTensorMap, conjImMatrix, Fin.sum_univ_three, imCoords, imaginaryUnits]

end RadialGaugeRotation
end MonopoleEquations
