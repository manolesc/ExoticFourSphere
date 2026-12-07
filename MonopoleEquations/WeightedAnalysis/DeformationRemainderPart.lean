import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.VariationDerivatives
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace NormalizedDeformationOperator
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

section
variable (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ)
include hD

theorem remainderPart_eq [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] {z : ℂ} (hz : z ∈ originComplement) : D.remainderPart s z = lengthScale z • ∑ j, symbol j ∘L fieldDiagonal
    (partialLogDeriv (connectionVariationWeight D s) z j + (partialLogDeriv (D.warpedMetricAt s).firstFiberWarp z j + partialLogDeriv (D.warpedMetricAt s).secondFiberWarp z j) / 2 - partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j)
    (partialLogDeriv (D.fiberConnectionWeight s) z j + (partialLogDeriv (D.warpedMetricAt s).firstFiberWarp z j + partialLogDeriv (D.warpedMetricAt s).secondFiberWarp z j) / 2 - partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j)
    (partialLogDeriv (D.spinorWeight s) z j + (fderiv ℝ (D.warpedMetricAt s).logConformalFactor z (coordDirection j) + (partialLogDeriv (D.warpedMetricAt s).firstFiberWarp z j + partialLogDeriv (D.warpedMetricAt s).secondFiberWarp z j)) / 2 -
      partialLogDeriv (modelWeight 0) z j) := by
  obtain ⟨hσ, hP, hQ⟩ := differentiableAt_of_isSmoothPositiveOn (warpedMetricAt_isSmoothPositiveOn D hD s) hz
  obtain ⟨P1, Q1⟩ := one_le_fiberWarps D hD s z
  have P0 : (D.warpedMetricAt s).firstFiberWarp z ≠ 0 := by linarith
  have Q0 : (D.warpedMetricAt s).secondFiberWarp z ≠ 0 := by linarith
  have hW : (D.warpedMetricAt s).fiberWarpProduct = fun x => (D.warpedMetricAt s).firstFiberWarp x * (D.warpedMetricAt s).secondFiberWarp x := rfl
  have hWd : DifferentiableAt ℝ (D.warpedMetricAt s).fiberWarpProduct z := by rw [hW]; exact hP.mul hQ
  have Wp : 0 < (D.warpedMetricAt s).fiberWarpProduct z := by rw [hW]; exact mul_pos (by linarith) (by linarith)
  have hdW : ∀ j, partialLogDeriv (D.warpedMetricAt s).fiberWarpProduct z j = partialLogDeriv (D.warpedMetricAt s).firstFiberWarp z j + partialLogDeriv (D.warpedMetricAt s).secondFiberWarp z j := by
    intro j; rw [hW]; exact partialLogDeriv_mul hP hQ P0 Q0 j
  have hs : DifferentiableAt ℝ (fun x => √((D.warpedMetricAt s).fiberWarpProduct x)) z := hWd.sqrt Wp.ne'
  have s0 : √((D.warpedMetricAt s).fiberWarpProduct z) ≠ 0 := (Real.sqrt_pos.2 Wp).ne'
  have hEW : DifferentiableAt ℝ (fun x => Real.exp ((D.warpedMetricAt s).logConformalFactor x) * (D.warpedMetricAt s).fiberWarpProduct x) z := hσ.exp.mul hWd
  have EWp : 0 < Real.exp ((D.warpedMetricAt s).logConformalFactor z) * (D.warpedMetricAt s).fiberWarpProduct z := mul_pos (Real.exp_pos _) Wp
  have hs' : DifferentiableAt ℝ (fun x => √(Real.exp ((D.warpedMetricAt s).logConformalFactor x) * (D.warpedMetricAt s).fiberWarpProduct x)) z := hEW.sqrt EWp.ne'
  have s0' : √(Real.exp ((D.warpedMetricAt s).logConformalFactor z) * (D.warpedMetricAt s).fiberWarpProduct z) ≠ 0 := (Real.sqrt_pos.2 EWp).ne'
  obtain ⟨⟨fa, fa0⟩, ⟨fh, fh0⟩, ⟨ff, ff0⟩, -⟩ := weights_differentiableAt_and_ne_zero D hD s hz
  have hwd : ∀ a, DifferentiableAt ℝ (modelWeight a) z ∧ modelWeight a z ≠ 0 := fun a =>
    ⟨differentiableAt_of_isWeight (modelWeight_isWeight a) hz, ((modelWeight_isWeight a).pos z hz).ne'⟩
  unfold CouplingPath.remainderPart
  congr 1; refine Finset.sum_congr rfl (fun j _ => ?_); congr 2
  · have hm : DifferentiableAt ℝ (fun x => connectionVariationWeight D s x * √((D.warpedMetricAt s).fiberWarpProduct x)) z := fa.mul hs
    have h1 := partialLogDeriv_div hm (hwd (1 / 10 - 1 / 2)).1 (mul_ne_zero fa0 s0) (hwd _).2 j
    have h2 := partialLogDeriv_mul fa hs fa0 s0 j
    have h3 := partialLogDeriv_sqrt hWd Wp j
    unfold connectionVariationWeight at h1 h2 ⊢
    rw [h1, h2, h3, hdW]
  · have hm : DifferentiableAt ℝ (fun x => D.fiberConnectionWeight s x * √((D.warpedMetricAt s).fiberWarpProduct x)) z := fh.mul hs
    have h1 := partialLogDeriv_div hm (hwd (1 / 2 - 1 / 10)).1 (mul_ne_zero fh0 s0) (hwd _).2 j
    have h2 := partialLogDeriv_mul fh hs fh0 s0 j
    have h3 := partialLogDeriv_sqrt hWd Wp j
    rw [h1, h2, h3, hdW]
  · have hm : DifferentiableAt ℝ (fun x => D.spinorWeight s x * √(Real.exp ((D.warpedMetricAt s).logConformalFactor x) * (D.warpedMetricAt s).fiberWarpProduct x)) z :=
      ff.mul hs'
    have h1 := partialLogDeriv_div hm (hwd 0).1 (mul_ne_zero ff0 s0') (hwd _).2 j
    have h2 := partialLogDeriv_mul ff hs' ff0 s0' j
    have h3 := partialLogDeriv_sqrt hEW EWp j
    have h4 := partialLogDeriv_mul hσ.exp hWd (Real.exp_pos _).ne' Wp.ne' j
    have h5 := partialLogDeriv_exp hσ j
    rw [h1, h2, h3, h4, h5, hdW]

end

theorem slowWeight_smul_firstOrderOperator_eq (D : CouplingPath) (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) : slowWeight z • firstOrderOperator symbol (D.modelCoefficient s) u z =
    slowWeight z • (lengthScale z • ∑ i, symbol i (fderiv ℝ u z (coordDirection i)) + lengthScale z • ∑ j, symbol j ((fieldInfinitesimalAction (D.basePotential s z j) +
      fieldDiagonal (partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j) (partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j) (partialLogDeriv (modelWeight 0) z j)) (u z)) +
      D.fiberDirectionPart s z (u z) + D.remainderPart s z (u z)) + (slowWeight z * lengthScale z ^ D.coneExponentAt s * (1 - diskCutoff z)) • D.massTerm (u z) := by
  simp only [firstOrderOperator, CouplingPath.modelCoefficient, CouplingPath.symmetricModelPart, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  module

end NormalizedDeformationOperator
end MonopoleEquations
