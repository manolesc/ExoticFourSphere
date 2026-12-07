import MonopoleEquations.ConnectionsAndCurvature.ParallelComplexStructureCurrents
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ConformalMetric

theorem conformalRescale_apply (e : Frame) (φ : RealFourSpace → ℝ) (x : RealFourSpace) : (e.conformalRescale φ) x = φ x • e x := rfl

theorem isTransition_conformalRescale {r s : ℕ} {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}
    {φ φ' : RealFourSpace → ℝ} (h : IsTransition e U e' U' ψ k) (hs : (e.conformalRescale φ).IsSmoothOn U)
    (hs' : (e'.conformalRescale φ').IsSmoothOn U') (hφ : ∀ x ∈ U, φ x = φ' (ψ x)) :
    IsTransition (e.conformalRescale φ) U (e'.conformalRescale φ') U' ψ k := by
  refine ⟨⟨hs, hs', h.isLocalIsometry.contDiffOn, h.isLocalIsometry.mapsTo, h.isLocalIsometry.norm_frameChange_apply, fun x hx => ?_⟩, h.contDiffOn, h.mem_unitary⟩
  rw [conformalRescale_apply, conformalRescale_apply, ContinuousLinearMap.comp_smul, h.isLocalIsometry.fderiv_comp_frame_eq x hx,
    ContinuousLinearMap.smul_comp, hφ x hx]

theorem transitionPotential_conformalRescale {r s : ℕ} (hC : MetricConformalChange) (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid r s)
    (A' : GaugePotential r s) (φ φ' : RealFourSpace → ℝ) (x : RealFourSpace) (h : φ x = φ' (ψ x)) :
    transitionPotential (e.conformalRescale φ) ψ k (fun y => φ' y • A' y) x = φ x • transitionPotential e ψ k A' x := by
  unfold transitionPotential gaugeTransform pullbackPotential
  ext i
  simp only [hC.directionalDeriv_conformalRescale, map_smul, smul_mul_assoc, h, PiLp.smul_apply, smul_sub]

theorem topologicalChargeDensity_smul {r s : ℕ} (f : GaugeFactor r s) (c : ℝ) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) :
    topologicalChargeDensity f (c • F) = c ^ 2 * topologicalChargeDensity f F := by
  unfold topologicalChargeDensity
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> ring

end ConformalMetric
end MonopoleEquations
