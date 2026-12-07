import MonopoleEquations.APrioriEstimates.CutoffRightHandSide
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace FibreCutoffPerturbation

variable {r s : ℕ}

theorem contDiffOn_fieldStrength {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fieldStrength e A) U := by
  have compA : ∀ q : Fin 4, ContDiffOn ℝ ∞ (fun y => A y q) U := fun q =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) q).contDiff.comp_contDiffOn hA
  unfold fieldStrength
  refine contDiffOn_toLp fun i => contDiffOn_toLp fun j => ?_
  exact (((he.contDiffOn_directionalDeriv (compA j) i).sub (he.contDiffOn_directionalDeriv (compA i) j)).add
    ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (compA i)).clm_apply (compA j))).sub
    (ContDiffOn.sum fun k _ => (he.contDiffOn_structureCoeff i j k).smul (compA k))

theorem integral_antiSelfDualFieldStrength_sq_ball_mono {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    {x : RealFourSpace} {ρ ρ' : ℝ} (hcb : closedBall x ρ ⊆ U) (hρ' : ρ' ≤ ρ) :
    (∫ y in ball x ρ', ‖antiSelfDualFieldStrength e A y‖ ^ 2 * e.volumeDensity y) ≤ ∫ y in ball x ρ, ‖antiSelfDualFieldStrength e A y‖ ^ 2 * e.volumeDensity y := by
  have hc : ContinuousOn (fun y => ‖antiSelfDualFieldStrength e A y‖ ^ 2 * e.volumeDensity y) (closedBall x ρ) := by
    have h1 : ContinuousOn (antiSelfDualFieldStrength e A) U := by
      unfold antiSelfDualFieldStrength
      exact (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp_continuousOn (contDiffOn_fieldStrength he hA).continuousOn
    exact ((h1.norm.pow 2).mul he.contDiffOn_volumeDensity.continuousOn).mono hcb
  have hi : IntegrableOn (fun y => ‖antiSelfDualFieldStrength e A y‖ ^ 2 * e.volumeDensity y) (ball x ρ) :=
    (hc.integrableOn_compact (isCompact_closedBall x ρ)).mono_set ball_subset_closedBall
  refine setIntegral_mono_set hi (ae_of_all _ fun y => ?_) (ball_subset_ball hρ').eventuallyLE
  unfold Frame.volumeDensity
  positivity

end FibreCutoffPerturbation
end MonopoleEquations
