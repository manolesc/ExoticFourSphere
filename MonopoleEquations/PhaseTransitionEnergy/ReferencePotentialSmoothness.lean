import MonopoleEquations.PhaseTransitionEnergy.ReducedPotentialDecomposition
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CutoffPotentialFieldStrength

def imICLM : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun p => p.imI
    map_add' := fun p q => by simp
    map_smul' := fun c p => by simp }

@[simp] theorem imICLM_apply (p : ℍ) : imICLM p = p.imI := rfl

section
variable {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U)
include he

theorem contDiffOn_connectionFormICoeff : ContDiffOn ℝ ∞ e.connectionFormICoeff U :=
  contDiffOn_toLp fun j => imICLM.contDiff.comp_contDiffOn (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm j)

theorem contDiffOn_connectionFormJKPart : ContDiffOn ℝ ∞ e.connectionFormJKPart U :=
  contDiffOn_toLp fun j => (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm j).sub
    ((imICLM.contDiff.comp_contDiffOn (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm j)).smul contDiffOn_const)

theorem contDiffOn_scaledComplexGradient {f : RealFourSpace → ℝ} (hf : ContDiffOn ℝ ∞ f U) (c : ℝ) : ContDiffOn ℝ ∞ (e.scaledComplexGradient c f) U := by
  have hcov : ContDiffOn ℝ ∞ (covariantDeriv e (0 : Connection ℝ) f) U := contDiffOn_covariantDeriv he contDiffOn_const hf
  exact ((leftRightMulCLM (imaginaryUnits 0) 1).contDiff.comp_contDiffOn hcov).const_smul (-c)

theorem contDiffOn_selfDualConnectionPotential : ContDiffOn ℝ ∞ e.selfDualConnectionPotential U :=
  contDiffOn_toLp fun j => diagonalGaugeAlgebraCLM.contDiff.comp_contDiffOn (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm j)

theorem contDiffOn_reducedPotentialDifference {θ : RealFourSpace → RealFourSpace} (hθ : ContDiffOn ℝ ∞ θ U) : ContDiffOn ℝ ∞ (e.reducedPotentialDifference θ) U :=
  contDiffOn_toLp fun j => diagonalGaugeAlgebraCLM.contDiff.comp_contDiffOn
    ((((piLpProj ℝ j).contDiff.comp_contDiffOn hθ).smul contDiffOn_const).sub
      ((piLpProj ℍ j).contDiff.comp_contDiffOn (contDiffOn_connectionFormJKPart he)))

end

theorem differentiableAt_component {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {g : RealFourSpace → CotangentTensor W} {x : RealFourSpace}
    (hg : DifferentiableAt ℝ g x) (j : Fin 4) : DifferentiableAt ℝ (fun y => g y j) x :=
  (piLpProj W j).differentiableAt.comp x hg

theorem norm_cotangentTensor_le_two_mul {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (F : CotangentTensor W) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ i, ‖F i‖ ≤ K) : ‖F‖ ≤ 2 * K := by
  have h2 : ‖F‖ ^ 2 ≤ (2 * K) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i, ‖F i‖ ^ 2 ≤ ∑ _i : Fin 4, K ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
      _ = (2 * K) ^ 2 := by simp; ring
  nlinarith [norm_nonneg F]

end CutoffPotentialFieldStrength
end MonopoleEquations
