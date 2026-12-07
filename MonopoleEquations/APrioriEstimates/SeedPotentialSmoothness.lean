import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace SeedPotentialFieldStrength

theorem complexStructure_apply (v : RealFourSpace) : complexStructure v = WithLp.toLp 2 ![-v 1, v 0, -v 3, v 2] := by
  ext m
  fin_cases m <;> simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem norm_complexStructure (v : RealFourSpace) : ‖complexStructure v‖ = ‖v‖ := by
  rw [complexStructure_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_four]
  ring

variable {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ}

theorem contDiffOn_apply_of_contDiffOn_piLp {ι W : Type} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {g : RealFourSpace → PiLp 2 (fun _ : ι => W)} (h : ContDiffOn ℝ ∞ g U) (j : ι) :
    ContDiffOn ℝ ∞ (fun y => g y j) U := contDiffOn_piLp_iff.mp h j

theorem contDiffOn_connectionFormICoeff (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.connectionFormICoeff U := by
  show ContDiffOn ℝ ∞ (fun y => (WithLp.toLp 2 fun i => (e.selfDualConnectionForm y i).imI : RealFourSpace)) U
  apply contDiffOn_toLp
  intro i
  have h1 : ContDiffOn ℝ ∞ (fun y => e.selfDualConnectionForm y i) U := (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm) i
  have h2 : (fun y => (e.selfDualConnectionForm y i).imI) = fun y => ⟪imaginaryUnits 0, e.selfDualConnectionForm y i⟫ := by
    funext y; rw [← QuaternionicConnectionTensor.imCoords_eq_inner]; simp [imCoords]
  rw [h2]
  exact contDiffOn_const.inner ℝ h1

theorem contDiffOn_covariantDeriv_zero (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (covariantDeriv e (0 : Connection ℝ) f) U := contDiffOn_covariantDeriv he contDiffOn_const hf

theorem contDiffOn_quarterComplexGradient (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (quarterComplexGradient e f) U := by
  show ContDiffOn ℝ ∞ (fun x => (-(1 / 4 : ℝ)) • leftRightMulCLM (imaginaryUnits 0) 1 (covariantDeriv e (0 : Connection ℝ) f x)) U
  exact ((leftRightMulCLM (imaginaryUnits 0) 1).contDiff.comp_contDiffOn (contDiffOn_covariantDeriv_zero he hf)).const_smul _

theorem contDiffOn_connectionFormICoeff_add_quarterComplexGradient (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun y => e.connectionFormICoeff y + quarterComplexGradient e f y) U := (contDiffOn_connectionFormICoeff he).add (contDiffOn_quarterComplexGradient he hf)

theorem contDiffOn_quarterTwistSelfDualCurvature (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (quarterTwistSelfDualCurvature e f) U := by
  have hT : ContDiffOn ℝ ∞ (Connection.cotangentTensor (0 : Connection ℝ) e) U := contDiffOn_cotangentTensor he contDiffOn_const
  show ContDiffOn ℝ ∞ (fun x => (selfDualComponents ℝ ∘L antisymmetrize ℝ)
    (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + quarterComplexGradient e f y) x)) U
  exact (selfDualComponents ℝ ∘L antisymmetrize ℝ).contDiff.comp_contDiffOn (contDiffOn_covariantDeriv he hT (contDiffOn_connectionFormICoeff_add_quarterComplexGradient he hf))

theorem contDiffOn_connectionFormJKPart (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.connectionFormJKPart U := by
  show ContDiffOn ℝ ∞ (fun x => (WithLp.toLp 2 fun i => e.selfDualConnectionForm x i - e.connectionFormICoeff x i • imaginaryUnits 0 : CotangentTensor ℍ)) U
  apply contDiffOn_toLp
  intro i
  exact ((contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm) i).sub ((contDiffOn_apply_of_contDiffOn_piLp (contDiffOn_connectionFormICoeff he) i).smul contDiffOn_const)

theorem contDiffOn_seedPotential (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (seedPotential e f) U := by
  show ContDiffOn ℝ ∞ (fun x => (WithLp.toLp 2 fun i => (e.connectionFormICoeff x i + quarterComplexGradient e f x i) • diagonalImagUnit : CotangentTensor RankTwoGaugeAlgebra)) U
  apply contDiffOn_toLp
  intro i
  exact ((contDiffOn_apply_of_contDiffOn_piLp (contDiffOn_connectionFormICoeff he) i).add (contDiffOn_apply_of_contDiffOn_piLp (contDiffOn_quarterComplexGradient he hf) i)).smul contDiffOn_const

end SeedPotentialFieldStrength
end MonopoleEquations
