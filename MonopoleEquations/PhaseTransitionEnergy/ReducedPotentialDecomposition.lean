import MonopoleEquations.PhaseTransitionEnergy.DiagonalGaugeAlgebraMap
import MonopoleEquations.ConnectionsAndCurvature.SelfDualConnectionForms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CutoffPotentialFieldStrength

theorem selfDualConnectionPotential_eq (e : Frame) : e.selfDualConnectionPotential = fun y => WithLp.toLp 2 fun k => diagonalGaugeAlgebraCLM (e.selfDualConnectionForm y k) := rfl

theorem reducedPotentialDifference_eq (e : Frame) (θ : RealFourSpace → RealFourSpace) :
    e.reducedPotentialDifference θ = fun y => WithLp.toLp 2 fun k => diagonalGaugeAlgebraCLM (θ y k • imaginaryUnits 0 - e.connectionFormJKPart y k) := rfl

theorem selfDualConnectionPotential_add_reducedPotentialDifference (e : Frame) (θ : RealFourSpace → RealFourSpace) (y : RealFourSpace) :
    e.selfDualConnectionPotential y + e.reducedPotentialDifference θ y = WithLp.toLp 2 fun k => (e.connectionFormICoeff y k + θ y k) • diagonalImagUnit := by
  ext1 k
  rw [diagonalImagUnit_eq]
  simp only [selfDualConnectionPotential_eq, reducedPotentialDifference_eq, PiLp.add_apply, ← map_add, ← map_smul]
  congr 1
  simp only [Frame.connectionFormJKPart, Frame.connectionFormICoeff, WithLp.ofLp_toLp, add_smul]
  abel

theorem selfDualConnectionForm_re (e : Frame) (y : RealFourSpace) (k : Fin 4) : (e.selfDualConnectionForm y k).re = 0 := by
  have h := congrArg (fun p : ℍ => p.re) (e.star_selfDualConnectionForm y k)
  simp at h
  linarith

theorem fieldStrength_selfDualConnectionPotential [Fact CurvatureOfInducedConnections] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U)
    (i j : Fin 4) : fieldStrength e e.selfDualConnectionPotential x i j = diagonalGaugeAlgebraCLM (e.selfDualCurvatureQuaternion x i j) := by
  have hd : ∀ k, DifferentiableAt ℝ (fun y => e.selfDualConnectionForm y k) x := fun k =>
    he.differentiableAt (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm k) hx
  rw [selfDualConnectionPotential_eq, fieldStrength_diagonalGaugeAlgebraCLM e hd (selfDualConnectionForm_re e x), ConnectionCurvatureIdentities.curvature_selfDualConnectionForm Fact.out he hx i j]

theorem antisymmetrize_covariantDeriv_apply (e : Frame) {c : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hc : DifferentiableAt ℝ c x) (i j : Fin 4) :
    antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) c x) i j = e.directionalDeriv i (fun y => c y j) x - e.directionalDeriv j (fun y => c y i) x -
      ∑ k, e.structureCoeff i j k x * c x k := by
  simp [antisymmetrize, cotangentTensorEntry, covariantDeriv, covariantDerivAlong, Connection.cotangentTensor]
  rw [Frame.directionalDeriv_piLp_apply hc, Frame.directionalDeriv_piLp_apply hc]
  have h : ∑ k, e.structureCoeff i j k x * c x k = ∑ k, e.connectionCoeff i j k x * c x k - ∑ k, e.connectionCoeff j i k x * c x k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [← Frame.connectionCoeff_sub_swap]; ring
  rw [h]
  ring

theorem directionalDeriv_smul_const (e : Frame) {φ : RealFourSpace → ℝ} {x : RealFourSpace} (hφ : DifferentiableAt ℝ φ x) (q : ℍ) (i : Fin 4) :
    e.directionalDeriv i (fun y => φ y • q) x = e.directionalDeriv i φ x • q := by
  rw [Frame.directionalDeriv_smul hφ (differentiableAt_const q)]
  simp [Frame.directionalDeriv]

theorem fieldStrength_add_reducedPotentialDifference (e : Frame) (θ : RealFourSpace → RealFourSpace) {x : RealFourSpace}
    (hc : DifferentiableAt ℝ (fun y => e.connectionFormICoeff y + θ y) x) (i j : Fin 4) :
    fieldStrength e (fun y => e.selfDualConnectionPotential y + e.reducedPotentialDifference θ y) x i j =
      antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + θ y) x) i j • diagonalImagUnit := by
  set c : RealFourSpace → RealFourSpace := fun y => e.connectionFormICoeff y + θ y with hcdef
  have hfun : (fun y => e.selfDualConnectionPotential y + e.reducedPotentialDifference θ y) =
      fun y => WithLp.toLp 2 fun k => diagonalGaugeAlgebraCLM (c y k • imaginaryUnits 0) := by
    funext y
    rw [selfDualConnectionPotential_add_reducedPotentialDifference]
    ext1 k
    simp [hcdef, diagonalImagUnit_eq, map_smul]
  have hck : ∀ k, DifferentiableAt ℝ (fun y => c y k) x := fun k =>
    (piLpProj ℝ k).differentiableAt.comp x hc
  have hd : ∀ k, DifferentiableAt ℝ (fun y => c y k • imaginaryUnits 0) x := fun k =>
    (hck k).smul_const (imaginaryUnits 0)
  have hre : ∀ k, (c x k • imaginaryUnits 0).re = 0 := fun k => by simp [imaginaryUnits]
  rw [hfun, fieldStrength_diagonalGaugeAlgebraCLM e hd hre, directionalDeriv_smul_const e (hck j), directionalDeriv_smul_const e (hck i),
    antisymmetrize_covariantDeriv_apply e hc, diagonalImagUnit_eq, ← map_smul]
  congr 1
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (c x j) (c x i), sub_self, add_zero]
  simp only [sub_smul, Finset.sum_smul, smul_smul]

end CutoffPotentialFieldStrength
end MonopoleEquations
