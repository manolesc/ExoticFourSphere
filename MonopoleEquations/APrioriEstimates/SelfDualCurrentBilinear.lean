import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedCurrentDivergence

def infinitesimalActionTensor (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) : CotangentTensor RepresentationSpace := WithLp.toLp 2 fun i => bifundamentalDoubletFirstRep.infinitesimalAction (a i) v

@[simp] theorem infinitesimalActionTensor_apply (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) (i : Fin 4) : infinitesimalActionTensor a v i = bifundamentalDoubletFirstRep.infinitesimalAction (a i) v := rfl

def selfDualCurrentSum (B : CotangentTensor RepresentationSpace) (v : RepresentationSpace) : RealFourSpace := bifundamentalDoubletFirstRep.selfDualCurrent 0 B v + (bifundamentalDoubletFirstRep.selfDualCurrent 1 B v + bifundamentalDoubletFirstRep.selfDualCurrent 2 B v)

theorem selfDualCurrent_add_left (b : Fin 3) (B B' : CotangentTensor RepresentationSpace) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.selfDualCurrent b (B + B') v = bifundamentalDoubletFirstRep.selfDualCurrent b B v + bifundamentalDoubletFirstRep.selfDualCurrent b B' v := by
  ext i; simp [QuaternionicRepresentation.selfDualCurrent, inner_add_left, mul_add, Finset.sum_add_distrib]

theorem selfDualCurrent_smul_left (b : Fin 3) (c : ℝ) (B : CotangentTensor RepresentationSpace) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.selfDualCurrent b (c • B) v = c • bifundamentalDoubletFirstRep.selfDualCurrent b B v := by
  ext i; simp [QuaternionicRepresentation.selfDualCurrent, inner_smul_left, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

theorem selfDualCurrent_add_right (b : Fin 3) (B : CotangentTensor RepresentationSpace) (v v' : RepresentationSpace) :
    bifundamentalDoubletFirstRep.selfDualCurrent b B (v + v') = bifundamentalDoubletFirstRep.selfDualCurrent b B v + bifundamentalDoubletFirstRep.selfDualCurrent b B v' := by
  ext i; simp [QuaternionicRepresentation.selfDualCurrent, inner_add_right, mul_add, Finset.sum_add_distrib]

theorem selfDualCurrent_smul_right (b : Fin 3) (c : ℝ) (B : CotangentTensor RepresentationSpace) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.selfDualCurrent b B (c • v) = c • bifundamentalDoubletFirstRep.selfDualCurrent b B v := by
  ext i; simp [QuaternionicRepresentation.selfDualCurrent, inner_smul_right, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

def selfDualCurrentBilinear (b : Fin 3) : CotangentTensor RepresentationSpace →ₗ[ℝ] RepresentationSpace →ₗ[ℝ] RealFourSpace :=
  LinearMap.mk₂ ℝ (fun B v => bifundamentalDoubletFirstRep.selfDualCurrent b B v) (selfDualCurrent_add_left b) (selfDualCurrent_smul_left b) (selfDualCurrent_add_right b)
    (selfDualCurrent_smul_right b)

theorem currentDivergenceError_add_left (b : Fin 3) (κ : CotangentTensor ℍ) (B B' : CotangentTensor RepresentationSpace) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.currentDivergenceError b κ (B + B') v = bifundamentalDoubletFirstRep.currentDivergenceError b κ B v + bifundamentalDoubletFirstRep.currentDivergenceError b κ B' v := by
  simp [QuaternionicRepresentation.currentDivergenceError, inner_add_left, mul_add, Finset.sum_add_distrib]

theorem currentDivergenceError_smul_left (b : Fin 3) (κ : CotangentTensor ℍ) (c : ℝ) (B : CotangentTensor RepresentationSpace) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.currentDivergenceError b κ (c • B) v = c • bifundamentalDoubletFirstRep.currentDivergenceError b κ B v := by
  simp [QuaternionicRepresentation.currentDivergenceError, inner_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem currentDivergenceError_add_right (b : Fin 3) (κ : CotangentTensor ℍ) (B : CotangentTensor RepresentationSpace) (v v' : RepresentationSpace) :
    bifundamentalDoubletFirstRep.currentDivergenceError b κ B (v + v') = bifundamentalDoubletFirstRep.currentDivergenceError b κ B v + bifundamentalDoubletFirstRep.currentDivergenceError b κ B v' := by
  simp [QuaternionicRepresentation.currentDivergenceError, inner_add_right, mul_add, Finset.sum_add_distrib]

theorem currentDivergenceError_smul_right (b : Fin 3) (κ : CotangentTensor ℍ) (c : ℝ) (B : CotangentTensor RepresentationSpace) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.currentDivergenceError b κ B (c • v) = c • bifundamentalDoubletFirstRep.currentDivergenceError b κ B v := by
  simp [QuaternionicRepresentation.currentDivergenceError, inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

def currentDivergenceErrorBilinear (b : Fin 3) (κ : CotangentTensor ℍ) : CotangentTensor RepresentationSpace →ₗ[ℝ] RepresentationSpace →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun B v => bifundamentalDoubletFirstRep.currentDivergenceError b κ B v) (currentDivergenceError_add_left b κ) (currentDivergenceError_smul_left b κ)
    (currentDivergenceError_add_right b κ) (currentDivergenceError_smul_right b κ)

def mixedSignCombination {M : Type*} [AddCommGroup M] [Module ℝ M] (F : ℝ → ℝ → M) : M :=
  F 1 1 - F 1 (-1) - F (-1) 1 + F (-1) (-1)

theorem mixedSignCombination_bilinear_eq {M : Type*} [AddCommGroup M] [Module ℝ M] (K : CotangentTensor RepresentationSpace →ₗ[ℝ] RepresentationSpace →ₗ[ℝ] M)
    (C R R' : CotangentTensor RepresentationSpace) (v w : RepresentationSpace) :
    mixedSignCombination (fun s t => K (t • C + s • R + (s * t) • R') (v + t • w)) = (4:ℝ) • (K R w + K R' v) := by
  simp only [mixedSignCombination, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  module

theorem mixedSignCombination_norm_sq_sub_norm_sq_principalSymbol (C R R' : CotangentTensor RepresentationSpace) :
    mixedSignCombination (fun s t => ‖t • C + s • R + (s * t) • R'‖ ^ 2 -
      ‖principalSymbol bifundamentalDoubletFirstRep.symbol (t • C + s • R + (s * t) • R')‖ ^ 2) =
    8 * ⟪C, R⟫ - 8 * ⟪principalSymbol bifundamentalDoubletFirstRep.symbol C, principalSymbol bifundamentalDoubletFirstRep.symbol R⟫ := by
  simp only [mixedSignCombination, ← real_inner_self_eq_norm_sq, map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm R C, real_inner_comm (principalSymbol bifundamentalDoubletFirstRep.symbol R) (principalSymbol bifundamentalDoubletFirstRep.symbol C),
    real_inner_comm R' C, real_inner_comm (principalSymbol bifundamentalDoubletFirstRep.symbol R') (principalSymbol bifundamentalDoubletFirstRep.symbol C),
    real_inner_comm R' R, real_inner_comm (principalSymbol bifundamentalDoubletFirstRep.symbol R') (principalSymbol bifundamentalDoubletFirstRep.symbol R)]
  ring

theorem mixedSignCombination_inner_quadratic (F0 L Q : RankTwoGaugeAlgebra) (m : RepresentationSpace →L[ℝ] RepresentationSpace →L[ℝ] RankTwoGaugeAlgebra) (v w : RepresentationSpace) :
    mixedSignCombination (fun s t => ⟪F0 + s • L + s ^ 2 • Q, m (v + t • w) (v + t • w)⟫) =
      4 * ⟪L, m v w + m w v⟫ := by
  simp only [mixedSignCombination, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

end PerturbedCurrentDivergence
end MonopoleEquations
