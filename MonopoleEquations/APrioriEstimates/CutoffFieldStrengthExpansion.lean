import MonopoleEquations.APrioriEstimates.PiLpSymbolNormBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace CutoffSolutionResidualBounds

variable {e : Frame} {f : RealFourSpace → ℝ} {x : RealFourSpace}

def covectorWedge (c : RealFourSpace) (a : CotangentTensor RankTwoGaugeAlgebra) : CotangentTensor (CotangentTensor RankTwoGaugeAlgebra) := WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => c i • a j - c j • a i
def bracketWedge (a : CotangentTensor RankTwoGaugeAlgebra) : CotangentTensor (CotangentTensor RankTwoGaugeAlgebra) := WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a i) (a j)

theorem covariantDeriv_zero_apply (χ : RealFourSpace → ℝ) (i : Fin 4) : covariantDeriv e (0 : Connection ℝ) χ x i = e.directionalDeriv i χ x := by
  simp [covariantDeriv, covariantDerivAlong]

theorem differentiableAt_component {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {F : RealFourSpace → CotangentTensor W}
    (h : DifferentiableAt ℝ F x) (j : Fin 4) : DifferentiableAt ℝ (fun y => F y j) x :=
  ((piLpProj W j).hasFDerivAt.comp x h.hasFDerivAt).differentiableAt

theorem seedCovariantDeriv_smul {χ : RealFourSpace → ℝ} {φ : RealFourSpace → RepresentationSpace} (hχ : DifferentiableAt ℝ χ x) (hφ : DifferentiableAt ℝ φ x)
    (i : Fin 4) : seedCovariantDeriv e f (fun y => χ y • φ y) x i = e.directionalDeriv i χ x • φ x + χ x • seedCovariantDeriv e f φ x i := by
  simp only [seedCovariantDeriv, covariantDeriv, covariantDerivAlong, PiLp.toLp_apply]
  rw [Frame.directionalDeriv_smul hχ hφ, map_smul]
  module

theorem fieldStrength_add_cutoff_smul {A0 a : GaugePotential 2 2} {χ : RealFourSpace → ℝ} (hA0 : DifferentiableAt ℝ A0 x)
    (ha : DifferentiableAt ℝ a x) (hχ : DifferentiableAt ℝ χ x) :
    fieldStrength e (fun y => A0 y + χ y • a y) x = (1 - χ x) • fieldStrength e A0 x + χ x • fieldStrength e (fun y => A0 y + a y) x +
      covectorWedge (covariantDeriv e (0 : Connection ℝ) χ x) (a x) + (χ x ^ 2 - χ x) • bracketWedge (a x) := by
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  have e1 : ∀ k m, e.directionalDeriv k (fun y => A0 y m + χ y • a y m) x = e.directionalDeriv k (fun y => A0 y m) x +
      (e.directionalDeriv k χ x • a x m + χ x • e.directionalDeriv k (fun y => a y m) x) := by
    intro k m
    rw [Frame.directionalDeriv_add (f := fun y => A0 y m) (g := fun y => χ y • a y m) (differentiableAt_component hA0 m) (hχ.smul (differentiableAt_component ha m)),
      Frame.directionalDeriv_smul hχ (differentiableAt_component ha m)]
  have e3 : ∀ k m, e.directionalDeriv k (fun y => A0 y m + a y m) x = e.directionalDeriv k (fun y => A0 y m) x + e.directionalDeriv k (fun y => a y m) x := by
    intro k m
    rw [Frame.directionalDeriv_add (f := fun y => A0 y m) (g := fun y => a y m) (differentiableAt_component hA0 m) (differentiableAt_component ha m)]
  simp only [fieldStrength, covectorWedge, bracketWedge, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, covariantDeriv_zero_apply]
  rw [e1 i j, e1 j i, e3 i j, e3 j i]
  have hs : ∀ t : ℝ, ∑ k, e.structureCoeff i j k x • (A0 x k + t • a x k) =
      ∑ k, e.structureCoeff i j k x • A0 x k + t • ∑ k, e.structureCoeff i j k x • a x k := by
    intro t; rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_; rw [smul_add, smul_comm]
  have hs1 : ∑ k, e.structureCoeff i j k x • (A0 x k + a x k) = ∑ k, e.structureCoeff i j k x • A0 x k + ∑ k, e.structureCoeff i j k x • a x k := by
    simp only [smul_add, Finset.sum_add_distrib]
  rw [hs, hs1]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  module

end CutoffSolutionResidualBounds
end MonopoleEquations
