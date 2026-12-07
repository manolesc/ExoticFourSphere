import MonopoleEquations.BubbleTreeModels.StructureCoeffSmoothness
open scoped ContDiff Topology RealInnerProductSpace NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.WeightDistControl

variable {A : Type} [PseudoMetricSpace A] {U : Set A} {r s : ℕ}

theorem directionalDeriv_component_eq_fderiv_apply (e : Frame) {Af : GaugePotential r s} {u : RealFourSpace} (hd : DifferentiableAt ℝ Af u) (i j : Fin 4) :
    Frame.directionalDeriv e i (fun y => Af y j) u = fderiv ℝ Af u (e u (EuclideanSpace.single i 1)) j := by
  have h2 := (piLpProj (InfinitesimalGaugeAlgebra r s) j).hasFDerivAt.comp u hd.hasFDerivAt
  unfold Frame.directionalDeriv
  rw [show (fun y => Af y j) = (piLpProj (InfinitesimalGaugeAlgebra r s) j) ∘ Af from rfl, h2.fderiv]
  rfl

theorem fieldStrength_eq_fderiv (e : Frame) {Af : GaugePotential r s} {u : RealFourSpace} (hd : DifferentiableAt ℝ Af u) :
    fieldStrength e Af u = WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
      piLpProj (InfinitesimalGaugeAlgebra r s) j (fderiv ℝ Af u (e u (EuclideanSpace.single i 1))) -
        piLpProj (InfinitesimalGaugeAlgebra r s) i (fderiv ℝ Af u (e u (EuclideanSpace.single j 1))) +
        InfinitesimalGaugeAlgebra.bracket (piLpProj (InfinitesimalGaugeAlgebra r s) i (Af u)) (piLpProj (InfinitesimalGaugeAlgebra r s) j (Af u)) -
        ∑ k, Frame.structureCoeff e i j k u • piLpProj (InfinitesimalGaugeAlgebra r s) k (Af u) := by
  unfold fieldStrength
  simp only [directionalDeriv_component_eq_fderiv_apply e hd]
  rfl

end MonopoleEquations.WeightDistControl
