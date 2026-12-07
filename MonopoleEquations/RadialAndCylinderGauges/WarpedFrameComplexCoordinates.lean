import MonopoleEquations.RadialAndCylinderGauges.CovariantDerivativeComponents
import MonopoleEquations.ConnectionsAndCurvature.LeftRightMulDoubleCover
import MonopoleEquations.ConnectionsAndCurvature.DiagonalFrameIdentities
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryConnectionNaturality
import MonopoleEquations.ConnectionsAndCurvature.ParallelMapProperties
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCommutator
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryCurvatureNaturality
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace WarpedOrthonormalFrame
open PlanarFieldEquations

def complexCoordZeroTwo : RealFourSpace →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
    ((EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).prod (EuclideanSpace.proj (2 : Fin 4)))

theorem complexCoordZeroTwo_apply (x : RealFourSpace) : complexCoordZeroTwo x = planeComplexCoord x := by
  apply Complex.ext <;> simp [complexCoordZeroTwo, planeComplexCoord]

theorem complexCoord_eq_coe_complexCoordZeroTwo : planeComplexCoord = ⇑complexCoordZeroTwo := funext fun x => (complexCoordZeroTwo_apply x).symm

theorem complexCoord_add (x y : RealFourSpace) : planeComplexCoord (x + y) = planeComplexCoord x + planeComplexCoord y := by
  rw [complexCoord_eq_coe_complexCoordZeroTwo, map_add]

theorem complexCoord_single (i : Fin 4) : planeComplexCoord (EuclideanSpace.single i 1) = ![1, 0, Complex.I, 0] i := by
  fin_cases i <;> apply Complex.ext <;> simp [planeComplexCoord]

theorem complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem contDiff_complexCoord : ContDiff ℝ ∞ planeComplexCoord := by
  rw [complexCoord_eq_coe_complexCoordZeroTwo]; exact complexCoordZeroTwo.contDiff

theorem continuous_complexCoord : Continuous planeComplexCoord := by
  rw [complexCoord_eq_coe_complexCoordZeroTwo]; exact complexCoordZeroTwo.continuous

theorem orthonormalFrame_eq_diagonalFrame (m : WarpedMetric) : m.orthonormalFrame = diagonalFrame (fun i x => m.frameScales (planeComplexCoord x) i) := rfl

theorem fderiv_comp_complexCoord {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (x : RealFourSpace)
    (hf : DifferentiableAt ℝ f (planeComplexCoord x)) (v : RealFourSpace) :
    fderiv ℝ (fun y => f (planeComplexCoord y)) x v = fderiv ℝ f (planeComplexCoord x) (planeComplexCoord v) := by
  have h : HasFDerivAt (fun y => f (planeComplexCoord y)) ((fderiv ℝ f (planeComplexCoord x)).comp complexCoordZeroTwo) x := by
    have := hf.hasFDerivAt.comp x (complexCoordZeroTwo.hasFDerivAt (x := x))
    simpa [Function.comp_def, complexCoordZeroTwo_apply] using this
  rw [h.fderiv]; simp [complexCoordZeroTwo_apply]

theorem directionalDeriv_orthonormalFrame_comp_complexCoord (m : WarpedMetric) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (x : RealFourSpace)
    (hf : DifferentiableAt ℝ f (planeComplexCoord x)) (i : Fin 4) :
    m.orthonormalFrame.directionalDeriv i (fun y => f (planeComplexCoord y)) x = m.frameScales (planeComplexCoord x) i • fderiv ℝ f (planeComplexCoord x) (planeComplexCoord (EuclideanSpace.single i 1)) := by
  rw [orthonormalFrame_eq_diagonalFrame, (Fact.out : DiagonalFrameIdentities).directionalDeriv_diagonalFrame, fderiv_comp_complexCoord f x hf]

end WarpedOrthonormalFrame
end MonopoleEquations
