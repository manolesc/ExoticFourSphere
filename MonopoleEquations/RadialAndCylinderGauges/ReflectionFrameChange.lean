import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ReflectionSymmetryActions
open PlanarFieldEquations

def reflectionFrameChange : RealFourSpace →L[ℝ] RealFourSpace := leftRightMulCLM (star reflectionLift.1) (star reflectionLift.2.1)

theorem star_reflectionLift_fst : star reflectionLift.1 = quaternionMk 0 1 0 0 := by
  ext <;> simp [reflectionLift, imaginaryUnits]

theorem star_reflectionLift_snd_fst : star reflectionLift.2.1 = quaternionMk 0 (-1) 0 0 := by
  ext <;> simp [reflectionLift, imaginaryUnits]

theorem reflectionFrameChange_apply (v : RealFourSpace) (i : Fin 4) : reflectionFrameChange v i = (![-1, -1, 1, 1] i : ℝ) * v i := by
  rw [reflectionFrameChange, star_reflectionLift_fst, star_reflectionLift_snd_fst]
  fin_cases i <;> simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, Fin.sum_univ_four, piLpCLM_apply]

theorem complexCoord_reflectionFrameChange (x : RealFourSpace) : planeComplexCoord (reflectionFrameChange x) = negConj (planeComplexCoord x) := by
  apply Complex.ext <;> simp [planeComplexCoord, negConj, reflectionFrameChange_apply]

theorem reflectionFrameChange_complexEmbedding (z : ℂ) : reflectionFrameChange (complexEmbedding z) = complexEmbedding (negConj z) := by
  ext i; fin_cases i <;> simp [reflectionFrameChange_apply, complexEmbedding, negConj]

theorem frameChange_const_reflectionLift (x : RealFourSpace) : SpinGaugeMonoid.frameChange (fun _ : RealFourSpace => reflectionLift) x = reflectionFrameChange := rfl

theorem frameScales_negConj {m : WarpedMetric} {z : ℂ} (h : m.logConformalFactor (negConj z) = m.logConformalFactor z ∧ m.firstFiberWarp (negConj z) = m.firstFiberWarp z ∧ m.secondFiberWarp (negConj z) = m.secondFiberWarp z) :
    m.frameScales (negConj z) = m.frameScales z := by
  simp [WarpedMetric.frameScales, h.1, h.2.1, h.2.2]

theorem orthonormalFrame_apply (m : WarpedMetric) (x v : RealFourSpace) (i : Fin 4) : m.orthonormalFrame x v i = m.frameScales (planeComplexCoord x) i * v i := by
  simp [WarpedMetric.orthonormalFrame, piLpCLM_apply]

theorem norm_reflectionFrameChange (v : RealFourSpace) : ‖reflectionFrameChange v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_four, reflectionFrameChange_apply]

theorem reflectionLift_mem_unitary [Fact FrameChangeActionProperties] : reflectionLift ∈ unitary (SpinGaugeMonoid 2 2) :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.1

theorem isLocalIsometry_reflectionFrameChange [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (hU : ∀ z ∈ U, negConj z ∈ U)
    (hinv : ∀ z ∈ U, m.logConformalFactor (negConj z) = m.logConformalFactor z ∧ m.firstFiberWarp (negConj z) = m.firstFiberWarp z ∧ m.secondFiberWarp (negConj z) = m.secondFiberWarp z) :
    m.orthonormalFrame.IsLocalIsometry (planeComplexCoord ⁻¹' U) m.orthonormalFrame (planeComplexCoord ⁻¹' U) reflectionFrameChange (SpinGaugeMonoid.frameChange fun _ => reflectionLift) where
  source_smoothOn := ((Fact.out : WarpedFrameFormulas) m U hm).1
  target_smoothOn := ((Fact.out : WarpedFrameFormulas) m U hm).1
  contDiffOn := reflectionFrameChange.contDiff.contDiffOn
  mapsTo := fun x hx => by
    simp only [Set.mem_preimage, complexCoord_reflectionFrameChange] at hx ⊢
    exact hU _ hx
  norm_frameChange_apply := fun x _ v => norm_reflectionFrameChange v
  fderiv_comp_frame_eq := fun x hx => by
    rw [ContinuousLinearMap.fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    ext i
    simp only [ContinuousLinearMap.comp_apply, frameChange_const_reflectionLift, reflectionFrameChange_apply, orthonormalFrame_apply, complexCoord_reflectionFrameChange,
      frameScales_negConj (hinv _ hx)]
    ring

theorem isTransition_reflectionFrameChange [Fact WarpedFrameFormulas] [Fact FrameChangeActionProperties] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U)
    (hU : ∀ z ∈ U, negConj z ∈ U)
    (hinv : ∀ z ∈ U, m.logConformalFactor (negConj z) = m.logConformalFactor z ∧ m.firstFiberWarp (negConj z) = m.firstFiberWarp z ∧ m.secondFiberWarp (negConj z) = m.secondFiberWarp z) :
    IsTransition m.orthonormalFrame (planeComplexCoord ⁻¹' U) m.orthonormalFrame (planeComplexCoord ⁻¹' U) reflectionFrameChange (fun _ => reflectionLift) where
  isLocalIsometry := isLocalIsometry_reflectionFrameChange hm hU hinv
  contDiffOn := contDiffOn_const
  mem_unitary := fun _ _ => reflectionLift_mem_unitary

end ReflectionSymmetryActions
end MonopoleEquations
