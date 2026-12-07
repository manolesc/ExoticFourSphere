import MonopoleEquations.ExponentialDecay.SelfDualSpinorCurvatureDerivatives
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace HyperbolicProductCurvature
open PlanarFieldEquations

theorem logConformalFactor_normalizedHyperbolicProductMetric (z₀ w : ℂ) : (normalizedHyperbolicProductMetric z₀).logConformalFactor w = 0 := rfl

variable [Fact WarpedFrameFormulas] (z₀ z : ℂ)

theorem selfDualConnectionForm_hyperbolicProduct (y : RealFourSpace) : (normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm y 0 = 0 ∧ (normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm y 1 = selfDualPartRe (planeComplexCoord y) ∧
    (normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm y 2 = 0 ∧ (normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm y 3 = selfDualPartIm (planeComplexCoord y) := by
  obtain ⟨-, -, -, H⟩ := (Fact.out : WarpedFrameFormulas) (normalizedHyperbolicProductMetric z₀) Set.univ (normalizedHyperbolicProductMetric_isSmoothPositiveOn_univ z₀)
  have h := (H y trivial).2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;>
    simp [logConformalFactor_normalizedHyperbolicProductMetric, (derivs_logConformalFactor_normalizedHyperbolicProductMetric z₀ _).1, (derivs_logConformalFactor_normalizedHyperbolicProductMetric z₀ _).2, (derivs_logFirstFiberWarp_normalizedHyperbolicProductMetric z₀ _).1, (derivs_logFirstFiberWarp_normalizedHyperbolicProductMetric z₀ _).2, (derivs_logSecondFiberWarp_normalizedHyperbolicProductMetric z₀ _).1, (derivs_logSecondFiberWarp_normalizedHyperbolicProductMetric z₀ _).2, selfDualPartRe, selfDualPartIm,
      smul_smul] <;> ring_nf

theorem selfDualSpinorCurvature_hyperbolicProduct_sums : selfDualSpinorCurvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (complexEmbedding z) 0 1 + selfDualSpinorCurvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (complexEmbedding z) 2 3 = imaginaryUnits 0 ∧
    selfDualSpinorCurvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (complexEmbedding z) 0 2 + selfDualSpinorCurvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (complexEmbedding z) 3 1 = 0 ∧
    selfDualSpinorCurvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (complexEmbedding z) 0 3 + selfDualSpinorCurvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (complexEmbedding z) 1 2 = 0 := by
  obtain ⟨-, hpz, hpzs, H⟩ := (Fact.out : WarpedFrameFormulas) (normalizedHyperbolicProductMetric z₀) Set.univ (normalizedHyperbolicProductMetric_isSmoothPositiveOn_univ z₀)
  set x := complexEmbedding z with hx
  have hxz : planeComplexCoord x = z := hpz z
  have hc := (H x trivial).2.2.2.1
  have hd := (H x trivial).2.2.1
  have e0 : (fun y => (normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm y 0) = fun _ => (0 : ℍ) := funext fun y => (selfDualConnectionForm_hyperbolicProduct z₀ y).1
  have e1 : (fun y => (normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm y 1) = fun y => selfDualPartRe (planeComplexCoord y) := funext fun y => (selfDualConnectionForm_hyperbolicProduct z₀ y).2.1
  have e2 : (fun y => (normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm y 2) = fun _ => (0 : ℍ) := funext fun y => (selfDualConnectionForm_hyperbolicProduct z₀ y).2.2.1
  have e3 : (fun y => (normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm y 3) = fun y => selfDualPartIm (planeComplexCoord y) := funext fun y => (selfDualConnectionForm_hyperbolicProduct z₀ y).2.2.2
  have dA := hd ℍ selfDualPartRe (differentiableAt_selfDualPartRe _)
  have dB := hd ℍ selfDualPartIm (differentiableAt_selfDualPartIm _)
  rw [hxz] at dA dB
  have d0 : ∀ i, (normalizedHyperbolicProductMetric z₀).orthonormalFrame.directionalDeriv i (fun _ => (0 : ℍ)) x = 0 := fun i => by simp [Frame.directionalDeriv]
  simp only [selfDualSpinorCurvature, e0, e1, e2, e3, d0, dA.1, dA.2.1, dA.2.2.1, dA.2.2.2, dB.1, dB.2.1, dB.2.2.1, dB.2.2.2,
    (selfDualConnectionForm_hyperbolicProduct z₀ x).1, (selfDualConnectionForm_hyperbolicProduct z₀ x).2.1, (selfDualConnectionForm_hyperbolicProduct z₀ x).2.2.1, (selfDualConnectionForm_hyperbolicProduct z₀ x).2.2.2, hc, hxz, Fin.sum_univ_four,
    logConformalFactor_normalizedHyperbolicProductMetric, (derivs_logConformalFactor_normalizedHyperbolicProductMetric z₀ z).1, (derivs_logConformalFactor_normalizedHyperbolicProductMetric z₀ z).2, (derivs_logFirstFiberWarp_normalizedHyperbolicProductMetric z₀ z).1, (derivs_logFirstFiberWarp_normalizedHyperbolicProductMetric z₀ z).2, (derivs_logSecondFiberWarp_normalizedHyperbolicProductMetric z₀ z).1, (derivs_logSecondFiberWarp_normalizedHyperbolicProductMetric z₀ z).2,
    (derivAlong_selfDualPartRe z).1, (derivAlong_selfDualPartRe z).2, (derivAlong_selfDualPartIm z).1, (derivAlong_selfDualPartIm z).2]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [selfDualPartRe, selfDualPartIm, imaginaryUnits] <;> ring

theorem differentiableAt_selfDualConnectionForm_hyperbolicProduct (x : RealFourSpace) (k : Fin 4) : DifferentiableAt ℝ (fun y => (normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm y k) x := by
  obtain ⟨-, -, hpzs, -⟩ := (Fact.out : WarpedFrameFormulas) (normalizedHyperbolicProductMetric z₀) Set.univ (normalizedHyperbolicProductMetric_isSmoothPositiveOn_univ z₀)
  have hp : DifferentiableAt ℝ planeComplexCoord x := hpzs.differentiable (by simp) x
  fin_cases k
  · exact (differentiableAt_const (0 : ℍ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (selfDualConnectionForm_hyperbolicProduct z₀ y).1)
  · exact ((differentiableAt_selfDualPartRe _).comp x hp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (selfDualConnectionForm_hyperbolicProduct z₀ y).2.1)
  · exact (differentiableAt_const (0 : ℍ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (selfDualConnectionForm_hyperbolicProduct z₀ y).2.2.1)
  · exact ((differentiableAt_selfDualPartIm _).comp x hp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (selfDualConnectionForm_hyperbolicProduct z₀ y).2.2.2)

end HyperbolicProductCurvature
end MonopoleEquations
