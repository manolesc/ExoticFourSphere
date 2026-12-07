import MonopoleEquations.WeightedAnalysis.ConcreteRealization
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace GaugeFixingIndex
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem couplingScale_apply (a : GaugeFactor 2 2 → ℝ) (ξ : GaugeAlgebra) (α : GaugeAlgebraBasisIndex 2 2) : InfinitesimalGaugeAlgebra.couplingScale a ξ α = a α.factor * ξ α := rfl

theorem couplingScale_couplingScale (a b : GaugeFactor 2 2 → ℝ) (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.couplingScale a (InfinitesimalGaugeAlgebra.couplingScale b ξ) = InfinitesimalGaugeAlgebra.couplingScale (a * b) ξ := by
  ext α
  simp only [couplingScale_apply, Pi.mul_apply]
  ring

theorem couplingScale_adjointAction_comm (a : GaugeFactor 2 2 → ℝ) (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.couplingScale a (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge ξ) = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (InfinitesimalGaugeAlgebra.couplingScale a ξ) := by
  ext (⟨i, k⟩ | b)
  · fin_cases i <;> fin_cases k <;>
      simp [couplingScale_apply, InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, InfinitesimalGaugeAlgebra.toGaugeAlgebra, InfinitesimalGaugeAlgebra.ofGaugeAlgebra, imaginaryUnitGauge, imCoords, imaginaryQuaternion, imaginaryUnits, GaugeAlgebraBasisIndex.factor]
  · simp [couplingScale_apply, InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, InfinitesimalGaugeAlgebra.toGaugeAlgebra, InfinitesimalGaugeAlgebra.ofGaugeAlgebra, imaginaryUnitGauge, GaugeAlgebraBasisIndex.factor]

theorem gaugeFixingCondition_congr_of_eventuallyEq (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c v v' : ℂ → FieldSpace) (z : ℂ) (h : v =ᶠ[𝓝 z] v') :
    gaugeFixingCondition t m c v z = gaugeFixingCondition t m c v' z := by
  have hpz : Continuous planeComplexCoord := by
    have e : planeComplexCoord = fun x : RealFourSpace => Complex.equivRealProdCLM.symm (x 0, x 2) := by
      funext x
      apply Complex.ext <;> simp [planeComplexCoord]
    rw [e]
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 2))
  have hz : planeComplexCoord (complexEmbedding z) = z := by
    apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]
  have h2 : liftedPotential v =ᶠ[𝓝 (complexEmbedding z)] liftedPotential v' := by
    have := hpz.continuousAt (x := complexEmbedding z)
    rw [ContinuousAt, hz] at this
    exact (this.eventually h).mono fun x hx => by simp [liftedPotential, hx]
  unfold gaugeFixingCondition codiffSelfDualOperator covariantFirstOrderOperator covariantDerivAlong Frame.directionalDeriv
  rw [h2.fderiv_eq, h2.eq_of_nhds, h.eq_of_nhds]

end GaugeFixingIndex
end MonopoleEquations
