import MonopoleEquations.CuspNeckDensities.TimeWindowChartExistence
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem isSmoothNear_complexCoordinate [hD : Fact SmoothDiffeoFamilyClosure] (P : LengthIndependentData) (hP : P.StandardHypotheses) (σ : ℝ) (z : ℂ) : IsSmoothNear (P.complexCoordinate σ P.baseBound) z := by
  obtain ⟨g, hg⟩ := hP.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.2
  have ho : IsOpen P.admissibleParams := isOpen_lt continuous_const continuous_snd
  have h := ((hD.out (E' := ℝ) P.admissibleParams (fun p : ℝ × ℝ => P.complexCoordinate p.1 p.2) g g g).2.2.2 ho hg (σ, P.baseBound)
    (show P.baseBound - 1 < P.baseBound by linarith)).1
  exact Filter.Eventually.of_forall fun y => h.contDiffAt

theorem hasTimeWindowChart_add_latticePoint [hC : Fact HasUniformChartSpec] [Fact SmoothDiffeoFamilyClosure] [Fact PunctureEstimatesHold] (P : LengthIndependentData) (hP : P.StandardHypotheses) (t C τ₀ : ℝ) (x₀ : ℂ) (m : ℝ) (j k : ℤ)
    (h : P.HasTimeWindowChart t C τ₀ x₀ m) : P.HasTimeWindowChart t C τ₀ (x₀ + rectangularLatticePoint P.baseModulus j k) m := by
  have hpun : LengthIndependentData.PunctureCoordSpec P.baseModulus := (Fact.out : PunctureEstimatesHold) P.baseModulus (by
    have := hP.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le; have := hP.isAdmissible.initialDepth_add_two_le_terminalDepth; have := hP.isAdmissible.twenty_le_initialDepth; have := hP.isAdmissible.one_le_lengthOffset; nlinarith)
  refine hC.out.translate_latticePoint P.baseModulus j k ⟨by linarith, by linarith⟩ h fun z hz => ⟨?_, hP.cuspDepthProperties.cuspDepth_add_latticePoint z j k, fun σ _ => ⟨isSmoothNear_complexCoordinate P hP σ z, ?_⟩⟩
  · exact ((hpun.isOpen_offPunctures_and_invariant.2 z j k).1).mpr hz
  · exact hP.phaseFormProperties.carriesHolomorphicallyAt_add_latticePoint t σ P.baseBound (by linarith) z hz j k

theorem neckSecondOrderConditionHolds [Fact CarriesHolomorphicallySpec] [Fact HasUniformChartSpec] [Fact TraceSecondDerivRules] [Fact PunctureEstimatesHold] [Fact SmoothDiffeoFamilyClosure]
    [Fact NeckRescalingFamilyProperties] [Fact NeckRescaleProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact ProfileFunctionProperties] : NeckSecondOrderConditionHolds := by
  intro P hP
  obtain ⟨C, hC, h⟩ := exists_hasTimeWindowChart P hP
  refine ⟨C, hC, fun t ht τ₀ hτ x₀ h1 h2 => ?_⟩
  have hl : 2 * P.thickRadius ≤ P.baseModulus := by
    have := hP.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le; have := hP.isAdmissible.initialDepth_add_two_le_terminalDepth; have := hP.isAdmissible.twenty_le_initialDepth; have := hP.isAdmissible.one_le_lengthOffset
    unfold LengthIndependentData.thickRadius; nlinarith
  rcases le_or_gt 0 x₀.re with hx | hx
  · rw [abs_of_nonneg hx] at h1 h2
    exact h t ht τ₀ hτ x₀ h1 (by linarith)
  · rw [abs_of_neg hx] at h1 h2
    have e : x₀ = (x₀ + rectangularLatticePoint P.baseModulus 1 0) + rectangularLatticePoint P.baseModulus (-1) 0 := by simp [rectangularLatticePoint]
    have hre : (x₀ + rectangularLatticePoint P.baseModulus 1 0).re = x₀.re + P.baseModulus := by simp [rectangularLatticePoint]
    rw [e]
    exact hasTimeWindowChart_add_latticePoint P hP t C τ₀ _ _ (-1) 0 (h t ht τ₀ hτ _ (by rw [hre]; linarith) (by rw [hre]; linarith))

instance instFactNeckSecondOrderConditionHolds
    [Fact CarriesHolomorphicallySpec] [Fact HasUniformChartSpec] [Fact TraceSecondDerivRules] [Fact PunctureEstimatesHold] [Fact SmoothDiffeoFamilyClosure]
    [Fact NeckRescalingFamilyProperties] [Fact NeckRescaleProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact ProfileFunctionProperties] : Fact NeckSecondOrderConditionHolds :=
  ⟨neckSecondOrderConditionHolds⟩

end MonopoleEquations.NeckCollarCharts
