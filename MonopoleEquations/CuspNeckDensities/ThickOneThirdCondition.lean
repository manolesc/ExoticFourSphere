import MonopoleEquations.CuspNeckDensities.ThickScaleAtTimeSmoothness
import MonopoleEquations.CuspNeckDensities.ThickUniformChartExistence
import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.ThickPuncturedDiscCharts

theorem scaleAtTime_mem_Ioc (P : LengthIndependentData) (hok : P.IsAdmissible) (hw : P.CoordinateFamilySpec) (σ : ℝ) : scaleAtTime P σ ∈ Ioc 0 (scaleOfModulus P.constants P.baseModulus) := by
  have h1 := (hw.contDiff_rampedModulus.2 σ).1
  have := hok.one_le_lengthOffset
  have := hok.hundred_mul_terminalDepth_add_lengthOffset_le
  have := hok.initialDepth_add_two_le_terminalDepth
  have := hok.twenty_le_initialDepth
  have hp : 0 < 2 * P.baseModulus + 2 * P.constants.lengthOffset := by nlinarith
  unfold scaleAtTime scaleOfModulus
  constructor
  · apply inv_pos.2; linarith
  · apply inv_anti₀ hp; linarith

theorem lengthIndependentData_hasDeepThickCharts (P : LengthIndependentData) (hs : P.StandardHypotheses) (hbp : BasePotentialStrictlySubharmonic P.constants) (hflat : UniformRescaledDiscBounds) (hca : MonopoleEquations.SurfaceDegenerationHypotheses.CarriesHolomorphicallySpec)
    (hcha : HasUniformChartSpec) (hlap : TraceSecondDerivRules) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) (hprof : ProfileFunctionProperties) (hA : UniformDerivBoundsClosedUnderAlgebra)
    (hC : UniformDerivBoundsClosedUnderComp) (hF : UniformDerivBoundsSpecialFunctions) : P.HasDeepThickCharts := by
  intro b
  obtain ⟨C₂, hC₂, hch⟩ := exists_hasUniformChart_fibreDataOfScale P hs hbp hflat hca hlap hpun hath hprof hA hC hF b
  obtain ⟨hθs, K, hK⟩ := contDiff_scaleAtTime_and_iteratedFDeriv_bounded P hs.isAdmissible hs.coordinateFamilySpec hA hC hF
  obtain ⟨C', hC'1, hrep⟩ := hcha.exists_const_comp_reparam C₂ K hC₂
  refine ⟨max C' 1, le_max_right _ _, ?_⟩
  intro t ht htb τ₀ hτ₀ x₀ hx₀ hx1 hxx hbe
  have h1 := hch t ht htb x₀ hx₀ hx1 hxx hbe (scaleAtTime P τ₀)
  have h2 := hrep (Wd' := Icc (τ₀ - 1) (τ₀ + 1)) (σ₁ := τ₀) (scaleAtTime P) hθs hK rfl
    (fun σ _ => scaleAtTime_mem_Ioc P hs.isAdmissible hs.coordinateFamilySpec σ) h1
  unfold LengthIndependentData.HasTimeWindowChart
  refine hcha.mono h2 (by linarith) (le_max_left _ _) (le_max_right _ _) subset_rfl subset_rfl ?_
  intro σ hσ
  exact fibreData_eq_fibreDataOfScale_of_nonpos P hs.coordinateFamilySpec hs.isAdmissible t σ (by linarith [hσ.2])

end MonopoleEquations.ThickPuncturedDiscCharts

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.ThickPuncturedDiscCharts

theorem thickOneThirdConditionEventually_holds [h1 : Fact UniformRescaledDiscBounds] [h2 : Fact MonopoleEquations.SurfaceDegenerationHypotheses.CarriesHolomorphicallySpec] [h3 : Fact HasUniformChartSpec] [h4 : Fact TraceSecondDerivRules]
    [h5 : Fact PunctureEstimatesHold] [h6 : Fact TwoArtanhHalfProperties] [h7 : Fact MonopoleEquations.BubbleGluing.ProfileFunctionProperties] [h8 : Fact UniformDerivBoundsClosedUnderAlgebra] [hCf : Fact UniformDerivBoundsClosedUnderComp]
    [hFf : Fact UniformDerivBoundsSpecialFunctions] [Fact EventuallyStandard]
    [Fact MonopoleEquations.BubbleGluing.BasePotentialStrictlySubharmonic] : ThickOneThirdConditionEventually := by
  have h := (Fact.out : EventuallyStandard)
  have hb := (Fact.out : MonopoleEquations.BubbleGluing.BasePotentialStrictlySubharmonic)
  unfold ThickOneThirdConditionEventually EventuallyInChoiceOrder at *
  unfold EventuallyStandard EventuallyInChoiceOrder at h
  filter_upwards [h, hb] with c hc hbc tw G Gi ρ ψ sm a b' d e
  have hcP : ∀ᶠ P in sequentialChoiceFilter c tw G Gi ρ ψ sm, P.constants = c := eventually_sequentialChoiceFilter_iff.2 (Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl)
  filter_upwards [hc tw G Gi ρ ψ sm a b' d e, hcP] with P hP hPc
  refine lengthIndependentData_hasDeepThickCharts P hP ?_ h1.out h2.out h3.out h4.out h5.out h6.out h7.out h8.out hCf.out hFf.out
  intro D w h0 h1
  rw [hPc]
  exact hbc D w h0 h1

instance instFactThickOneThirdConditionEventually
    [Fact UniformRescaledDiscBounds] [Fact CarriesHolomorphicallySpec] [Fact HasUniformChartSpec] [Fact TraceSecondDerivRules] [Fact PunctureEstimatesHold]
    [Fact TwoArtanhHalfProperties] [Fact MonopoleEquations.BubbleGluing.ProfileFunctionProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact EventuallyStandard]
    [Fact MonopoleEquations.BubbleGluing.BasePotentialStrictlySubharmonic] : Fact ThickOneThirdConditionEventually := ⟨thickOneThirdConditionEventually_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
