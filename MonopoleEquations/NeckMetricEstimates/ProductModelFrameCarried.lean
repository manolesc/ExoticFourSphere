import MonopoleEquations.NeckMetricEstimates.ProductCoordFrameFunction
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ModelPotentialSwapChart
open MonopoleEquations.BubbleGluing

theorem exists_bound_productOffset (A CB : ℝ) : ∃ C, ∀ (K : BubblingData) D, K.StandingHypotheses D CB → K.constants.lengthOffset = A →
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => K.productOffset z.1 z.2) ∧ ∀ p σ, K.baseData.deformationTime ≤ σ → |K.productOffset p σ| ≤ C := by
  refine ⟨CB + 2 * (Real.log A + 1), fun K D hK hKA => ?_⟩
  have hNum : K.NumericalHypotheses := hK.1
  have hbase : BaseGeometry K.constants K.gluing D K.baseData CB := hK.2.2.2.2.2.2.2
  obtain ⟨hA, -, -, -, -⟩ := bounds_of_numericalHypotheses hNum
  have hM : ∀ p, 2 * K.constants.lengthOffset ≤ K.widthOfDepth p 0 := fun p => by
    have := two_mul_lengthOffset_add_two_le_fullWidth hNum; have := fullWidth_le_widthOfDepth_zero hNum p; linarith
  constructor
  · have hg : ContDiff ℝ ∞ (fun z : ℝ × ℝ => K.widthOfDepth z.1 0) := (contDiff_widthOfDepth_zero K).comp contDiff_fst
    have hco : ContDiff ℝ ∞ (fun z : ℝ × ℝ => K.baseData.offsetCoeff z.2) := hbase.contDiffOn_depth_contDiff_length_coeff.2.2.comp contDiff_snd
    have hne : ∀ z : ℝ × ℝ, K.widthOfDepth z.1 0 ≠ 0 := fun z => by have := hM z.1; intro h0; linarith
    have hh : ContDiff ℝ ∞ (fun z : ℝ × ℝ => K.widthOfDepth z.1 0 * Real.sin (π * K.constants.lengthOffset / K.widthOfDepth z.1 0) / π) :=
      (hg.mul (Real.contDiff_sin.comp (contDiff_const.div hg hne))).div_const π
    exact hco.neg.sub (contDiff_const.mul (hh.log fun z => (abs_log_mul_sin_div_pi_le hA (hM z.1)).1.ne'))
  · intro p σ hσ
    have hco : |K.baseData.offsetCoeff σ| ≤ CB := (hbase.length_bounds_and_period σ hσ).2.2.1
    have hlg := (abs_log_mul_sin_div_pi_le hA (hM p)).2
    rw [hKA] at hlg
    simp only [BubblingData.productOffset]
    rw [hKA, abs_le] at *
    constructor <;> linarith [hco.1, hco.2, hlg.1, hlg.2]

end MonopoleEquations.ModelPotentialSwapChart

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.ModelPotentialSwapChart

theorem frameCarriedToProductModel_holds [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] [Fact StandingHypothesesConsequences] [Fact ProfileFunctionProperties] : FrameCarriedToProductModel :=
  ⟨fun K D CB c hK hL p σ hσ x hx hZ hc =>
    isSmoothNear_productCoord_and_carriesFrameFunctionAtPoint Fact.out Fact.out Fact.out Fact.out K D CB c hK hL p σ hσ x hx hZ hc, exists_bound_productOffset⟩

instance instFactFrameCarriedToProductModel
    [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] [Fact StandingHypothesesConsequences] [Fact ProfileFunctionProperties] : Fact FrameCarriedToProductModel := ⟨frameCarriedToProductModel_holds⟩

end MonopoleEquations.BubbleGluing
