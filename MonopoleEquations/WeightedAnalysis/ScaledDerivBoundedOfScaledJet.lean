import MonopoleEquations.WeightedAnalysis.VanishingOutsideRadius
open scoped ContDiff
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane TameFamilyCalculus

theorem scaledDerivBoundedCalculus_of_scaledJetCalculus [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] : ScaledDerivBoundedCalculus := by
  have hW : ScaleFunctionsProperties := Fact.out
  have hJ : ScaledJetCalculus := Fact.out
  have hT : WeightClassProperties := Fact.out
  intro A _ _ A' _ _ A'' _ _
  exact ⟨fun c => isScaledDerivBounded_const c, fun p q f hpq hf => isScaledDerivBounded_mono hW hpq hf,
    fun p f g hf h => isScaledDerivBounded_congr hJ hf h,
    fun p f hf => ⟨isScaledDerivBounded_comp_neg hW hJ hf, exists_norm_le_mul_slowWeight_rpow hW hf, isScaledDerivBounded_lengthScale_smul_fderiv hW hJ hf,
      fun q => isScaledDerivBounded_slowWeight_rpow_smul hW hJ hT hf q, fun q k hqp => integrable_weightedNormIntegrand hW hJ hf q k hqp⟩,
    fun L p f hf => isScaledDerivBounded_continuousLinearMap_apply hW hJ L hf, fun L p q f g hf hg => isScaledDerivBounded_bilinear_apply hW hJ L hf hg,
    fun p f g hf hg => isScaledDerivBounded_prodMk hW hJ hf hg, fun f R hf h0 => isRapidlyDecaying_of_eq_zero_of_lt_slowWeight hW hJ hf h0,
    fun f G hA hG hf => isScaledDerivBounded_zero_contDiff_comp hW hA hG hf,
    fun f p O O' g g' hf hO hO' hR hg hg' tg tg' => isScaledDerivBounded_of_eqOn_open_cover hW hJ hf hO hO' hR hg hg' tg tg',
    fun p f hf => isScaledDerivBoundedFamily_const hf,
    fun p β hβ => ⟨fun t => isScaledDerivBounded_of_isScaledDerivBoundedFamily hβ t, fun q hpq => isScaledDerivBoundedFamily_mono hW hpq hβ, isScaledDerivBoundedFamily_lengthScaleSmulDeriv hW hJ hβ,
      fun L => isScaledDerivBoundedFamily_clm_comp hW hJ L hβ, fun β' h' => isScaledDerivBoundedFamily_add hW hJ hβ h',
      fun β' he => isScaledDerivBoundedFamily_congr hJ hβ he, fun L q β' h' => isScaledDerivBoundedFamily_bilinear hW hJ L hβ h'⟩,
    fun a ha => isScaledDerivBoundedFamily_zero_of_contDiff ha,
    fun β R p hβ h0 => isScaledDerivBoundedFamily_of_vanishesOutsideRadius hW hJ hβ h0⟩

instance instFactScaledDerivBoundedCalculus [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] :
    Fact ScaledDerivBoundedCalculus := ⟨scaledDerivBoundedCalculus_of_scaledJetCalculus⟩

end MonopoleEquations
