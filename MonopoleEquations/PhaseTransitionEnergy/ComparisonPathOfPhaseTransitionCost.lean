import MonopoleEquations.PhaseTransitionEnergy.SecondRepresentationChargeComparison
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations

open SecondRepresentationComparison in
theorem existsComparisonPathOfPhaseTransitionCost_holds [Fact BifundamentalSolutionLevelBound] [Fact ChargeLtOfQuarticMomentMapBound] [Fact QuarticMomentMapBoundOnStratum] [Fact FirstRepSolutionChargeBound] [Fact CutoffDataDependOnlyOnFrames]
    [Fact MomentMapNormSqLowerBounds] [Fact ExistsConnection] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : ExistsComparisonPathOfPhaseTransitionCost := by
  intro C hC
  have hSE := @Fact.out ChargeLtOfQuarticMomentMapBound _
  have hUE := @Fact.out BifundamentalSolutionLevelBound _
  have hcharge := @Fact.out FirstRepSolutionChargeBound _
  obtain ⟨ηS, hηS, hS⟩ := hSE bifundamentalDoubletFirstRep (.inl 1) C (1 / 3) (@Fact.out BifundamentalDoubletFirstRepIsQuaternionicUnitary _) hC
    (by norm_num)
  obtain ⟨ηU, hηU, hU⟩ := hUE C hC
  obtain ⟨ηD, hηD, hD⟩ := hcharge C hC
  refine ⟨min ηS (min ηU ηD), lt_min hηS (lt_min hηU hηD), ?_⟩
  intro lam hlam hlam1 X _ _ _ _ _ _ _ 𝒜 B₁ M M' Ω ζ f β ε ℓ hstar hdiag hsign hkv hgap hconf hscal hβ hℓ
    hpot
  obtain ⟨T, hT, hUT⟩ := hU lam hlam
  have hη0 : 0 ≤ min ηS (min ηU ηD) := (lt_min hηS (lt_min hηU hηD)).le
  have hβ1 : β + ε ≤ min ηS (min ηU ηD) := hβ.trans (mul_le_of_le_one_right hη0 hlam1)
  have hβS : β + ε ≤ ηS := hβ1.trans (min_le_left _ _)
  have hβD : β + ε ≤ ηD := hβ1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hβU : β + ε ≤ ηU * lam :=
    hβ.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hlam.le)
  refine ⟨toSecondRepBundle B₁ hsign, fun _ => toSecondRepMetric hsign M', couplingPath T, couplingPath T, ⟨hstar, hdiag, hsign, rfl, isSmoothFamily_const M',
    fun _ => rfl, contDiff_couplingPath T, contDiff_couplingPath T, fun s g => ⟨couplingPath_pos hT s g, couplingPath_pos hT s g⟩,
    fun _ _ _ => rfl, ?_, ?_, ?_⟩, couplingPath_one T⟩
  · intro s _ B' c hsol hge
    exact exists_projInr_ne_zero_of_chargesGe hS M M' hT hkv hconf hscal hβS hℓ hpot s B' c hsol hge
  · intro B' c hsol
    exact not_chargesGe_toSecondRepMetric hUT hsign M M' hkv hgap hconf hscal hβU hpot B' c hsol
  · intro B' c hsol
    rw [couplingPath_one] at hsol
    exact not_chargeExceedsByOne hD M M' hkv hconf hscal hβD hpot B' c hsol

instance instFactSandwichEstimate
    [Fact BifundamentalSolutionLevelBound] [Fact ChargeLtOfQuarticMomentMapBound] [Fact QuarticMomentMapBoundOnStratum] [Fact FirstRepSolutionChargeBound] [Fact CutoffDataDependOnlyOnFrames]
    [Fact MomentMapNormSqLowerBounds] [Fact ExistsConnection] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact ExistsComparisonPathOfPhaseTransitionCost := ⟨existsComparisonPathOfPhaseTransitionCost_holds⟩

end MonopoleEquations
