import MonopoleEquations.ThinTubeGluing.CircleClassChargeConjugation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions CollarDomainCover

theorem admissibleDomainProperties_holds [Fact WindingClassProperties] [Fact CoverCoordinateDeckProperties] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact AtlasPropertiesHold]
    [Fact TubeChartPullbackOperatorProperties] [Fact BundleCocyclesOrthogonal] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] [Fact FieldEquationTransitionCovariance] [Fact CurvatureGaugeCovariant]
    [Fact ConjFactorIsAutomorphism] [Fact RepsHaveConjFactorLift] : AdmissibleDomainProperties := by
  intro δ₀ n hT
  obtain ⟨δ₃, hδ₃, K, hK, hcls⟩ := exists_windingClassOnAnnulus
  refine ⟨δ₃, hδ₃, K, hK, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T hstd
  have hd := hstd.admissible.hasDiagonalTransitions
  have hN := hstd.admissible.normalizesImagIOn
  refine ⟨fun O O' h h' => isAdmissibleDomain_inter h h', fun G δ hG hGΩ => isAdmissibleDomain_isNearSeedOrbit hT S hd hN hG hGΩ δ,
    fun J r z hJ _ => isAdmissibleDomain_isGaugeNearModel T hd hJ r z, ?_, ?_⟩
  · intro δc hδc hδc3 δ hδ hρ hτ hτΩ
    exact ⟨isAdmissibleDomain_hasClassOnCircle T hT hstd hcls hK hρ hτ hτΩ hδc hδc3 hδ (Or.inl rfl),
      isAdmissibleDomain_hasClassOnCircle T hT hstd hcls hK hρ hτ hτΩ hδc hδc3 hδ (Or.inr rfl),
      fun c hc => ⟨chargeConj_mem_nearSeedDomain hT hd hc, hasClassOnCircle_one_iff_not_neg_one T hcls hd hN hρ hτ hδc hδc3 hδ hc,
        hasClassOnCircle_chargeConj_iff T hcls hd hN hρ hτ hδc hδc3 hδ hc⟩⟩
  · intro c g c₀ hc hc₀ hconv
    exact ⟨fun O hO h0 => eventually_mem_of_isAdmissibleDomain_of_tendstoSmoothLocally S.metric hO c g c₀ hc hc₀ hconv h0,
      fun G δ δ' hδ h => isNearSeedOrbit_of_tendstoSmoothLocally hT S c g c₀ (fun k => (hc k).2) (fun a => (hconv a).2) hδ h,
      fun J r r' z hJ hr _ hk => isGaugeNearModel_of_gauge_limit_of_lt T hd c g c₀ hc hc₀ hconv z hJ hr hk⟩

instance instFactAdmissibleDomainProperties
    [Fact WindingClassProperties] [Fact CoverCoordinateDeckProperties] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact AtlasPropertiesHold]
    [Fact TubeChartPullbackOperatorProperties] [Fact BundleCocyclesOrthogonal] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] [Fact FieldEquationTransitionCovariance] [Fact CurvatureGaugeCovariant]
    [Fact ConjFactorIsAutomorphism] [Fact RepsHaveConjFactorLift] : Fact AdmissibleDomainProperties := ⟨admissibleDomainProperties_holds⟩

end MonopoleEquations
