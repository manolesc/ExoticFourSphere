import MonopoleEquations.APrioriEstimates.CurrentCovarianceUnderPerturbation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations

theorem scalarsCurrentsChartIndependent [Fact TwistedConnectionCovariance] [Fact SeedAndUnitaryGaugeReduction] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance]
    [Fact TransitionGroupoidLaws] [Fact LocalIsometryNaturality] [Fact FirstRepBasePointOrbitMapBijective] [Fact SeedOrbitPolynomialBound] [Fact HasSmoothOperations] [Fact AtlasPropertiesHold] :
    ScalarsCurrentsChartIndependent := by
  intro δ₀ n hT X _ _ _ _ _ _ _ 𝒜 B S Ω hok
  have hA : AtlasPropertiesHold := @Fact.out AtlasPropertiesHold _
  have h𝒜 : 𝒜.IsAdmissible := hA 𝒜
  have hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary := @Fact.out BifundamentalDoubletFirstRepIsQuaternionicUnitary _
  have hW : TwistedConnectionCovariance := @Fact.out TwistedConnectionCovariance _
  have hSB : SeedAndUnitaryGaugeReduction := @Fact.out SeedAndUnitaryGaugeReduction _
  have hE : FieldEquationTransitionCovariance := @Fact.out FieldEquationTransitionCovariance _
  have hS : PrincipalSymbolEquivariance := @Fact.out PrincipalSymbolEquivariance _
  have hC : TransitionGroupoidLaws := @Fact.out TransitionGroupoidLaws _
  have hI : LocalIsometryNaturality := @Fact.out LocalIsometryNaturality _
  have hX : FirstRepBasePointOrbitMapBijective := @Fact.out FirstRepBasePointOrbitMapBijective _
  have hP : SeedOrbitPolynomialBound := @Fact.out SeedOrbitPolynomialBound _
  have hM : HasSmoothOperations := @Fact.out HasSmoothOperations _
  refine ⟨fun c hc => DiagonalTransitionInvariance.isContinuous_localized_densities hW hSB hV hE hS hP hM hT h𝒜 hok c hc,
    fun c O α φ _ hO hOΩ hu => ?_⟩
  intro B0 B'
  exact DiagonalTransitionInvariance.perturbation_isContinuous_and_currents_covariant hW hSB hV hE hS hC hI hX hT h𝒜 hok c O α φ hO hOΩ hu

instance instFactScalarsCurrentsChartIndependent
    [Fact TwistedConnectionCovariance] [Fact SeedAndUnitaryGaugeReduction] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance]
    [Fact TransitionGroupoidLaws] [Fact LocalIsometryNaturality] [Fact FirstRepBasePointOrbitMapBijective] [Fact SeedOrbitPolynomialBound] [Fact HasSmoothOperations] [Fact AtlasPropertiesHold] :
    Fact ScalarsCurrentsChartIndependent := ⟨scalarsCurrentsChartIndependent⟩

end MonopoleEquations
