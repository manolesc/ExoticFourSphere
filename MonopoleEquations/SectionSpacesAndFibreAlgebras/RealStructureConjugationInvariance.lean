import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConjugationInvolution
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open RealStructureConjugation

set_option maxHeartbeats 1600000 in
theorem realConjugationInvariance_holds
    [Fact DegreeNaturalityUnderIso] [Fact SameGermAlongZerosInvariance] [Fact OperationsPreserveAdmissibility] [Fact DegreeWellDefined] [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties]
    [Fact SmoothCompositionDifferentiable] [Fact SmoothCompositionContinuous] [Fact OrientationSignWellDefined] [Fact OrientationActionSignEqRelativeSign] [Fact RelativeSignCalculus] [Fact ApproximableIsClosedIdeal]
    [Fact IndexCalculus] [Fact DeformationOperatorSplitting] [Fact SplittingExtendsToCompletedLevel] [Fact ContinuousExtensionProperties] [Fact ConjFactorIsAutomorphism] [Fact CoordinateScaleDifferentialBounds]
    [Fact ExistsCoordinateScale] [Fact BundleCocyclesOrthogonal] [Fact FibreAlgebraOperationsContinuousLinear] [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence] [Fact GeometricIrreducibleIff]
    [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionIsProperAction] [Fact LevelCompletionFiniteIndex] [Fact LevelCompletionGaugeRegularity] [Fact BundlePairAxioms]
    [Fact ExistsOperatorsWithSymbols] : RealizationDegreeChargeConjInvariant := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 J ℛ N O O' t b cc _ hN hO hO' hc hk hpos hη hNc hOO n hn
  have hE : ContinuousExtensionProperties := Fact.out
  have hA : ConjFactorIsAutomorphism := Fact.out
  have hGD : GeometricSystemCorrespondence := Fact.out
  have hV : ℛ.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric
  obtain ⟨vX, vY, vL, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨CX, α, hX, hα, hαα⟩ := exists_involution_completedLevel hE Fact.out vX (isConstantBundleMap_configCocycle_conj hA hc hk)
    (fun w => withLp_prod_ext (cotangentTensorMap_conj_conj hA w.fst) (conj_conj hc w.snd)) ℛ.scaledSystem.configScale ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm (7 + 1)
  obtain ⟨CY, β, hY', hβ, hββ⟩ := exists_involution_completedLevel hE Fact.out vY (isConstantBundleMap_equationCocycle_conj hA hc hk)
    (fun w => withLp_prod_ext (selfDualTensorMap_conj_conj hA w.fst) (conj_conj hc w.snd)) ℛ.scaledSystem.equationScale ℛ.isGeometric.equationScale_isEquivalentToCoordinateNorm 7
  have hY : ∀ u a x, (CY u).1 a x = EquationFibre.chargeConj b cc (u.1 a x) := hY'
  obtain ⟨CL, γ, hL, hγ, -⟩ := exists_involution_completedLevel hE Fact.out vL (isConstantBundleMap_adjointCocycle_conj hA hk)
    (fun w => ((hA r s b).2.2.2.1 w).2) ℛ.scaledSystem.infinitesimalScale ℛ.isGeometric.infinitesimalScale_isEquivalent 7
  obtain ⟨u₀, hrel⟩ := exists_isConjugateSection_add hGD hP ℛ.isGeometric hA hc hk CX hX t
  have hinv := affine_involutive ℛ.scaledSystem.configScale (7 + 1) CX u₀ α hα hαα ((hrel _).unique ((hrel 0).isConjugateSection_symm hA hc))
  have hg := exists_action_affine_conj hE Fact.out Fact.out hV ℛ.isLevelCompletion t CX u₀ CY α hα β hβ Fact.out (fun w hw => by
    obtain ⟨w', hw', h1, h2⟩ := exists_gauge_isConjugateSection_act (t := t) hGD hP ℛ.isGeometric hA hc hk CY hY Fact.out hw
    exact ⟨w', hw', fun u => (h1 _ _ (hrel u)).unique (hrel _), h2⟩)
  have hF := fieldEquation_affine_conj hE Fact.out Fact.out hV ℛ.isLevelCompletion t CX u₀ CY α hα β hβ
    (fun u => equations_conj_of_isConjugateSection hGD hP ℛ.isGeometric hA hc CY hY hη (hrel u))
  have hδ := gaugeFixing_affine_conj hE Fact.out Fact.out hV ℛ.isLevelCompletion t CX u₀ CL α hα γ hγ
    (fun u v => deformation_conj_of_isConjugateSection hGD hP ℛ.isGeometric hA hc CX hX CL hL (hrel u) v)
  have hp := perturbation_affineConj_eq hE hP ℛ hN t CX u₀ hrel α hα Fact.out Fact.out Fact.out hNc CY hY β hβ
  have hg' := fun g => (hg g).imp fun _ h => h.1
  have h12 := affineConj_mem_domain_of_mem_zeroSet hP ℛ hN t CX u₀ hrel α hα hA hc hk Fact.out Fact.out Fact.out Fact.out Fact.out
    hg' hO hO' (fun u u' h => (hOO u u' h.1 h.2).1)
  have h21 := affineConj_mem_domain_of_mem_zeroSet hP ℛ hN t CX u₀ hrel α hα hA hc hk Fact.out Fact.out Fact.out Fact.out Fact.out
    hg' hO' hO (fun u u' h => (hOO u' u (h.isConjugateSection_symm hA hc).1 (h.isConjugateSection_symm hA hc).2).2)
  have hs := relativeSign_conjugate_realization_eq_one Fact.out Fact.out Fact.out Fact.out hE Fact.out Fact.out Fact.out Fact.out Fact.out
    Fact.out Fact.out hGD Fact.out Fact.out Fact.out Fact.out hP ℛ t hpos CX hX CY hY CL hL α hα β hβ γ hγ
  have hRP := ((Fact.out : RealizationPerturbationAdmissible) X 𝒜 r s V P hP B 𝒟 J ℛ N hN).2
  exact hasDegree_withFieldEquation_of_affine_conj Fact.out Fact.out Fact.out Fact.out ℛ.gaugeSystem (fun t x => ℛ.gaugeSystem.fieldEquation t x + ℛ.perturbationTerm N t x)
    (ℛ.gaugeSystem.domain ∩ ℛ.completedDomain O) (ℛ.gaugeSystem.domain ∩ ℛ.completedDomain O') ℛ.referenceOperator (hRP O hO).2.2 (hRP O' hO').2.2 t α _ β γ hinv hββ hg
    (fun x => (congrArg₂ (· + ·) (hF x) (hp x)).trans (β.map_add _ _).symm) hδ h12 h21
    (fun x hx => hs x hx.1) n hn

instance instFactRealizationConjugation
    [Fact DegreeNaturalityUnderIso] [Fact SameGermAlongZerosInvariance] [Fact OperationsPreserveAdmissibility] [Fact DegreeWellDefined] [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties]
    [Fact SmoothCompositionDifferentiable] [Fact SmoothCompositionContinuous] [Fact OrientationSignWellDefined] [Fact OrientationActionSignEqRelativeSign] [Fact RelativeSignCalculus] [Fact ApproximableIsClosedIdeal]
    [Fact IndexCalculus] [Fact DeformationOperatorSplitting] [Fact SplittingExtendsToCompletedLevel] [Fact ContinuousExtensionProperties] [Fact ConjFactorIsAutomorphism] [Fact CoordinateScaleDifferentialBounds]
    [Fact ExistsCoordinateScale] [Fact BundleCocyclesOrthogonal] [Fact FibreAlgebraOperationsContinuousLinear] [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence] [Fact GeometricIrreducibleIff]
    [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionIsProperAction] [Fact LevelCompletionFiniteIndex] [Fact LevelCompletionGaugeRegularity] [Fact BundlePairAxioms]
    [Fact ExistsOperatorsWithSymbols] : Fact RealizationDegreeChargeConjInvariant := ⟨realConjugationInvariance_holds⟩

end MonopoleEquations
