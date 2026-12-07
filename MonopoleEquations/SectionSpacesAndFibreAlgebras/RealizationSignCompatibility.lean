import MonopoleEquations.SectionSpacesAndFibreAlgebras.DeformationOperatorInvertibility
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealizationDegreeSign

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B}
  {J : Set ℝ}

theorem regular_iff_invertible_and_sign_mul_eq [Fact DeformationOperatorProperties] [Fact RealizationPerturbationAdmissible] [Fact SmoothCompositionDifferentiable] [Fact DeformationOperatorSplitting] [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid]
    [Fact GeometricIrreducibleIff] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGaugeRegularity] [Fact LevelCompletionFiniteIndex] [Fact SplittingExtendsToCompletedLevel] [Fact ContinuousExtensionProperties]
    [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact OperatorsWithSymbolElliptic] [Fact BundlePairAxioms] [Fact HypoellipticConsequences] [Fact RelativeSignCalculus]
    [Fact ApproximableIsClosedIdeal] [Fact BundleCocyclesOrthogonal] [Fact AtlasShrinkingExists]
    (hP : QuaternionicRepresentation.IsQuaternionicUnitary P) (ℛ : OrientedCompletedRealization 𝒟 J) {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ)
    (ht : t ∈ J) (u : B.configCocycle.smoothSections) :
    ((𝒟.metric t).IsRegular (𝒟.coupling t) (N t) (𝒟.configuration t u.1) ↔
      ((ℛ.perturbedSystem N univ).deformationOperator t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u)).IsInvertible) ∧
    (ℛ.configurationSign N t u = 1 ∨ ℛ.configurationSign N t u = -1) ∧
    ∀ u' : B.configCocycle.smoothSections, (𝒟.metric t).HasTrivialStabilizer (𝒟.configuration t u.1) → (𝒟.metric t).IsRegular (𝒟.coupling t) (N t) (𝒟.configuration t u.1) →
      (𝒟.metric t).IsRegular (𝒟.coupling t) (N t) (𝒟.configuration t u'.1) →
      ℛ.configurationSign N t u * ℛ.configurationSign N t u' = (𝒟.metric t).configurationRelativeSign (𝒟.coupling t) (N t) (𝒟.configuration t u.1) (𝒟.configuration t u'.1) := by
  refine (exists_gaugeFixedScale_prodEquiv hP ℛ t u).elim fun σW h1 => h1.elim fun pL h2 => h2.elim fun pY h3 =>
    h3.elim fun e h => ?_
  have hco := h.1
  have hpt := h.2.1
  have hbY := h.2.2.1
  have hbL := h.2.2.2.1
  have he := h.2.2.2.2
  refine (exists_isDeformationOperator_regular_iff_isInvertible hP ℛ hN t u σW hco pL pY hpt hbY hbL e he).elim fun TN hu => ?_
  refine ⟨hu.2.2.trans ((isInvertible_comp_iff e _).symm.trans
    (Iff.of_eq (congrArg ContinuousLinearMap.IsInvertible hu.2.1.symm))), relativeSign_eq_one_or_neg_one _ _, ?_⟩
  intro u' hIrr hReg hReg'
  refine (exists_isDeformationOperator_regular_iff_isInvertible hP ℛ hN t u' σW hco pL pY hpt hbY hbL e he).elim fun TN' hu' => ?_
  have hE := hu.2.2.1 hReg
  have hE' := hu'.2.2.1 hReg'
  have hRP := (Fact.out : RealizationPerturbationAdmissible) X 𝒜 r s V P hP B 𝒟 J ℛ N hN
  have hDom : 𝒟.IsAdmissibleDomain univ := ⟨fun _ _ _ _ _ => trivial,
    fun _ _ => ⟨((Fact.out : AtlasShrinkingExists) X 𝒜).2.1.some, 1, one_pos, fun _ _ _ => trivial⟩⟩
  have hGood := (hRP.2 univ hDom).2.2
  have hV : ℛ.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric
  have hΩ : (t, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ ℛ.gaugeSystem.domain :=
    (((Fact.out : LevelCompletionGaugeRegularity) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion).2 t u).2
      ⟨ht, ((Fact.out : GeometricIrreducibleIff) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric t u).2 hIrr⟩
  have hmem : (t, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ (ℛ.perturbedSystem N univ).domain := ⟨hΩ, 1, one_pos, fun _ _ => trivial⟩
  have hinv := hGood.invariantOrientation.isInvertible_and_isFiniteRankLimit_sub t _ hmem
  have hC := (congrArg (fun A => IsFiniteRankLimit (A.prod (0 : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1) →L[ℝ] RealCoordinateSpace 0) - ℛ.referenceOperator t)) hu.2.1).mp
    hinv.2
  have hSF := (((Fact.out : LevelCompletionFiniteIndex) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion).1 t
    (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u')).2 (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u)
  have hK := compact_deformationOperator_withFieldEquation_add_sub ℛ.scaledSystem ℛ.isLevelCompletion (ℛ.perturbationTerm N) (ℛ.gaugeSystem.domain ∩ ℛ.completedDomain univ) t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u)
    (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u') (hasFDerivAt_perturbation hP ℛ hN t _).differentiableAt
    (hasFDerivAt_perturbation hP ℛ hN t _).differentiableAt hSF (hRP.1.isFiniteRankLimit_fderiv t _ (mem_univ _))
    (hRP.1.isFiniteRankLimit_fderiv t _ (mem_univ _))
  have hC' := (congrArg₂ (fun A A' : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1) →L[ℝ] ℛ.scaledSystem.equationScale.CompletedLevel 7 × ℛ.scaledSystem.infinitesimalScale.CompletedLevel 7 => IsFiniteRankLimit (A' - A))
    hu.2.1 hu'.2.1).mp hK
  have hcfg := ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric t).1
  have hrs := ((Fact.out : DeformationOperatorProperties) X 𝒜 r s V P hP B (𝒟.metric t) (𝒟.coupling t) (N t) (isEquivariantPointwisePerturbation_const hN t)
    (𝒟.configuration t u.1) (hcfg u)).2.2.2.2 (𝒟.configuration t u'.1) (hcfg u') hReg hReg' ℛ.scaledSystem.configScale σW TN TN'
    ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm hco hu.1 hu'.1
  have key := relativeSign_mul_relativeSign_prod_zero (ℛ.referenceOperator t) e _ _ hinv.1 hE hE' hC hC'
  have hs := congrArg (fun A => relativeSign (ℛ.referenceOperator t) (A.prod (0 : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1) →L[ℝ] RealCoordinateSpace 0))) hu.2.1
  have hs' := congrArg (fun A => relativeSign (ℛ.referenceOperator t) (A.prod (0 : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1) →L[ℝ] RealCoordinateSpace 0))) hu'.2.1
  exact (congrArg₂ (· * ·) hs hs').trans (key.trans hrs.symm)

end RealizationDegreeSign

theorem realizationSignCompatible [Fact DeformationOperatorProperties] [Fact RealizationPerturbationAdmissible] [Fact SmoothCompositionDifferentiable] [Fact DeformationOperatorSplitting] [Fact GeometricSystemCorrespondence]
    [Fact ScaledSystemValid] [Fact GeometricIrreducibleIff] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGaugeRegularity] [Fact LevelCompletionFiniteIndex] [Fact SplittingExtendsToCompletedLevel]
    [Fact ContinuousExtensionProperties] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact OperatorsWithSymbolElliptic] [Fact BundlePairAxioms] [Fact HypoellipticConsequences]
    [Fact RelativeSignCalculus] [Fact ApproximableIsClosedIdeal] [Fact BundleCocyclesOrthogonal] [Fact AtlasShrinkingExists] : RealizationSignProperties := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 J ℛ N hN t ht u
  exact RealizationDegreeSign.regular_iff_invertible_and_sign_mul_eq hP ℛ hN t ht u

instance instFactRealizationSignProperties
    [Fact DeformationOperatorProperties] [Fact RealizationPerturbationAdmissible] [Fact SmoothCompositionDifferentiable] [Fact DeformationOperatorSplitting] [Fact GeometricSystemCorrespondence]
    [Fact ScaledSystemValid] [Fact GeometricIrreducibleIff] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGaugeRegularity] [Fact LevelCompletionFiniteIndex] [Fact SplittingExtendsToCompletedLevel]
    [Fact ContinuousExtensionProperties] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact OperatorsWithSymbolElliptic] [Fact BundlePairAxioms] [Fact HypoellipticConsequences]
    [Fact RelativeSignCalculus] [Fact ApproximableIsClosedIdeal] [Fact BundleCocyclesOrthogonal] [Fact AtlasShrinkingExists] : Fact RealizationSignProperties := ⟨realizationSignCompatible⟩
end MonopoleEquations
