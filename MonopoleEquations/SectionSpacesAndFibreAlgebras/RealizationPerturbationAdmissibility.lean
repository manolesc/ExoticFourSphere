import MonopoleEquations.SectionSpacesAndFibreAlgebras.PerturbationEquivarianceEstimates
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open RealizationPerturbation

theorem realizationPerturbationAdmissible [Fact SmoothCompositionDifferentiable] [Fact SmoothCompositionContinuous] [Fact OperationsPreserveAdmissibility] [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence]
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact ChartJetNormBound] [Fact BundleCocyclesOrthogonal] [Fact FibreAlgebraOperationsContinuousLinear]
    [Fact LocalOperatorsExist] : RealizationPerturbationAdmissible := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 J ℛ N hN
  have hE : ContinuousExtensionProperties := Fact.out
  have hV : ℛ.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric
  obtain ⟨hκX, hκY, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have hf : ContDiff ℝ ∞ fun z : ℝ × ℛ.scaledSystem.configScale.CompletedLevel (7 + 1) =>
      superpositionOperator ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale (7 + 1) (fun t a y w => N t a y w.snd) z.1 z.2 :=
    ((Fact.out : SmoothCompositionDifferentiable) X 𝒜 _ B.configCocycle hκX _ B.equationCocycle hκY ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm ℛ.isGeometric.equationScale_isEquivalentToCoordinateNorm _ (isFib_comp_snd hN)
      (7 + 1) (by norm_num)).1.1
  have heqv := neg_inclusion_action_eq_of_smooth_equivariant ℛ.scaledSystem hE hV ℛ.isLevelCompletion _
    (fun t => (hf.comp (contDiff_const.prodMk contDiff_id)).continuous)
    (composition_gaugeAction_equivariant Fact.out Fact.out Fact.out Fact.out Fact.out hP ℛ.isGeometric hN)
  have hpert : ℛ.gaugeSystem.IsEquivariantPerturbation univ (ℛ.perturbationTerm N) := pert_neg_inclusion_of_contDiff ℛ.scaledSystem Fact.out Fact.out hV _ hf heqv
  refine ⟨hpert, fun O hO => ?_⟩
  have hinv := mem_of_gaugeAction_mem Fact.out Fact.out hP ℛ.isGeometric hO
  have hOI : ℛ.gaugeSystem.IsOpenInvariant (ℛ.completedDomain O) :=
    ⟨isOpen_completionInteriorDomain _ _ _, fun t x g hx => action_mem_completionInteriorDomain_of_realizes ℛ.scaledSystem hE hV ℛ.isLevelCompletion ℛ.isOrientedIndexZero.isAdmissible O hinv t x g hx⟩
  exact ⟨hOI, fun t u => ⟨mem_of_mem_completionInteriorDomain _ _ _, mem_completionInteriorDomain_of_mem Fact.out hE Fact.out hP ℛ.isGeometric hO t u⟩,
    good_withF_add_of_pert Fact.out ℛ.isOrientedIndexZero _ hOI _ hpert⟩

instance instFactRealizationPerturbationAdmissible
    [Fact SmoothCompositionDifferentiable] [Fact SmoothCompositionContinuous] [Fact OperationsPreserveAdmissibility] [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence]
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact ChartJetNormBound] [Fact BundleCocyclesOrthogonal] [Fact FibreAlgebraOperationsContinuousLinear]
    [Fact LocalOperatorsExist] : Fact RealizationPerturbationAdmissible := ⟨realizationPerturbationAdmissible⟩
end MonopoleEquations
