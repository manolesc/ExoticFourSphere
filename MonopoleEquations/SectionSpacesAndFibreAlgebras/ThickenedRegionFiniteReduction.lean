import MonopoleEquations.SectionSpacesAndFibreAlgebras.GeometricPathGaugeLimits
import MonopoleEquations.ThickenedFiniteIndexSystems.EquivariantKernelSection
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

theorem ThickeningSmoothConvergence.mem_of_act_mem_of_invariant {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
    [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G} (hV : 𝒢.IsAdmissible) {O : Set (ℝ × X)}
    (hO : ∀ t x g, (t, x) ∈ O → (t, 𝒢.action t g x) ∈ O) {a : ℝ} {x y : X} {γ : G} (hx : (a, x) ∈ 𝒢.zeroSet)
    (h : 𝒢.action a γ x = y) (hy : (a, y) ∈ 𝒢.zeroSet → (a, y) ∈ O) : (a, x) ∈ O := by
  subst h
  have h1 : 𝒢.fieldEquation a (𝒢.action a γ x) = 0 := by
    rw [hV.equation_act a x γ hx.1, show 𝒢.fieldEquation a x = 0 from hx.2, map_zero]
  have h2 := hO a _ γ⁻¹ (hy ⟨hV.act_mem_domain a x γ hx.1, h1⟩)
  rwa [← hV.act_mul, inv_mul_cancel, hV.act_one] at h2

open ThickeningSmoothConvergence

theorem thickenedRegion_hasFiniteDimensionalReduction [Fact GeometricSystemCorrespondence] [Fact GeometricThickeningFormulas] [Fact ThickenedZeroIffSolution] [Fact TopologicalChargeIndepConnection] [Fact SolutionsNaturalUnderBundleIso]
    [Fact CurvatureGaugeCovariant] [Fact ThickenedSolutionHasSectionRepresentative] [Fact TendstoAfterGaugeIsomorphism] [Fact ScaleConvergenceIffSmoothConvergence] [Fact BundleCocyclesOrthogonal] [Fact HasAssociatedBundleCocycles] [Fact ContinuousExtensionProperties]
    [Fact ExistsLevelCompletion] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure]
    [Fact ThickeningDimensionFormula] [Fact SmallSolutionRegionIsGood] [Fact GeometricThickeningExists] [Fact GeometricThickeningAdmissibleWithIndex] [Fact ExtendedEquationZeroIffSolution] [Fact CompletedDomainOpenInvariant] [Fact ExtensionDomainsAdmissible]
    [Fact ThickeningCompletionExists] [Fact ThickenedZeroSetDescription] [Fact ThickenedModelExists] [Fact ThickenedModelDegreeEq] [Fact OrientedCompletionRealizationZeroSet] : ExistsFiniteDimensionalReductionWithDegree := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p b ε δ ch J hJ ℛ
  have hP := hS.isAdmissible
  obtain ⟨δ', hδ', hle, hJ'⟩ := exists_Ioo_subset_of_Icc_subset ℛ.isOpen_parameters hJ ch.isAdmissible_and_bounds.2.2.2.2.1
  obtain ⟨Θ, hΘ⟩ := (Fact.out : GeometricThickeningExists) X 𝒜 r s V P hP B 𝒟 p ch.isAdmissible_and_bounds.1
  have hV := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric
  have hΘV := ((Fact.out : GeometricThickeningAdmissibleWithIndex) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric p ch.isAdmissible_and_bounds.1 Θ hΘ).1
  have hE := (((Fact.out : ExtendedEquationZeroIffSolution) X 𝒜 r s V P hP B 𝒟 p.extension ch.extension_isAdmissible_onRegion).2 ℛ.scaledSystem ℛ.isGeometric ℛ.extensionTerm ℛ.constraintMap ℛ.isGeometricExtension).1
  obtain ⟨hD1, hD0⟩ := (Fact.out : ExtensionDomainsAdmissible) X 𝒜 r s V P hP B 𝒟 p.extension ch.extension_isAdmissible_onRegion
  have hH := (Fact.out : CompletedDomainOpenInvariant) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.groupToAlgebra ℛ.isLevelCompletion
  obtain ⟨o0, d0⟩ := hH _ (hD0 b δ')
  obtain ⟨o1, -⟩ := hH _ hD1
  have C : GeometricPathSetting 𝒟 p b ε δ δ' ℛ.scaledSystem Θ ℛ.extensionTerm ℛ.constraintMap := ⟨hP, hS.hasConvexCharts, ch, hδ', hle, ℛ.isGeometric, hΘ, ℛ.isGeometricExtension, d0⟩
  obtain ⟨k, hk, hG, hd⟩ := C.exists_pos_isGoodSection_dimension hB ℛ.index_eq hJ'
  have hsub : ℛ.scaledSystem.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ') ⊆ ℛ.scaledSystem.configScale.completedDomain (7 + 1) (𝒟.extensionDomain p.extension) :=
    fun z ⟨e, he, h⟩ => ⟨e, he, fun z' hz' => (h z' hz').1⟩
  obtain ⟨T, hT⟩ := (Fact.out : ThickeningCompletionExists) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.groupToAlgebra ℛ.isLevelCompletion _ _ p.numWords Θ hΘV
    (ℛ.scaledSystem.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ')) ε k
  obtain ⟨hgood, hZ, hsm, -⟩ := (Fact.out : OrientedCompletionRealizationZeroSet) X 𝒜 r s V P hP B 𝒟 p.extension J ℛ ch.extension_isAdmissible_onRegion
  obtain ⟨z1, z2, z3, -, -, z6, -⟩ := (Fact.out : ThickenedZeroSetDescription) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.groupToAlgebra ℛ.isLevelCompletion
    _ ℛ.extensionTerm ℛ.constraintMap hE _ _ p.numWords Θ hΘV _ _ ε k T hT p.constraintIndex ℛ.isOpen_parameters o0 o1 hsub ch.isAdmissible_and_bounds.2.2.1 hG
  obtain ⟨t2, sc, K, D, W, cen, ψ, fr, hK, u, ξ, χ, L⟩ := (Fact.out : ThickenedModelExists) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem
    ℛ.groupToAlgebra ℛ.isLevelCompletion _ ℛ.extensionTerm ℛ.constraintMap hE _ _ p.numWords Θ hΘV _ _ ε k T hT p.constraintIndex ℛ.isOpen_parameters o0 o1 hsub ch.isAdmissible_and_bounds.2.2.1 hG _ hgood.invariantOrientation hk
  refine ⟨k, _, _, t2, sc, K, fun i y => 𝒟.thickenedState (K.time y) (u i y) (ξ i y), fun i y a => toExtendedFamily (χ i y a),
    ⟨C.isRegular_of_isRegionLift hB hd L, C.exists_gauge_thickenedState_eqOn_of_overlap L, C.tendsto_lift_configuration_and_frame hB L, C.exists_tendsto_point_of_bounded_section hB L⟩, fun a ha n hn => ?_⟩
  refine (Fact.out : ThickenedModelDegreeEq) _ _ _ _ _ _ z1 _ _ _ k z3 _ hgood.invariantOrientation D W K cen ψ fr hK z2 a
    (fun x hx => (z6 a x ?_ hx).2) n hn
  obtain ⟨γ, v, hv⟩ := hsm (a, x) hx
  refine mem_of_act_mem_of_invariant (𝒢 := ℛ.extendedSystem) hgood.isAdmissible o0.2 hx hv fun hz => ?_
  obtain ⟨-, y2, y3, -⟩ := (hZ a v).1 hz
  obtain ⟨b1, b2, -⟩ := ch.solutions_bounded_and_free a ha _ y3 y2
  have hm : (a, v) ∈ 𝒟.boundedRegion p.extension b δ' := ⟨y2, ⟨by linarith [ha.1], by linarith [ha.2]⟩, fun c y hy =>
    ⟨(b1 c y hy).trans_lt (lt_add_one b), (b2 c y hy).trans_lt (lt_add_one b)⟩⟩
  exact (d0 a v).2 hm

instance instFactLocalModelEquationsCorrespond
    [Fact GeometricSystemCorrespondence] [Fact GeometricThickeningFormulas] [Fact ThickenedZeroIffSolution] [Fact TopologicalChargeIndepConnection] [Fact SolutionsNaturalUnderBundleIso]
    [Fact CurvatureGaugeCovariant] [Fact ThickenedSolutionHasSectionRepresentative] [Fact TendstoAfterGaugeIsomorphism] [Fact ScaleConvergenceIffSmoothConvergence] [Fact BundleCocyclesOrthogonal] [Fact HasAssociatedBundleCocycles] [Fact ContinuousExtensionProperties]
    [Fact ExistsLevelCompletion] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure]
    [Fact ThickeningDimensionFormula] [Fact SmallSolutionRegionIsGood] [Fact GeometricThickeningExists] [Fact GeometricThickeningAdmissibleWithIndex] [Fact ExtendedEquationZeroIffSolution] [Fact CompletedDomainOpenInvariant] [Fact ExtensionDomainsAdmissible]
    [Fact ThickeningCompletionExists] [Fact ThickenedZeroSetDescription] [Fact ThickenedModelExists] [Fact ThickenedModelDegreeEq] [Fact OrientedCompletionRealizationZeroSet] : Fact ExistsFiniteDimensionalReductionWithDegree :=
  ⟨thickenedRegion_hasFiniteDimensionalReduction⟩

end MonopoleEquations
