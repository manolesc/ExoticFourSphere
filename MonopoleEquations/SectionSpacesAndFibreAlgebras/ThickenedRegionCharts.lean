import MonopoleEquations.SectionSpacesAndFibreAlgebras.ThickeningChartGaugeTransform
import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningCompletionProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open ThickeningChartCongr

theorem thickenedRegion_hasLocalCharts [Fact ExistsDeformationPathOnEquivalentBundle] [Fact SourcesAreSmoothSections] [Fact GeometricSystemExists] [Fact ScaledSystemValid] [Fact GeometricThickeningExists]
    [Fact GeometricThickeningAdmissibleWithIndex] [Fact ExtendedEquationZeroIffSolution] [Fact ExistsLevelCompletion] [Fact ThickeningCompletionExists] [Fact SmallSolutionRegionIsGood] [Fact CompletedDomainOpenInvariant] [Fact ExtensionDomainsAdmissible]
    [Fact ThickenedSolutionHasSectionRepresentative] [Fact ZeroSetHasBoundedLocalCharts] [Fact GeometricIndexAndOrientation] [Fact ThickeningDimensionFormula] [Fact ThickenedZeroIffSolution] [Fact ScaleConvergenceIffSmoothConvergence]
    [Fact ThickeningCompletionFiniteIndexProperties] [Fact ThickeningCompletionSmoothValues] [Fact WordValuesAreSections] [Fact BundleCocyclesOrthogonal] [Fact HasAssociatedBundleCocycles]
    [Fact TendstoAfterGaugeIsomorphism] [Fact SolutionsNaturalUnderBundleIso] [Fact GeometricSystemCorrespondence] [Fact CurvatureGaugeCovariant] [Fact ContinuousExtensionProperties] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionExtendsSmoothData]
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] : HasRootChartsOfGoodRegion := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p b ε δ hp hpx hε hδ hG B₀ z₀ hz ht₀
  have hP : P.IsQuaternionicUnitary := hS.isAdmissible
  obtain ⟨𝒟', hM, hc, hη, hlev0⟩ := (Fact.out : ExistsDeformationPathOnEquivalentBundle) X 𝒜 r s V P hP B 𝒟 B₀
  have hlev : ∀ t A, (𝒟'.metric t).IsConnection A → TopologicalChargeGE 𝒟 B₀ t A := fun t A hA =>
    hlev0 z₀.time t z₀.configuration.potential A (by rw [hM]; exact hz.isSolution.isSmoothConfiguration.isConnection) hA hz.levelGe
  have hp₁ : p.IsAdmissible B₀.1 := by
    have hO := ((Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B (𝒟.metric 0) hP).2.1
    exact ⟨hp.1, fun i => (hO (p.word i) (hp.2.1 i)).1 B₀.1 B₀.2.1, hp.2.2.1, hp.2.2.2⟩
  obtain ⟨𝒮, hgeo⟩ := (Fact.out : GeometricSystemExists) X 𝒜 r s V P hP B₀.1 𝒟'
  have h𝒮 : 𝒮.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B₀.1 𝒟' 𝒮 hgeo
  obtain ⟨Θ, hΘ⟩ := (Fact.out : GeometricThickeningExists) X 𝒜 r s V P hP B₀.1 𝒟' p hp₁
  obtain ⟨hΘV, hind⟩ := (Fact.out : GeometricThickeningAdmissibleWithIndex) X 𝒜 r s V P hP B₀.1 𝒟' 𝒮 hgeo p hp₁ Θ hΘ
  obtain ⟨⟨σ, κ, hσκ⟩, hE⟩ := (Fact.out : ExtendedEquationZeroIffSolution) X 𝒜 r s V P hP B₀.1 𝒟' p.extension hpx
  obtain ⟨hExt, -⟩ := hE 𝒮 hgeo σ κ hσκ
  obtain ⟨G, _, 𝒢, val, hR⟩ := (Fact.out : ExistsLevelCompletion) _ _ _ _ _ 𝒮 h𝒮 7 le_rfl univ
  have hgood : ∀ t u (ξ : B₀.1.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords), (t, u) ∈ 𝒟'.boundedRegion p.extension b δ →
      (𝒟'.thickenedState t u ξ).IsSolution 𝒟'.metric 𝒟'.coupling 𝒟'.perturbation → (𝒟'.thickenedState t u ξ).normSq 𝒟'.metric < ε ^ 2 →
      (𝒟'.metric t).StabilizerActsTrivially (𝒟'.configuration t u.1) ∧ p.IsBlockwiseSurjective (𝒟'.metric t) (𝒟'.configuration t u.1) ∧
        (𝒟'.thickenedState t u ξ).LinearizationSurjective (𝒟'.metric t) (𝒟'.coupling t) := by
    intro t u ξ hO hs hn
    have hr := memThickenedRegion_of_mem_boundedRegion 𝒟 B₀ 𝒟' hM hc hη hlev hO hs hn
    obtain ⟨-, h1, h2, -, h3⟩ := hG B₀ _ hr ⟨hO.2.1.1.le, hO.2.1.2.le⟩
    rw [hM, hc]
    exact ⟨h1, h2, h3⟩
  have hz' : z₀.IsSolution 𝒟'.metric 𝒟'.coupling 𝒟'.perturbation := by rw [hM, hc, hη]; exact hz.isSolution
  obtain ⟨u₀, ξ₀, hEq0, hs0, hsec0, hsec0', -⟩ :=
    (Fact.out : ThickenedSolutionHasSectionRepresentative) X 𝒜 r s V P hP B₀.1 𝒟' p hp₁ hpx z₀ hz'
  have hIoo : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (-δ) (1 + δ) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hO0 : (z₀.time, u₀) ∈ 𝒟'.boundedRegion p.extension b δ :=
    mem_boundedRegion_of_memThickenedRegion 𝒟 B₀ 𝒟' hM hz rfl (hIoo _ ht₀) hEq0.2.1 hEq0.2.2.1
  have hn0 : (𝒟'.thickenedState z₀.time u₀ ξ₀).normSq 𝒟'.metric < ε ^ 2 := by
    have e1 : (𝒟'.thickenedState z₀.time u₀ ξ₀).stabilizedSection 𝒟'.metric = z₀.stabilizedSection 𝒟'.metric := hsec0.symm.trans hsec0'
    show ThickeningChoice.spinorParameterInner (𝒟'.metric z₀.time) ((𝒟'.thickenedState z₀.time u₀ ξ₀).stabilizedSection 𝒟'.metric) ((𝒟'.thickenedState z₀.time u₀ ξ₀).stabilizedSection 𝒟'.metric) < ε ^ 2
    rw [e1]
    have h := hz.normSq_lt
    rw [← hM] at h
    exact h
  obtain ⟨-, hOnto2, -⟩ := hgood _ _ _ hO0 hs0 hn0
  obtain ⟨hsurj, hdimT, hqle, hcDef, hcD⟩ :=
    (Fact.out : ThickeningDimensionFormula) X 𝒜 r s V P hP B₀.1 𝒟' p hp₁ Θ hΘ z₀.time u₀ hOnto2
  have hnn : 0 ≤ -B₀.1.spinorPair.index (𝒟'.metric 0).frameGeometry + 2 * (p.numWords : ℤ) := by
    obtain ⟨T₀, hT₀⟩ := (Fact.out : ThickeningCompletionExists) _ _ _ _ _ 𝒮 h𝒮 7 le_rfl univ G 𝒢 val hR _ _ p.numWords Θ hΘV univ ε 0
    have hF := ((Fact.out : ThickeningCompletionFiniteIndexProperties) _ _ _ _ _ 𝒮 h𝒮 7 le_rfl univ G 𝒢 val hR _ _ p.numWords Θ hΘV univ ε 0
      T₀ hT₀).2.2.2.1 z₀.time (𝒮.configScale.toCompletedLevel (7 + 1) u₀)
    have hV := ((Fact.out : ThickeningCompletionSmoothValues) _ _ _ _ _ 𝒮 h𝒮 7 le_rfl univ G 𝒢 val hR _ _ p.numWords Θ hΘV univ ε 0
      T₀ hT₀ z₀.time u₀).2.2.1
    have h0 := index_nonneg_of_surjective hF.1 (hV.2 hsurj)
    rw [hF.2, hind] at h0
    rw [hcD 0]
    exact h0
  obtain ⟨r', hr'⟩ : ∃ r' : ℕ, -B₀.1.spinorPair.index (𝒟'.metric 0).frameGeometry + 2 * (p.numWords : ℤ) = r' :=
    ⟨_, (Int.toNat_of_nonneg hnn).symm⟩
  obtain ⟨hGoodS, hRg⟩ := (Fact.out : SmallSolutionRegionIsGood) X 𝒜 r s V P hP B₀.1 𝒟' 𝒮 hgeo p hp₁ hpx Θ hΘ σ κ hσκ
    b ε δ univ r' (subset_univ _) hr' hgood
  have hRg0 : Θ.IsRegularRegionPoint 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟'.boundedRegion p.extension b δ)) ε z₀.time u₀ ξ₀ :=
    (hRg _ _ _).2 ⟨hO0, hs0, hsec0, hn0⟩
  obtain ⟨T, hT⟩ := (Fact.out : ThickeningCompletionExists) _ _ _ _ _ 𝒮 h𝒮 7 le_rfl univ G 𝒢 val hR _ _ p.numWords Θ hΘV
    (𝒮.configScale.completedDomain (7 + 1) (𝒟'.boundedRegion p.extension b δ)) ε r'
  have hDom := (Fact.out : ExtensionDomainsAdmissible) X 𝒜 r s V P hP B₀.1 𝒟' p.extension hpx
  have hO₀ := ((Fact.out : CompletedDomainOpenInvariant) X 𝒜 r s V P hP B₀.1 𝒟' 𝒮 hgeo 7 le_rfl univ G 𝒢 val hR _
    (hDom.2 b δ)).1
  have hO₁ := ((Fact.out : CompletedDomainOpenInvariant) X 𝒜 r s V P hP B₀.1 𝒟' 𝒮 hgeo 7 le_rfl univ G 𝒢 val hR _ hDom.1).1
  have hsub : 𝒮.configScale.completedDomain (7 + 1) (𝒟'.boundedRegion p.extension b δ) ⊆ 𝒮.configScale.completedDomain (7 + 1) (𝒟'.extensionDomain p.extension) :=
    fun z ⟨e, he, h⟩ => ⟨e, he, fun z' hz' => (h z' hz').1⟩
  obtain ⟨-, hchart⟩ := (Fact.out : ZeroSetHasBoundedLocalCharts) _ _ _ _ _ 𝒮 h𝒮 7 le_rfl univ G 𝒢 val hR p.extension.numConstraints σ κ hExt
    _ _ p.numWords Θ hΘV _ _ ε r' T hT p.constraintIndex isOpen_univ hO₀ hO₁ hsub hε hGoodS z₀.time u₀ ξ₀ hRg0
  have hindT := ((Fact.out : GeometricIndexAndOrientation) X 𝒜 r s V P hP B₀.1 𝒟' 𝒮 hgeo 7 le_rfl univ G 𝒢 val hR).1 z₀.time 0
  have hd : p.finrankSpan (B₀.metric 𝒟.metric z₀.time) z₀.configuration = p.finrankSpan (𝒟'.metric z₀.time) (𝒟'.configuration z₀.time u₀.1) := by
    rw [← hM]
    exact thickeningDimension_congr hP hp₁ (𝒟'.metric z₀.time) ⟨hs0.isSmoothConfiguration, hs0.matterField_mem_smoothSections⟩ ⟨hz'.isSmoothConfiguration, hz'.matterField_mem_smoothSections⟩
      (fun a x hx => (hEq0.2.1 a hx).symm) (fun a x hx => (hEq0.2.2.1 a hx).symm)
  rw [hd]
  refine ⟨by omega, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, 1 + p.numWords + p.finrankSpan (𝒟'.metric z₀.time) (𝒟'.configuration z₀.time u₀.1) - p.extension.numConstraints = 1 + n :=
    ⟨p.numWords + p.finrankSpan (𝒟'.metric z₀.time) (𝒟'.configuration z₀.time u₀.1) - p.extension.numConstraints, by omega⟩
  rw [hn]
  have hnZ : index (𝒢.deformationOperator z₀.time 0) + r' - p.extension.numConstraints = n := by
    have h1 : (n : ℤ) = p.numWords + p.finrankSpan (𝒟'.metric z₀.time) (𝒟'.configuration z₀.time u₀.1) - p.extension.numConstraints := by omega
    rw [hindT, hcDef, ← hr', hcD 0, h1, hdimT]
    ring
  obtain ⟨D, tc, uc, ξc, χc, hDreg, hDb, ⟨C, hL⟩, W, hW, hWrep⟩ := hchart n hnZ
  refine ⟨r', D, fun ζ => 𝒟'.thickenedState (tc ζ) (uc ζ) (ξc ζ), fun ζ i => toExtendedFamily (χc ζ i), ?_, ?_, ?_, ?_⟩
  · intro ζ hζ
    obtain ⟨hRgζ, hFr⟩ := hDreg ζ hζ
    obtain ⟨hO, hs, -, hn⟩ := (hRg _ _ _).1 hRgζ
    refine ⟨memThickenedRegion_of_mem_boundedRegion 𝒟 B₀ 𝒟' hM hc hη hlev hO hs hn, ?_⟩
    have := ((Fact.out : ThickenedZeroIffSolution) X 𝒜 r s V P hP B₀.1 𝒟' 𝒮 hgeo p hp₁ hpx Θ hΘ σ κ hσκ
      (tc ζ) (uc ζ) (ξc ζ)).2.2 r' (χc ζ) hFr
    rw [hM] at this
    exact this
  · exact exists_dist_bound_proj_of_dist_bound (t := tc) (x := fun ζ => 𝒮.configScale.toCompletedLevel (7 + 1) (uc ζ)) (y := fun ζ => Θ.toExtendedLevel 7 (ξc ζ))
      (w := fun ζ a => Θ.toExtendedLevel 7 (χc ζ a)) hL
  · have hKX : B₀.1.configCocycle.IsOrthogonalCocycle := ((Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B₀.1).1
    have hKM : B₀.1.negativeActionCocycle.IsOrthogonalCocycle :=
      (show B₀.1.HasOrthogonalAssociatedCocycles B₀.1.adjointCocycle from (@Fact.out HasAssociatedBundleCocycles _) B₀.1.adjointCocycle hP).negativeActionCocycle_isOrthogonalCocycle
    have hCX := ((Fact.out : ScaleConvergenceIffSmoothConvergence) X 𝒜 r s V P hP B₀.1 𝒟' _ B₀.1.configCocycle hKX 𝒮.configScale hgeo.configScale_isEquivalentToCoordinateNorm).2.2
    have hCM := ((Fact.out : ScaleConvergenceIffSmoothConvergence) X 𝒜 r s V P hP B₀.1 𝒟' _ B₀.1.negativeActionCocycle hKM Θ.sectionScale hΘ.isEquivalentToCoordinateNorm_sectionScale).2.2
    have hLt : LipschitzOnWith C tc D :=
      (LipschitzWith.prod_fst.comp_lipschitzOnWith hL).weaken (by simp)
    have hLu : LipschitzOnWith C (fun ζ => 𝒮.configScale.toCompletedLevel (7 + 1) (uc ζ)) D :=
      ((LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).comp_lipschitzOnWith hL).weaken (by simp)
    have hLχ : ∀ i, LipschitzOnWith C (fun ζ => Θ.sectionScale.toCompletedLevel (7 + 1) (χc ζ i).1) D := fun i =>
      ((LipschitzWith.prod_fst.comp ((LipschitzWith.eval i).comp (LipschitzWith.prod_snd.comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd)))).comp_lipschitzOnWith hL).weaken (by simp)
    intro a
    have hUa : IsOpen (𝒜.chartTarget a) := DegreeHomotopyInvariance.isOpen_chartTarget a
    obtain ⟨hu2, hA2⟩ := hCX _ D uc tc C hDb hLu hLt a
    refine ⟨?_, iteratedFDerivTwoDistBoundedOnCompacts_clm_comp hUa (fun ζ _ => DegreeHomotopyInvariance.contDiffOn_section (uc ζ) a) (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) hu2,
      fun i => (hCM _ D (fun ζ => (χc ζ i).1) tc C hDb (hLχ i) hLt a).1⟩
    exact iteratedFDerivTwoDistBoundedOnCompacts_add hUa (fun ζ _ => (𝒟'.isConnection_referencePotential (tc ζ)).smooth a)
      (fun ζ _ => (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp_contDiffOn (DegreeHomotopyInvariance.contDiffOn_section (uc ζ) a)) hA2
      (iteratedFDerivTwoDistBoundedOnCompacts_clm_comp hUa (fun ζ _ => DegreeHomotopyInvariance.contDiffOn_section (uc ζ) a) (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) hu2)
  · exact eventually_exists_chart_eqOn_gaugeTransform hP hS.hasConvexCharts 𝒟 B₀ 𝒟' hM hc hη hp hpx hp₁ hδ hgeo h𝒮 hΘ
      (Θ.IsRegularRegionPoint 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟'.boundedRegion p.extension b δ)) ε)
      (fun t u ξ h1 h2 h3 h4 => (hRg t u ξ).2 ⟨h1, h2, h3, h4⟩) ht₀ hEq0 hsec0 hsec0' hW hWrep

instance instFactChartModelsCorrespond
    [Fact ExistsDeformationPathOnEquivalentBundle] [Fact SourcesAreSmoothSections] [Fact GeometricSystemExists] [Fact ScaledSystemValid] [Fact GeometricThickeningExists]
    [Fact GeometricThickeningAdmissibleWithIndex] [Fact ExtendedEquationZeroIffSolution] [Fact ExistsLevelCompletion] [Fact ThickeningCompletionExists] [Fact SmallSolutionRegionIsGood] [Fact CompletedDomainOpenInvariant] [Fact ExtensionDomainsAdmissible]
    [Fact ThickenedSolutionHasSectionRepresentative] [Fact ZeroSetHasBoundedLocalCharts] [Fact GeometricIndexAndOrientation] [Fact ThickeningDimensionFormula] [Fact ThickenedZeroIffSolution] [Fact ScaleConvergenceIffSmoothConvergence]
    [Fact ThickeningCompletionFiniteIndexProperties] [Fact ThickeningCompletionSmoothValues] [Fact WordValuesAreSections] [Fact BundleCocyclesOrthogonal] [Fact HasAssociatedBundleCocycles]
    [Fact TendstoAfterGaugeIsomorphism] [Fact SolutionsNaturalUnderBundleIso] [Fact GeometricSystemCorrespondence] [Fact CurvatureGaugeCovariant] [Fact ContinuousExtensionProperties] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionExtendsSmoothData]
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] : Fact HasRootChartsOfGoodRegion := ⟨thickenedRegion_hasLocalCharts⟩

end MonopoleEquations
