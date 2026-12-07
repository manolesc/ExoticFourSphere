import MonopoleEquations.WeightedAnalysis.GenericPerturbations
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace OrbitGaugeEquivalence
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem mem_orbit_iff_weightedGaugeEquivalent [Fact GaugeGroupWeighted] [Fact WeightedGaugeLifts] [Fact RealizationFieldEquationFormulas] {D : CouplingPath} (hD : D.IsAdmissible) {𝒮 : D.GaugeSliceSystem}
    (h𝒮 : D.IsConcreteRealization 𝒮) (s : ℝ) (u u' : rapidEquivariantSubmodule fieldNegationSymmetry) :
    (∃ g ∈ 𝒮.gaugeGroup, 𝒮.gaugeAct s g u = u') ↔ WeightedGaugeEquivalent (D.weightParameter s) (D.torusParameter s) (D.configuration s u.1) (D.configuration s u'.1) := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨gaugeTransformation g, (Fact.out : GaugeGroupWeighted) D hD 𝒮 h𝒮 s g hg, fun z hz => ?_⟩
    exact (((Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 h𝒮 s u).2.2.2 z hz).2.2.2.1 g hg |>.1
  · rintro ⟨g, hg, hz⟩
    exact (Fact.out : WeightedGaugeLifts) D hD 𝒮 h𝒮 s g u u' hg hz

end OrbitGaugeEquivalence
open OrbitGaugeEquivalence
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem realizationOrbitCorrespondence_holds [Fact SectionVariationCorrespondence] [Fact GaugeGroupWeighted] [Fact WeightedGaugeLifts] [Fact ZeroRegularityCorrespondence] [Fact RealizationFieldEquationFormulas]
    [Fact WeightedGaugeGroupAction] [Fact AdmissiblePerturbationOperations] : FiniteRegularListCorrespondence := by
  intro D hD 𝒮 h𝒮 R₁ hR₁ R₂ n e N DN hP hN s l hZ hEx m
  have hmem : D.weightParameter s ∈ Icc (0 : ℝ) 1 := (hD.path_isAdmissible.admissibleAt s).mem_unitInterval
  obtain ⟨-, -, -, -, -, -, -, hcfg, htr⟩ := (Fact.out : WeightedGaugeGroupAction) (D.weightParameter s) hmem (D.torusParameter s)
  have heq : ∀ z, (linearCombination l e z).IsEquivariant := ((Fact.out : AdmissiblePerturbationOperations).1 R₁ R₂ _ n e l hP).isEquivariant
  have hR : (0 : ℝ) < R₁ := by linarith
  have hDZ := (Fact.out : ZeroRegularityCorrespondence) D hD 𝒮 h𝒮 R₁ hR₁ R₂ n e N DN hP hN s l
  have hV := ((Fact.out : SectionVariationCorrespondence) D hD 𝒮 h𝒮).1 s
  have symm : ∀ c c', WeightedConfiguration (D.weightParameter s) (D.torusParameter s) c → WeightedGaugeEquivalent (D.weightParameter s) (D.torusParameter s) c c' → WeightedGaugeEquivalent (D.weightParameter s) (D.torusParameter s) c' c :=
    fun c c' hc h => ((hcfg c hc).2.2.2.2 c' h).2.1
  have trans : ∀ c c' c'', WeightedConfiguration (D.weightParameter s) (D.torusParameter s) c → WeightedGaugeEquivalent (D.weightParameter s) (D.torusParameter s) c c' →
      WeightedGaugeEquivalent (D.weightParameter s) (D.torusParameter s) c' c'' → WeightedGaugeEquivalent (D.weightParameter s) (D.torusParameter s) c c'' :=
    fun c c' c'' hc h h' => ((hcfg c hc).2.2.2.2 c' h).2.2 c'' h'
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨fun i => D.configuration s (u i).1, ⟨fun i => (hZ _).1 (hu.isPerturbedZero i), fun i => (hDZ (u i)).2.1 (hu.isPerturbedRegular i),
      fun i j h => ?_, fun c' hc' => ?_⟩⟩
    · obtain ⟨g, hg, hgu⟩ := (mem_orbit_iff_weightedGaugeEquivalent hD h𝒮 s (u i) (u j)).2 h
      exact hu.eq_of_gaugeAct_eq i j g hg hgu
    · obtain ⟨u', hu'⟩ := hEx c' hc'
      have hs' := (htr D.firstCoupling D.secondCoupling R₁ _ c' _ heq hR hu' hc').1
      obtain ⟨i, g, hg, hgu⟩ := hu.exists_gaugeAct_eq u' ((hZ u').2 hs')
      exact ⟨i, trans _ _ _ (hV (u i)).2 ((mem_orbit_iff_weightedGaugeEquivalent hD h𝒮 s _ _).1 ⟨g, hg, hgu⟩) (symm _ _ hc'.1.weightedConfiguration hu')⟩
  · rintro ⟨c, hc⟩
    choose u hu using fun i => hEx (c i) (hc.boundedWeightedSolution i)
    refine ⟨u, ⟨fun i => (hZ _).2 (htr _ _ _ _ _ _ heq hR (hu i) (hc.boundedWeightedSolution i)).1,
      fun i => (hDZ (u i)).2.2 ((htr _ _ _ _ _ _ heq hR (hu i) (hc.boundedWeightedSolution i)).2 (hc.regular i)),
      fun i j g hg hgu => ?_, fun u' hu' => ?_⟩⟩
    · apply hc.eq_of_weightedGaugeEquivalent
      have h1 := (mem_orbit_iff_weightedGaugeEquivalent hD h𝒮 s _ _).1 ⟨g, hg, hgu⟩
      exact trans _ _ _ (hc.boundedWeightedSolution i).1.weightedConfiguration (hu i)
        (trans _ _ _ (hV (u i)).2 h1 (symm _ _ (hc.boundedWeightedSolution j).1.weightedConfiguration (hu j)))
    · obtain ⟨i, hi⟩ := hc.exists_weightedGaugeEquivalent _ ((hZ u').1 hu')
      exact ⟨i, (mem_orbit_iff_weightedGaugeEquivalent hD h𝒮 s _ _).2 (trans _ _ _ (hV (u i)).2 (symm _ _ (hc.boundedWeightedSolution i).1.weightedConfiguration (hu i)) hi)⟩

instance instFactFiniteRegularListCorrespondence
    [Fact SectionVariationCorrespondence] [Fact GaugeGroupWeighted] [Fact WeightedGaugeLifts] [Fact ZeroRegularityCorrespondence] [Fact RealizationFieldEquationFormulas]
    [Fact WeightedGaugeGroupAction] [Fact AdmissiblePerturbationOperations] : Fact FiniteRegularListCorrespondence := ⟨realizationOrbitCorrespondence_holds⟩
end MonopoleEquations
