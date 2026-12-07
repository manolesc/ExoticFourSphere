import MonopoleEquations.LinearizationLimits.VanishingNearSectionsPairingBound
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open CutoffAdjointEstimates in
theorem isOpen_surjectivity_along_limits [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact DeformationOperatorGlobalProperties]
    [Fact DeformationOperatorLocalCalculus] [Fact StandardRepresentationsCompatible] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact ExistsPrimalDecomposition]
    [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact PointsHaveZeroCapacity] [Fact CurvatureVolumeBounded] [Fact SourcesAreSmoothSections]
    [Fact WordValuesAreSections] [Fact TendstoL2ZeroOfWeaklyNullOffFinite] [Fact CovariantDerivL2Estimate] : BlockwiseSurjectiveEstimateOfWordsConverge := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev p b hp hC hO hw u C
    hu hD hi
  obtain ⟨Cc, hCc⟩ := (@Fact.out CovariantDerivL2Estimate _) r s V X P 𝒜 B M hP hM b
  refine (@Fact.out TendstoL2ZeroOfWeaklyNullOffFinite _) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev u
    ((1 + |Cc|) * max C 0 + 1) ?_ ?_
  · filter_upwards [hu, hev, hC.2, hD.eventually (ge_mem_nhds one_pos)] with n h1 h2 h3 h4
    refine ⟨h1.1, ?_⟩
    have h5 := hCc (tn n) h2.1 (Bn n) (cn n).potential h2.2.isConnection h3.2.2 (u n) h1.1
    have hn := l2NormSq_nonneg (M (tn n)) (u n)
    have h6 : Cc * (M (tn n)).l2NormSq (u n) ≤ |Cc| * (M (tn n)).l2NormSq (u n) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hn
    have h7 : (M (tn n)).l2NormSq (u n) ≤ max C 0 := h1.2.trans (le_max_left _ _)
    have h8 : |Cc| * (M (tn n)).l2NormSq (u n) ≤ |Cc| * max C 0 := mul_le_mul_of_nonneg_left h7 (abs_nonneg _)
    nlinarith
  · intro σ hσ hσS ε hε
    exact exists_tendstoVanishingNearSections_abs_l2Inner_le hP hM hR hev p b hp hC hO hw u C hu hD hi σ hσ hσS ε hε

instance instFactOpenAndOntoGlobal
    [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact DeformationOperatorGlobalProperties]
    [Fact DeformationOperatorLocalCalculus] [Fact StandardRepresentationsCompatible] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact ExistsPrimalDecomposition]
    [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact PointsHaveZeroCapacity] [Fact CurvatureVolumeBounded] [Fact SourcesAreSmoothSections]
    [Fact WordValuesAreSections] [Fact TendstoL2ZeroOfWeaklyNullOffFinite] [Fact CovariantDerivL2Estimate] : Fact BlockwiseSurjectiveEstimateOfWordsConverge := ⟨isOpen_surjectivity_along_limits⟩

end MonopoleEquations
