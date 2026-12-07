import MonopoleEquations.LinearizationLimits.MixedWordCombinationPairingLimits
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open CutoffAdjointEstimates in
theorem deformationSurjective_uniform [Fact BlockwiseSurjectiveEstimateOfWordsConverge] [Fact SourcesAreSmoothSections] : UniformSurjectivity := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p κ hp ι l Bn z B' z' S g m hT hL hO u hu hD hi
  have hOS := (@Fact.out SourcesAreSmoothSections _) r s V X P 𝒜 B (𝒟.metric 0) hS.isAdmissible
  have hev : ∀ᶠ n in (l : Filter ι), (z n).time ∈ Icc (-1 : ℝ) 2 ∧
      ((Bn n).metric 𝒟.metric (z n).time).IsSmoothConfiguration (z n).configuration := hT.mono fun n h => ⟨h.2.1, h.1.isSmoothConfiguration⟩
  have hC : BoundedAlongConvergentFamily l 𝒟.metric Bn (fun n => (z n).time) (fun n => (z n).configuration) B' z'.configuration κ :=
    ⟨hL.isSolution_limit.matterField_mem_smoothSections, hT.mono fun n h => ⟨h.1.matterField_mem_smoothSections, h.2.2.1, h.2.2.2.2.2.2.1⟩⟩
  have hw : ∀ i, (∀ᶠ n in (l : Filter ι),
      𝒜.IsNormBoundedBy (((Bn n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i)) κ) ∧
      TendstoSectionsModGauge l S g P.positiveGaugeAction (fun n => ((Bn n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i))
        ((B'.metric 𝒟.metric z'.time).wordValue p.shift z'.configuration (p.word i)) := fun i =>
    ⟨hT.mono fun n h => h.2.2.2.2.2.2.2 i (p.word i) (hOS.2.2.1 (p.word i)), hL.tendsto_wordValues i (p.word i) (hOS.2.2.1 (p.word i))⟩
  have hu' : ∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (u n) ∧ (𝒟.metric (z n).time).l2NormSq (u n) ≤ 1 :=
    hu.mono fun n h => ⟨h.1.1, by rw [← metric_l2NormSq (Bn n)]; exact h.2⟩
  simp only [metric_l2NormSq, metric_localDeformationOperator, metric_l2Inner] at hD hi ⊢
  exact (@Fact.out BlockwiseSurjectiveEstimateOfWordsConverge _) r s V X P 𝒜 B 𝒟.metric hS.isAdmissible 𝒟.isSmoothFamily_metric ι l Bn (fun n => (z n).time)
    (fun n => (z n).configuration) B' z'.time z'.configuration S g hL.tendstoModGauge hev p κ hp hC hO hw u 1 hu' hD hi

instance instFactUniformSurjectivity [Fact BlockwiseSurjectiveEstimateOfWordsConverge] [Fact SourcesAreSmoothSections] :
    Fact UniformSurjectivity := ⟨deformationSurjective_uniform⟩

end MonopoleEquations
