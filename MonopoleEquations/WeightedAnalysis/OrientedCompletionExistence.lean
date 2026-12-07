import MonopoleEquations.WeightedAnalysis.AlgebraicWellPosedness
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations

theorem existsOrientedCompletion_holds [Fact IsWellPosedOfHypotheses] [Fact ExistsSliceCompletion] [Fact SliceCompletionAdmissible] [Fact OrientationActionTrivialCriterion] [Fact SliceCompletionOrientable]
    [Fact SecondCountableCompletedLevel] : ExistsOrientedCompletion := by
  intro SX SY SL SW SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hG
  have hV : 𝒮.IsWellPosed := (Fact.out : IsWellPosedOfHypotheses) SX SY SL SW SA ST 𝒮 hG
  have hJ : IsOpen (Ioo (-1 : ℝ) 2) := isOpen_Ioo
  obtain ⟨G, iG, 𝒢, val, hR⟩ := (Fact.out : ExistsSliceCompletion) SX SY SL SW SA ST 𝒮 hV 7 le_rfl (Ioo (-1) 2)
  obtain ⟨hadm, hval⟩ := (Fact.out : SliceCompletionAdmissible) SX SY SL SW SA ST 𝒮 hV 7 le_rfl (Ioo (-1) 2) G 𝒢 val hR
  have hcrit := fun t => (Fact.out : OrientationActionTrivialCriterion) SX SY SL SW SA ST 𝒮 hV (Ioo (-1) 2) G 𝒢 val hR hJ t (hG.isComplexOrientableAt t)
  have hind : ∀ t x, index (𝒢.deformationOperator t x) = 0 := fun t x => (hcrit t).1 x
  obtain ⟨R, hori⟩ := (Fact.out : SliceCompletionOrientable) SX SY SL SW SA ST 𝒮 hV 7 le_rfl (Ioo (-1) 2) G 𝒢 val hR
    (-1) 2 0 Ioo_subset_Icc_self (fun t x => by simpa using hind t x) (fun t => (hcrit t).2)
  exact ⟨hV, (Fact.out : SecondCountableCompletedLevel) SX 𝒮.configScale hV.isAdmissible_config.hasCompactEmbedding (7 + 1), G, iG, 𝒢, val, R, hR,
    ⟨hval hJ, hadm, hori⟩, hind⟩

instance instFactExistsOrientedCompletion
    [Fact IsWellPosedOfHypotheses] [Fact ExistsSliceCompletion] [Fact SliceCompletionAdmissible] [Fact OrientationActionTrivialCriterion] [Fact SliceCompletionOrientable] [Fact SecondCountableCompletedLevel] :
    Fact ExistsOrientedCompletion := ⟨existsOrientedCompletion_holds⟩
end MonopoleEquations
