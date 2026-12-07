import MonopoleEquations.QuotientGluingModel.FibrePushHypotheses
open Set FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FibrePushMonotone
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

theorem forall_le_cappedTubeHeight_iff_mem_setOfLogRadiusGe (hE : PushHypotheses g) (t : ℝ) (ht1 : -1 ≤ t) (ht2 : t ≤ 1) (u : ComplexTwoSpace) (hu : u ∈ genericLocus) :
    (∀ D, t ≤ g.cappedTubeHeight D u) ↔ u ∈ g.setOfLogRadiusGe t := by
  constructor
  · intro h
    refine ⟨hu, fun D p hp hpu => ?_⟩
    by_contra hlt
    push Not at hlt
    have hD := h D
    rw [← hpu, (hE.cappedTubeHeight_spec D).1 p hp] at hD
    obtain ⟨D', q, hq, hqe, hqh⟩ :=
      exists_truncatedHeight_lt_of_scaledLogNorm_lt hE.normalizedTubeChartProperties hE.tubeNeighborProperties hp (lt_of_lt_of_le hlt (le_min_iff.mp hD).1) (by linarith)
    have hD' := h D'
    rw [← hpu, ← hqe, (hE.cappedTubeHeight_spec D').1 q hq] at hD'
    linarith [min_le_left (g.truncatedHeight D' q) 2]
  · rintro ⟨-, hall⟩ D
    by_cases hT : u ∈ tube g.params D
    · rw [← hE.normalizedTubeChartProperties.image_normalizedTubeChart D] at hT
      obtain ⟨p, hp, rfl⟩ := hT
      rw [(hE.cappedTubeHeight_spec D).1 p hp]
      exact le_min ((hall D p hp rfl).trans (scaledLogNorm_le_truncatedHeight D p)) (by linarith)
    · rw [(hE.cappedTubeHeight_spec D).2.1 u hT]; linarith

theorem forall_lt_cappedTubeHeight_iff_lt_truncLogRadius (hE : PushHypotheses g) (t : ℝ) (ht1 : -1 ≤ t) (ht2 : t ≤ 1) (u : ComplexTwoSpace) :
    (∀ D, t < g.cappedTubeHeight D u) ↔ ∀ D, t < g.truncLogRadius D 2 u := by
  constructor
  · intro h D
    by_cases hT : u ∈ tube g.params D
    · rw [← hE.normalizedTubeChartProperties.image_normalizedTubeChart D] at hT
      obtain ⟨p, hp, rfl⟩ := hT
      rw [hE.normalizedTubeChartProperties.truncLogRadius_normalizedTubeChart D 2 p hp]
      refine lt_min ?_ (by linarith)
      by_contra hle
      push Not at hle
      have hD := h D
      rw [(hE.cappedTubeHeight_spec D).1 p hp] at hD
      obtain ⟨D', q, hq, hqe, hqh⟩ :=
        exists_truncatedHeight_lt_of_scaledLogNorm_lt hE.normalizedTubeChartProperties hE.tubeNeighborProperties hp (lt_of_le_of_lt hle (lt_min_iff.mp hD).1) (by linarith)
      have hD' := h D'
      rw [← hqe, (hE.cappedTubeHeight_spec D').1 q hq] at hD'
      linarith [min_le_left (g.truncatedHeight D' q) 2, (lt_min_iff.mp hD).1]
    · rw [hE.normalizedTubeChartProperties.truncLogRadius_of_not_mem_tube D 2 u hT]; linarith
  · intro h D
    by_cases hT : u ∈ tube g.params D
    · rw [← hE.normalizedTubeChartProperties.image_normalizedTubeChart D] at hT
      obtain ⟨p, hp, rfl⟩ := hT
      have hD := h D
      rw [hE.normalizedTubeChartProperties.truncLogRadius_normalizedTubeChart D 2 p hp] at hD
      rw [(hE.cappedTubeHeight_spec D).1 p hp]
      exact lt_min ((lt_min_iff.mp hD).1.trans_le (scaledLogNorm_le_truncatedHeight D p)) (lt_min_iff.mp hD).2
    · rw [(hE.cappedTubeHeight_spec D).2.1 u hT]; linarith

theorem pushMonotone_of_pushHypotheses (hE : PushHypotheses g) : g.PushMonotone where
  rhoT_le_rhoT_push_of_ne D D' a s u hDD ha hs hu hbad := by
    have := cappedTubeHeight_sub_le_cappedTubeHeight_fibrePush hE D D' hDD a s u ha hs hu
    rw [if_neg hbad, sub_zero] at this
    exact this
  rhoT_horizontalNeg_push_horizontalNegDeck_ge a s u ha hs hu := by
    have := cappedTubeHeight_sub_le_cappedTubeHeight_fibrePush hE .horizontalNegDeck .horizontalNeg (by decide) a s u ha hs hu
    rw [if_pos ⟨rfl, rfl⟩] at this
    exact this
  forall_le_rhoT_iff_mem_setOfLogRadiusGe t ht1 ht2 u hu := ⟨forall_le_cappedTubeHeight_iff_mem_setOfLogRadiusGe hE t ht1 ht2 u hu, forall_lt_cappedTubeHeight_iff_lt_truncLogRadius hE t ht1 ht2 u⟩

end MonopoleEquations.FibrePushMonotone

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.FibrePushMonotone

theorem admissiblePushMonotone_of_facts [Fact TruncatedHeightProperties] [Fact AdmissiblePushProperties] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold]
    [Fact NeighborPropertiesHold] : AdmissiblePushMonotone := fun g hg =>
  pushMonotone_of_pushHypotheses
    { depth_pos := by linarith [((Fact.out : ParameterBoundsHold) g hg).depth_ge]
      cappedTubeHeight_spec := fun D => ⟨((Fact.out : TruncatedHeightProperties) g hg D).2.2.1, ((Fact.out : TruncatedHeightProperties) g hg D).2.2.2.1,
        ((Fact.out : TruncatedHeightProperties) g hg D).2.2.2.2⟩
      fibrePushProperties := (Fact.out : AdmissiblePushProperties) g hg
      fromNormalizedProperties := (Fact.out : NormalizationPropertiesHold) g hg
      normalizedTubeChartProperties := (Fact.out : TubeStripPropertiesHold) g hg
      tubeNeighborProperties := (Fact.out : NeighborPropertiesHold) g hg }

instance instFactPushforwardMonotone [Fact TruncatedHeightProperties] [Fact AdmissiblePushProperties]
    [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] :
    Fact AdmissiblePushMonotone := ⟨admissiblePushMonotone_of_facts⟩

end MonopoleEquations.BubbleGluing
