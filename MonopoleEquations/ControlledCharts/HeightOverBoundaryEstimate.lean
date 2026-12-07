import MonopoleEquations.ControlledCharts.TubeLogWeightHeightCutoff
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.TubeLogWeightHeight

theorem heightOverBoundaryEstimate_holds [Fact ParameterBoundsHold] [Fact EventuallyTubeAtlas] : HeightOverBoundaryEstimate := by
  unfold HeightOverBoundaryEstimate
  have hk : ∀ᶠ c : ConstantChoice in constantChoiceFilter, TubeAtlas c.parameters ∧ 0 ≤ c.initialDepth := by
    rw [eventually_constantChoiceFilter_iff]
    filter_upwards [(Fact.out : EventuallyTubeAtlas)] with k hk
    filter_upwards [eventually_ge_atTop 0] with s1 hs1
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => ⟨hk, hs1⟩
  filter_upwards [hk] with c hc
  obtain ⟨hkc, hs⟩ := hc
  refine ⟨2 * c.initialDepth + 6, ?_⟩
  filter_upwards [eventually_ge_atTop (1000 * c.parameters.neckLength)] with L hL
  intro g hgk hgL D p hp
  subst hgL
  have hok : g.IsAdmissible := ⟨by rw [hgk]; exact hkc, by rw [hgk]; exact hL⟩
  have hpp := (Fact.out : ParameterBoundsHold) g hok
  cases D
  · exact bound_of_mem_normalizedTubeDomain_vertical g c hs p hp
  · exact tubeLogWeight_eq_height_of_mem_verticalDeck g c hs p hp
  · exact tubeLogWeight_eq_height_of_mem_verticalInv g c hs p hp
  · exact tubeLogWeight_eq_height_of_mem_verticalInvDeck g c hs p hp
  · exact tubeLogWeight_eq_height_of_mem_horizontal g c hs p hp
  · exact tubeLogWeight_eq_height_of_mem_horizontalDeck g hpp c hs p hp
  · exact tubeLogWeight_eq_height_of_mem_horizontalNeg g hpp c hs p hp
  · exact tubeLogWeight_eq_height_of_mem_horizontalNegDeck g c hs p hp

instance instFactHeightOverBoundaryEstimate [Fact ParameterBoundsHold] [Fact EventuallyTubeAtlas] : Fact HeightOverBoundaryEstimate :=
  ⟨heightOverBoundaryEstimate_holds⟩

end MonopoleEquations.BubbleGluing
