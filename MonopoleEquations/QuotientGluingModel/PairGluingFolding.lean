import MonopoleEquations.QuotientGluingModel.PairGluingFoldLocalGraphs
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace PairGluingFold
variable {g : GluingData}

section
variable (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hW1 : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap)
  (hW2 : g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap)
include hS hM hN hW1 hW2

lemma pairGluingSymm_right_unique {a b b' : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) (h' : g.PairGluingSymm a b') : b = b' := by
  rcases h with (h|h)|(h|h) <;> rcases h' with (h'|h')|(h'|h')
  · exact tubeGluing_right_unique hS hM hW1 h h'
  · exact (false_of_memStrip_of_ne hM hN (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) (memStrip_left_of_tubeGluing hM hW1 h) (memStrip_left_of_tubeGluing hM hW2 h')).elim
  · exact (false_of_memStrip_of_ne hM hN (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) (memStrip_left_of_tubeGluing hM hW1 h) (memStrip_right_of_tubeGluing hM hW1 h')).elim
  · exact (false_of_memStrip_of_ne hM hN (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) (memStrip_left_of_tubeGluing hM hW1 h) (memStrip_right_of_tubeGluing hM hW2 h')).elim
  · exact (false_of_memStrip_of_ne hM hN (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) (memStrip_left_of_tubeGluing hM hW2 h) (memStrip_left_of_tubeGluing hM hW1 h')).elim
  · exact tubeGluing_right_unique hS hM hW2 h h'
  · exact (false_of_memStrip_of_ne hM hN (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) (memStrip_left_of_tubeGluing hM hW2 h) (memStrip_right_of_tubeGluing hM hW1 h')).elim
  · exact (false_of_memStrip_of_ne hM hN (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) (memStrip_left_of_tubeGluing hM hW2 h) (memStrip_right_of_tubeGluing hM hW2 h')).elim
  · exact (false_of_memStrip_of_ne hM hN (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) (memStrip_right_of_tubeGluing hM hW1 h) (memStrip_left_of_tubeGluing hM hW1 h')).elim
  · exact (false_of_memStrip_of_ne hM hN (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) (memStrip_right_of_tubeGluing hM hW1 h) (memStrip_left_of_tubeGluing hM hW2 h')).elim
  · exact tubeGluing_left_unique hS hM hW1 h h'
  · exact (false_of_memStrip_of_ne hM hN (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) (memStrip_right_of_tubeGluing hM hW1 h) (memStrip_right_of_tubeGluing hM hW2 h')).elim
  · exact (false_of_memStrip_of_ne hM hN (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) (memStrip_right_of_tubeGluing hM hW2 h) (memStrip_left_of_tubeGluing hM hW1 h')).elim
  · exact (false_of_memStrip_of_ne hM hN (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) (memStrip_right_of_tubeGluing hM hW2 h) (memStrip_left_of_tubeGluing hM hW2 h')).elim
  · exact (false_of_memStrip_of_ne hM hN (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) (memStrip_right_of_tubeGluing hM hW2 h) (memStrip_right_of_tubeGluing hM hW1 h')).elim
  · exact tubeGluing_left_unique hS hM hW2 h h'

lemma isLocallyDiffeomorphGraph_pairGluingSymm : IsLocallyDiffeomorphGraph g.PairGluingSymm := by
  rintro a b ((h|h)|(h|h))
  · obtain ⟨φ, d, e, ev⟩ := exists_local_graph_over_left_of_tubeGluing hS hM hW1 h
    exact ⟨φ, d, e, ev.mono fun v hv => Or.inl (Or.inl hv)⟩
  · obtain ⟨φ, d, e, ev⟩ := exists_local_graph_over_left_of_tubeGluing hS hM hW2 h
    exact ⟨φ, d, e, ev.mono fun v hv => Or.inl (Or.inr hv)⟩
  · obtain ⟨φ, d, e, ev⟩ := exists_local_graph_over_right_of_tubeGluing hS hM hW1 h
    exact ⟨φ, d, e, ev.mono fun v hv => Or.inr (Or.inl hv)⟩
  · obtain ⟨φ, d, e, ev⟩ := exists_local_graph_over_right_of_tubeGluing hS hM hW2 h
    exact ⟨φ, d, e, ev.mono fun v hv => Or.inr (Or.inr hv)⟩

lemma exists_pairGluingSymm_of_pairGluingCutoff_lt_one : ∀ i, ∀ u ∈ g.pieceDomain i, g.pairGluingCutoff (i, u) < 1 → ∃ a' b, IdentityRel g.pieceDomain (i, u) a' ∧ g.PairGluingSymm a' b := by
  intro i u hu hlt
  obtain ⟨c, l⟩ := i
  cases c
  · change u ∈ g.middleDomain at hu
    simp only [GluingData.pairGluingCutoff, if_true, min_lt_iff] at hlt
    rcases hlt with (h|h)|(h|h)
    · obtain ⟨p, hp, rfl⟩ := exists_mem_tubeStrip_of_truncLogRadius_lt_one hS hM hu h
      exact ⟨_, _, ⟨hu, rfl⟩, Or.inl (Or.inl (tubeGluing_of_mem_tubeStrip_left hM hW1 l hp))⟩
    · obtain ⟨p, hp, rfl⟩ := exists_mem_tubeStrip_of_truncLogRadius_lt_one hS hM hu h
      obtain ⟨q, hq⟩ := exists_tubeGluing_of_mem_tubeStrip_right (f := true) hM hW1 l hp
      exact ⟨_, _, ⟨hu, rfl⟩, Or.inr (Or.inl hq)⟩
    · obtain ⟨p, hp, rfl⟩ := exists_mem_tubeStrip_of_truncLogRadius_lt_one hS hM hu h
      exact ⟨_, _, ⟨hu, rfl⟩, Or.inl (Or.inr (tubeGluing_of_mem_tubeStrip_left hM hW2 l hp))⟩
    · obtain ⟨p, hp, rfl⟩ := exists_mem_tubeStrip_of_truncLogRadius_lt_one hS hM hu h
      obtain ⟨q, hq⟩ := exists_tubeGluing_of_mem_tubeStrip_right (f := false) hM hW2 l hp
      exact ⟨_, _, ⟨hu, rfl⟩, Or.inr (Or.inr hq)⟩
  · simp [GluingData.pairGluingCutoff] at hlt
  · simp [GluingData.pairGluingCutoff] at hlt

end

lemma continuousOn_min {f g : ComplexTwoSpace → ℝ} {s : Set ComplexTwoSpace} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun u => min (f u) (g u)) s :=
  continuous_min.comp_continuousOn (hf.prodMk hg)

theorem isFoldingInvolution_pairGluingSymm (g : GluingData) (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hP : g.TopologicalProperties)
    (hW1 : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap) (hW2 : g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap) :
    IsFoldingInvolution g.pieceDomain (IdentityRel g.pieceDomain) g.PairGluingSymm g.pairGluingCutoff := by
  have hR : ∀ D, ContinuousOn (g.truncLogRadius D 1) g.middleDomain := fun D =>
    (hP.continuousOn_truncLogRadius D 1 (by norm_num)).mono middleDomain_subset_setOfLogRadiusGe
  refine ⟨?_, ?_, ?_, fun a b h => mem_pieceDomain_of_pairGluingSymm hS hM hN hW1 hW2 h, isLocallyDiffeomorphGraph_pairGluingSymm hS hM hN hW1 hW2,
    exists_pairGluingSymm_of_pairGluingCutoff_lt_one hS hM hN hW1 hW2, ?_, ?_, ?_⟩
  · rintro ⟨c, l⟩
    cases c
    · simp only [GluingData.pairGluingCutoff, if_true]
      change ContinuousOn _ g.middleDomain
      exact continuousOn_min (continuousOn_min (hR .horizontal) (hR .horizontalNegDeck)) (continuousOn_min (hR .verticalInvDeck) (hR .vertical))
    · simp [GluingData.pairGluingCutoff, continuousOn_const]
    · simp [GluingData.pairGluingCutoff, continuousOn_const]
  · rintro ⟨c, l⟩ u hu
    cases c
    · change u ∈ g.middleDomain at hu
      simp only [GluingData.pairGluingCutoff, if_true]
      exact lt_min (lt_min (neg_one_lt_truncLogRadius hS hu _) (neg_one_lt_truncLogRadius hS hu _))
        (lt_min (neg_one_lt_truncLogRadius hS hu _) (neg_one_lt_truncLogRadius hS hu _))
    · simp [GluingData.pairGluingCutoff]
    · simp [GluingData.pairGluingCutoff]
  · rintro a b ⟨-, rfl⟩; rfl
  · rintro a a' b b' h h' ⟨-, rfl⟩
    exact ⟨(mem_pieceDomain_of_pairGluingSymm hS hM hN hW1 hW2 h).2.1, pairGluingSymm_right_unique hS hM hN hW1 hW2 h h'⟩
  · intro a b h
    have m := mem_pieceDomain_of_pairGluingSymm hS hM hN hW1 hW2 h
    exact ⟨b, a, ⟨m.2.1, rfl⟩, h.symm, ⟨m.1, rfl⟩⟩
  · rintro a b ((h|h)|(h|h)) ⟨-, rfl⟩
    · exact not_tubeGluing_self hM hN hW1 (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) h
    · exact not_tubeGluing_self hM hN hW2 (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) h
    · exact not_tubeGluing_self hM hN hW1 (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) h
    · exact not_tubeGluing_self hM hN hW2 (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) (by decide) h

end PairGluingFold

theorem pairGluingIsFolding [Fact TubeStripPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact NeighborPropertiesHold] [Fact TopologicalPropertiesHold] [Fact GluingMapsAreStripGluingMaps] : PairGluingIsFolding :=
  fun g hg => PairGluingFold.isFoldingInvolution_pairGluingSymm g ((Fact.out : TubeStripPropertiesHold) g hg) ((Fact.out : MiddleDomainPropertiesHold) g hg)
    ((Fact.out : NeighborPropertiesHold) g hg) ((Fact.out : TopologicalPropertiesHold) g hg) ((Fact.out : GluingMapsAreStripGluingMaps) g hg).1
    ((Fact.out : GluingMapsAreStripGluingMaps) g hg).2

instance instFactPairGluingIsFolding
    [Fact TubeStripPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact NeighborPropertiesHold] [Fact TopologicalPropertiesHold] [Fact GluingMapsAreStripGluingMaps] : Fact PairGluingIsFolding :=
  ⟨pairGluingIsFolding⟩

end MonopoleEquations.BubbleGluing
