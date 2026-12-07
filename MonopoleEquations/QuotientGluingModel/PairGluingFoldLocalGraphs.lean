import MonopoleEquations.QuotientGluingModel.PairGluingFoldTubeStrips
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace PairGluingFold
variable {g : GluingData}

section
variable {D D' : TubeFace} {f : Bool} {W : ComplexTwoSpace → ComplexTwoSpace}

lemma exists_local_graph_over_left_of_tubeGluing (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hW : g.IsStripGluingMap D D' W) {a b : LabeledPiece × ComplexTwoSpace}
    (h : g.TubeGluing D D' f (IsImageUnder W) a b) : ∃ φ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt φ a.2 ∧ φ a.2 = b.2 ∧
      ∀ᶠ v in 𝓝 a.2, g.TubeGluing D D' f (IsImageUnder W) (a.1, v) (b.1, φ v) := by
  obtain ⟨p, hp, e1, e2, hq, -, ha1, hb1, hb2, -, -⟩ := exists_mem_tubeStrip_of_tubeGluing hM hW h
  obtain ⟨ψ, dψ, eψ, cψ, rψ⟩ := exists_local_inverse (hS.isSmoothLocalDiffeomorphAt_normalizedTubeChart D p (mem_middleDomain_of_mem_tubeStrip hM hp).1)
  rw [e1] at dψ eψ cψ rψ
  have tψ : Tendsto ψ (𝓝 a.2) (𝓝 p) := by have := cψ.tendsto; rwa [eψ] at this
  refine ⟨g.normalizedTubeChart D' ∘ W ∘ ψ, ?_, ?_, ?_⟩
  · have d1 : IsSmoothLocalDiffeomorphAt (W ∘ ψ) a.2 := isSmoothLocalDiffeomorphAt_comp dψ (by rw [eψ]; exact (hW.2 p hp).2)
    exact isSmoothLocalDiffeomorphAt_comp d1 (by simp only [Function.comp_apply, eψ]; exact hS.isSmoothLocalDiffeomorphAt_normalizedTubeChart D' _ (mem_middleDomain_of_mem_tubeStrip hM hq).1)
  · simp only [Function.comp_apply, eψ, e2]
  · filter_upwards [rψ, tψ.eventually ((hS.isOpen_tubeStrip D 1).mem_nhds hp)] with v hv1 hv2
    exact ⟨ha1, hb1, hb2, by rw [← hv1]; exact (mem_middleDomain_of_mem_tubeStrip hM hv2).2,
      (mem_middleDomain_of_mem_tubeStrip hM (hW.1.mapsTo hv2)).2, ψ v, (mem_middleDomain_of_mem_tubeStrip hM hv2).1, W (ψ v),
      (mem_middleDomain_of_mem_tubeStrip hM (hW.1.mapsTo hv2)).1, hv1, rfl, scaledLogNorm_lt_one_of_mem_tubeStrip hv2, rfl⟩

lemma exists_local_graph_over_right_of_tubeGluing (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hW : g.IsStripGluingMap D D' W) {a b : LabeledPiece × ComplexTwoSpace}
    (h : g.TubeGluing D D' f (IsImageUnder W) b a) : ∃ φ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt φ a.2 ∧ φ a.2 = b.2 ∧
      ∀ᶠ v in 𝓝 a.2, g.TubeGluing D D' f (IsImageUnder W) (b.1, φ v) (a.1, v) := by
  obtain ⟨p, hp, e1, e2, hq, -, hb1, ha1, ha2, -, -⟩ := exists_mem_tubeStrip_of_tubeGluing hM hW h
  obtain ⟨ψ1, d1, eq1, c1, r1⟩ := exists_local_inverse (hS.isSmoothLocalDiffeomorphAt_normalizedTubeChart D' (W p) (mem_middleDomain_of_mem_tubeStrip hM hq).1)
  rw [e2] at d1 eq1 c1 r1
  obtain ⟨ψ2, d2, eq2, c2, r2⟩ := exists_local_inverse ((hW.2 p hp).2)
  have t1 : Tendsto ψ1 (𝓝 a.2) (𝓝 (W p)) := by have := c1.tendsto; rwa [eq1] at this
  have t2 : Tendsto ψ2 (𝓝 (W p)) (𝓝 p) := by have := c2.tendsto; rwa [eq2] at this
  refine ⟨g.normalizedTubeChart D ∘ ψ2 ∘ ψ1, ?_, ?_, ?_⟩
  · have d12 : IsSmoothLocalDiffeomorphAt (ψ2 ∘ ψ1) a.2 := isSmoothLocalDiffeomorphAt_comp d1 (by rw [eq1]; exact d2)
    exact isSmoothLocalDiffeomorphAt_comp d12 (by simp only [Function.comp_apply, eq1, eq2]; exact hS.isSmoothLocalDiffeomorphAt_normalizedTubeChart D _ (mem_middleDomain_of_mem_tubeStrip hM hp).1)
  · simp only [Function.comp_apply, eq1, eq2, e1]
  · filter_upwards [r1, t1.eventually r2,
      t1.eventually (t2.eventually ((hS.isOpen_tubeStrip D 1).mem_nhds hp))] with v hv1 hv2 hv3
    refine ⟨hb1, ha1, ha2, (mem_middleDomain_of_mem_tubeStrip hM hv3).2, ?_, ψ2 (ψ1 v), (mem_middleDomain_of_mem_tubeStrip hM hv3).1, ψ1 v, ?_, rfl,
      hv1, scaledLogNorm_lt_one_of_mem_tubeStrip hv3, hv2.symm⟩
    · rw [← hv1, ← hv2]; exact (mem_middleDomain_of_mem_tubeStrip hM (hW.1.mapsTo hv3)).2
    · rw [← hv2]; exact (mem_middleDomain_of_mem_tubeStrip hM (hW.1.mapsTo hv3)).1

lemma tubeGluing_of_mem_tubeStrip_left (hM : g.MiddleDomainProperties) (hW : g.IsStripGluingMap D D' W) (l : Bool) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    g.TubeGluing D D' f (IsImageUnder W) ((.middle, l), g.normalizedTubeChart D p) ((.middle, xor l f), g.normalizedTubeChart D' (W p)) :=
  ⟨rfl, rfl, rfl, (mem_middleDomain_of_mem_tubeStrip hM hp).2, (mem_middleDomain_of_mem_tubeStrip hM (hW.1.mapsTo hp)).2, p, (mem_middleDomain_of_mem_tubeStrip hM hp).1, W p,
    (mem_middleDomain_of_mem_tubeStrip hM (hW.1.mapsTo hp)).1, rfl, rfl, scaledLogNorm_lt_one_of_mem_tubeStrip hp, rfl⟩

lemma exists_tubeGluing_of_mem_tubeStrip_right (hM : g.MiddleDomainProperties) (hW : g.IsStripGluingMap D D' W) (l : Bool) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D' 1) :
    ∃ q, g.TubeGluing D D' f (IsImageUnder W) ((.middle, xor l f), g.normalizedTubeChart D q) ((.middle, l), g.normalizedTubeChart D' p) := by
  obtain ⟨q, hq, rfl⟩ := hW.1.surjOn hp
  exact ⟨q, rfl, rfl, by simp, (mem_middleDomain_of_mem_tubeStrip hM hq).2, (mem_middleDomain_of_mem_tubeStrip hM hp).2, q, (mem_middleDomain_of_mem_tubeStrip hM hq).1, W q,
    (mem_middleDomain_of_mem_tubeStrip hM hp).1, rfl, rfl, scaledLogNorm_lt_one_of_mem_tubeStrip hq, rfl⟩

lemma not_tubeGluing_self (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hW : g.IsStripGluingMap D D' W) (hD : IsFirstFoldFace D) (hD' : IsFirstFoldFace D')
    (hne : D ≠ D') {a : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing D D' f (IsImageUnder W) a a) : False :=
  false_of_memStrip_of_ne hM hN hD hD' hne (memStrip_left_of_tubeGluing hM hW h) (memStrip_right_of_tubeGluing hM hW h)

end

section
variable (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hW1 : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap)
  (hW2 : g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap)
include hS hM hN hW1 hW2

lemma mem_pieceDomain_of_pairGluingSymm {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) :
    a.2 ∈ g.pieceDomain a.1 ∧ b.2 ∈ g.pieceDomain b.1 ∧ g.pairGluingCutoff a < 1 ∧ g.pairGluingCutoff b = -g.pairGluingCutoff a := by
  rcases h with (h|h)|(h|h)
  · obtain ⟨ma, mb, l, -, g2, e1, e2⟩ := exists_pairGluingCutoff_eq_neg_of_tubeGluing hS hM hN hW1 (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) h
    exact ⟨ma, mb, by rw [e1]; exact g2, by rw [e1, e2]⟩
  · obtain ⟨ma, mb, l, -, g2, e1, e2⟩ := exists_pairGluingCutoff_eq_neg_of_tubeGluing hS hM hN hW2 (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) h
    exact ⟨ma, mb, by rw [e1]; exact g2, by rw [e1, e2]⟩
  · obtain ⟨mb, ma, l, g1, -, e1, e2⟩ := exists_pairGluingCutoff_eq_neg_of_tubeGluing hS hM hN hW1 (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) h
    exact ⟨ma, mb, by rw [e2]; linarith, by rw [e1, e2]; ring⟩
  · obtain ⟨mb, ma, l, g1, -, e1, e2⟩ := exists_pairGluingCutoff_eq_neg_of_tubeGluing hS hM hN hW2 (by simp [IsFirstFoldFace]) (by simp [IsFirstFoldFace]) h
    exact ⟨ma, mb, by rw [e2]; linarith, by rw [e1, e2]; ring⟩

end
end PairGluingFold
end MonopoleEquations.BubbleGluing
