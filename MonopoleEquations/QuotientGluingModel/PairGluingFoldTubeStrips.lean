import MonopoleEquations.QuotientGluingModel.PairGluingLocalInverse
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace PairGluingFold
variable {g : GluingData}

lemma mem_pieceDomain_of_middle {a : LabeledPiece × ComplexTwoSpace} (h1 : a.1.1 = .middle) (h2 : a.2 ∈ g.middleDomain) : a.2 ∈ g.pieceDomain a.1 := by
  obtain ⟨⟨c, l⟩, u⟩ := a
  simp only at h1; subst h1; exact h2

lemma truncLogRadius_eq_one_of_memStrip_of_ne (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) {D D' : TubeFace} (hD : IsFirstFoldFace D)
    (hD' : IsFirstFoldFace D') (hne : D ≠ D') {u : ComplexTwoSpace} (h : MemStrip g D u) : g.truncLogRadius D' 1 u = 1 := by
  by_cases hin : ∃ p' ∈ g.normalizedTubeDomain D', g.normalizedTubeChart D' p' = u
  · obtain ⟨p', hp', he⟩ := hin
    rw [← he, hS.truncLogRadius_normalizedTubeChart D' 1 p' hp']
    refine min_eq_right ?_
    by_contra hlt
    rw [not_le] at hlt
    exact false_of_memStrip_of_ne hM hN hD hD' hne h ⟨h.1, p', hp', he, hlt⟩
  · exact hS.truncLogRadius_of_not_mem_tube _ _ _ (notMem_tube_of_not_exists_chart hS hin)

lemma pairGluingCutoff_eq_scaledLogNorm (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) {D : TubeFace} (hD : IsFirstFoldFace D)
    {a : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 = .middle) (hu : a.2 ∈ g.middleDomain) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    (he : g.normalizedTubeChart D p = a.2) (hl : g.scaledLogNorm p.1 < 1) : g.pairGluingCutoff a = g.scaledLogNorm p.1 := by
  obtain ⟨⟨c, l⟩, u⟩ := a
  simp only at ha hu he; subst ha
  have side : MemStrip g D u := ⟨hu, p, hp, he, hl⟩
  have r : g.truncLogRadius D 1 u = g.scaledLogNorm p.1 := by rw [← he, hS.truncLogRadius_normalizedTubeChart D 1 p hp]; exact min_eq_left hl.le
  have o := fun D' (hD' : IsFirstFoldFace D') (hne : D ≠ D') => truncLogRadius_eq_one_of_memStrip_of_ne hS hM hN hD hD' hne side
  simp only [GluingData.pairGluingCutoff, if_true]
  unfold IsFirstFoldFace at hD
  rcases hD with rfl|rfl|rfl|rfl
  · rw [r, o .horizontalNegDeck (by simp [IsFirstFoldFace]) (by decide), o .verticalInvDeck (by simp [IsFirstFoldFace]) (by decide),
      o .vertical (by simp [IsFirstFoldFace]) (by decide)]
    simp [hl.le]
  · rw [r, o .horizontal (by simp [IsFirstFoldFace]) (by decide), o .verticalInvDeck (by simp [IsFirstFoldFace]) (by decide),
      o .vertical (by simp [IsFirstFoldFace]) (by decide)]
    simp [hl.le]
  · rw [r, o .horizontalNegDeck (by simp [IsFirstFoldFace]) (by decide), o .horizontal (by simp [IsFirstFoldFace]) (by decide),
      o .vertical (by simp [IsFirstFoldFace]) (by decide)]
    simp [hl.le]
  · rw [r, o .horizontalNegDeck (by simp [IsFirstFoldFace]) (by decide), o .verticalInvDeck (by simp [IsFirstFoldFace]) (by decide),
      o .horizontal (by simp [IsFirstFoldFace]) (by decide)]
    simp [hl.le]

lemma neg_one_lt_truncLogRadius (hS : g.NormalizedTubeChartProperties) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) (D : TubeFace) : -1 < g.truncLogRadius D 1 u := by
  by_cases hin : ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u
  · obtain ⟨p, hp, rfl⟩ := hin
    rw [hS.truncLogRadius_normalizedTubeChart D 1 p hp]
    exact lt_min (hu.2.1 D p hp rfl) (by norm_num)
  · rw [hS.truncLogRadius_of_not_mem_tube _ _ _ (notMem_tube_of_not_exists_chart hS hin)]; norm_num

lemma exists_mem_tubeStrip_of_truncLogRadius_lt_one (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) {D : TubeFace}
    (h : g.truncLogRadius D 1 u < 1) : ∃ p ∈ g.tubeStrip D 1, g.normalizedTubeChart D p = u := by
  by_cases hin : ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u
  · obtain ⟨p, hp, rfl⟩ := hin
    rw [hS.truncLogRadius_normalizedTubeChart D 1 p hp, min_lt_iff] at h
    rcases h with h | h
    · exact ⟨p, mem_tubeStrip_one_of_mem_middleDomain hM hp hu h, rfl⟩
    · exact absurd h (lt_irrefl _)
  · rw [hS.truncLogRadius_of_not_mem_tube _ _ _ (notMem_tube_of_not_exists_chart hS hin)] at h; exact absurd h (lt_irrefl _)

lemma middleDomain_subset_setOfLogRadiusGe : g.middleDomain ⊆ g.setOfLogRadiusGe (-50) := fun u hu =>
  ⟨hu.1, fun D p hp he => by linarith [hu.2.1 D p hp he]⟩

section
variable {D D' : TubeFace} {f : Bool} {W : ComplexTwoSpace → ComplexTwoSpace}

abbrev IsImageUnder (W : ComplexTwoSpace → ComplexTwoSpace) (p p' : ComplexTwoSpace) : Prop := p' = W p

lemma exists_mem_tubeStrip_of_tubeGluing (hM : g.MiddleDomainProperties) (hW : g.IsStripGluingMap D D' W) {a b : LabeledPiece × ComplexTwoSpace}
    (h : g.TubeGluing D D' f (IsImageUnder W) a b) : ∃ p ∈ g.tubeStrip D 1, g.normalizedTubeChart D p = a.2 ∧ g.normalizedTubeChart D' (W p) = b.2 ∧
      W p ∈ g.tubeStrip D' 1 ∧ g.scaledLogNorm (W p).1 = -g.scaledLogNorm p.1 ∧ a.1.1 = .middle ∧ b.1.1 = .middle ∧
      b.1.2 = xor a.1.2 f ∧ a.2 ∈ g.middleDomain ∧ b.2 ∈ g.middleDomain := by
  obtain ⟨ha1, hb1, hb2, haM, hbM, p, hp, p', hp', e1, e2, hl, rfl⟩ := h
  have hs := mem_tubeStrip_one_of_mem_middleDomain hM hp (by rw [e1]; exact haM) hl
  exact ⟨p, hs, e1, e2, hW.1.mapsTo hs, (hW.2 p hs).1, ha1, hb1, hb2, haM, hbM⟩

lemma memStrip_left_of_tubeGluing (hM : g.MiddleDomainProperties) (hW : g.IsStripGluingMap D D' W) {a b : LabeledPiece × ComplexTwoSpace}
    (h : g.TubeGluing D D' f (IsImageUnder W) a b) : MemStrip g D a.2 := by
  obtain ⟨p, hp, e1, -, -, -, -, -, -, haM, -⟩ := exists_mem_tubeStrip_of_tubeGluing hM hW h
  exact ⟨haM, p, (mem_middleDomain_of_mem_tubeStrip hM hp).1, e1, scaledLogNorm_lt_one_of_mem_tubeStrip hp⟩

lemma memStrip_right_of_tubeGluing (hM : g.MiddleDomainProperties) (hW : g.IsStripGluingMap D D' W) {a b : LabeledPiece × ComplexTwoSpace}
    (h : g.TubeGluing D D' f (IsImageUnder W) a b) : MemStrip g D' b.2 := by
  obtain ⟨p, -, -, e2, hq, -, -, -, -, -, hbM⟩ := exists_mem_tubeStrip_of_tubeGluing hM hW h
  exact ⟨hbM, W p, (mem_middleDomain_of_mem_tubeStrip hM hq).1, e2, scaledLogNorm_lt_one_of_mem_tubeStrip hq⟩

lemma exists_pairGluingCutoff_eq_neg_of_tubeGluing (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hW : g.IsStripGluingMap D D' W) (hD : IsFirstFoldFace D)
    (hD' : IsFirstFoldFace D') {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing D D' f (IsImageUnder W) a b) : a.2 ∈ g.pieceDomain a.1 ∧ b.2 ∈ g.pieceDomain b.1 ∧
      ∃ l, -1 < l ∧ l < 1 ∧ g.pairGluingCutoff a = l ∧ g.pairGluingCutoff b = -l := by
  obtain ⟨p, hp, e1, e2, hq, hlg, ha1, hb1, -, haM, hbM⟩ := exists_mem_tubeStrip_of_tubeGluing hM hW h
  refine ⟨mem_pieceDomain_of_middle ha1 haM, mem_pieceDomain_of_middle hb1 hbM, g.scaledLogNorm p.1, hp.2.2.2.1, scaledLogNorm_lt_one_of_mem_tubeStrip hp,
    pairGluingCutoff_eq_scaledLogNorm hS hM hN hD ha1 haM (mem_middleDomain_of_mem_tubeStrip hM hp).1 e1 (scaledLogNorm_lt_one_of_mem_tubeStrip hp), ?_⟩
  rw [pairGluingCutoff_eq_scaledLogNorm hS hM hN hD' hb1 hbM (mem_middleDomain_of_mem_tubeStrip hM hq).1 e2 (scaledLogNorm_lt_one_of_mem_tubeStrip hq), hlg]

lemma tubeGluing_right_unique (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hW : g.IsStripGluingMap D D' W) {a b b' : LabeledPiece × ComplexTwoSpace}
    (h : g.TubeGluing D D' f (IsImageUnder W) a b) (h' : g.TubeGluing D D' f (IsImageUnder W) a b') : b = b' := by
  obtain ⟨p, hp, e1, e2, -, -, -, hb1, hb2, -, -⟩ := exists_mem_tubeStrip_of_tubeGluing hM hW h
  obtain ⟨q, hq, e1', e2', -, -, -, hb1', hb2', -, -⟩ := exists_mem_tubeStrip_of_tubeGluing hM hW h'
  have : p = q := hS.injOn_normalizedTubeChart D (mem_middleDomain_of_mem_tubeStrip hM hp).1 (mem_middleDomain_of_mem_tubeStrip hM hq).1 (e1.trans e1'.symm)
  subst this
  obtain ⟨⟨c, l⟩, u⟩ := b
  obtain ⟨⟨c', l'⟩, u'⟩ := b'
  simp only at hb1 hb2 hb1' hb2' e2 e2'
  subst hb1 hb1' hb2 hb2' e2 e2'
  rfl

lemma tubeGluing_left_unique (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hW : g.IsStripGluingMap D D' W) {a b b' : LabeledPiece × ComplexTwoSpace}
    (h : g.TubeGluing D D' f (IsImageUnder W) b a) (h' : g.TubeGluing D D' f (IsImageUnder W) b' a) : b = b' := by
  obtain ⟨p, hp, e1, e2, hq, -, hb1, -, hb2, -, -⟩ := exists_mem_tubeStrip_of_tubeGluing hM hW h
  obtain ⟨p', hp', e1', e2', hq', -, hb1', -, hb2', -, -⟩ := exists_mem_tubeStrip_of_tubeGluing hM hW h'
  have h1 : W p = W p' := hS.injOn_normalizedTubeChart D' (mem_middleDomain_of_mem_tubeStrip hM hq).1 (mem_middleDomain_of_mem_tubeStrip hM hq').1 (e2.trans e2'.symm)
  have : p = p' := hW.1.injOn hp hp' h1
  subst this
  have hl : b.1.2 = b'.1.2 := by
    have := congrArg (fun x => xor x f) (hb2.symm.trans hb2')
    simpa using this
  obtain ⟨⟨c, l⟩, u⟩ := b
  obtain ⟨⟨c', l'⟩, u'⟩ := b'
  simp only at hb1 hb1' hl e1 e1'
  subst hb1 hb1' hl e1 e1'
  rfl

end
end PairGluingFold
end MonopoleEquations.BubbleGluing
