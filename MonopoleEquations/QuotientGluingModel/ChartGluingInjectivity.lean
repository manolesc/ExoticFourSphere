import MonopoleEquations.QuotientGluingModel.CoverCoordinatesAndCollar
import FourManifoldQuotient.EtaleQuotientGluing.LogNormEstimates
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ChartInjectivity
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

theorem mem_tubeStrip_of_le {D : TubeFace} {m m' : ℝ} {p : ComplexTwoSpace} (h : p ∈ g.tubeStrip D m) (hm : m ≤ m') :
    p ∈ g.tubeStrip D m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, lt_of_lt_of_le h5 hm, h6⟩

theorem scaledLogNorm_bounds_of_mem_tubeStrip {D : TubeFace} {m : ℝ} {p : ComplexTwoSpace} (h : p ∈ g.tubeStrip D m) : -1 < g.scaledLogNorm p.1 ∧ g.scaledLogNorm p.1 < m :=
  ⟨h.2.2.2.1, h.2.2.2.2.1⟩

theorem mem_normalizedTubeDomain_of_mem_tubeStrip_one (hM : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (h : p ∈ g.tubeStrip D 1) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain :=
  (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith [(scaledLogNorm_bounds_of_mem_tubeStrip g h).2])).2 (mem_tubeStrip_of_le g h (by norm_num))

theorem mem_tubeStrip_one_of_mem_normalizedTubeDomain (hM : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hu : g.normalizedTubeChart D p ∈ g.middleDomain)
    (h1 : g.scaledLogNorm p.1 < 1) : p ∈ g.tubeStrip D 1 := by
  obtain ⟨a1, a2, a3, a4, _, a6⟩ := (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith)).1 ⟨hp, hu⟩
  exact ⟨a1, a2, a3, a4, h1, a6⟩

theorem false_of_normalizedTubeChart_eq_of_not_neighbor (hN : g.TubeNeighborProperties) {D D' : TubeFace} (hne : D ≠ D') (hn : ∀ j, neighbor D j ≠ D') {p p' : ComplexTwoSpace}
    (hp : p ∈ g.normalizedTubeDomain D) (hp' : p' ∈ g.normalizedTubeDomain D') (he : g.normalizedTubeChart D p = g.normalizedTubeChart D' p') : False := by
  obtain ⟨j, hj, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D D' hne p hp p' hp' he
  exact hn j hj.symm

def swapIndex (a : LabeledPiece × ComplexTwoSpace) : LabeledPiece × ComplexTwoSpace := (swapLabel a.1, a.2)

theorem pieceDomain_eq_middleDomain_of_middle {a : LabeledPiece × ComplexTwoSpace} (h : a.1.1 = .middle) : g.pieceDomain a.1 = g.middleDomain := by
  obtain ⟨⟨c, l⟩, u⟩ := a
  simp only at h; subst h; rfl

theorem piece_eq_middle_of_tubeGluing {D D' : TubeFace} {f : Bool} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing D D' f W a b) :
    a.1.1 = .middle ∧ b.1.1 = .middle := ⟨h.1, h.2.1⟩

theorem mem_middleDomain_of_tubeGluing {D D' : TubeFace} {f : Bool} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing D D' f W a b) :
    a.2 ∈ g.middleDomain ∧ b.2 ∈ g.middleDomain := ⟨h.2.2.2.1, h.2.2.2.2.1⟩

theorem piece_eq_middle_of_pairGluingSymm {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : a.1.1 = .middle ∧ b.1.1 = .middle := by
  rcases h with (h | h) | (h | h)
  · exact piece_eq_middle_of_tubeGluing g h
  · exact piece_eq_middle_of_tubeGluing g h
  · exact (piece_eq_middle_of_tubeGluing g h).symm
  · exact (piece_eq_middle_of_tubeGluing g h).symm

theorem mem_middleDomain_of_pairGluingSymm {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : a.2 ∈ g.middleDomain ∧ b.2 ∈ g.middleDomain := by
  rcases h with (h | h) | (h | h)
  · exact mem_middleDomain_of_tubeGluing g h
  · exact mem_middleDomain_of_tubeGluing g h
  · exact (mem_middleDomain_of_tubeGluing g h).symm
  · exact (mem_middleDomain_of_tubeGluing g h).symm

theorem pairGluingSymm_symm {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : g.PairGluingSymm b a := Or.symm h

theorem piece_eq_middle_of_foldGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) : a.1.1 = .middle ∧ b.1.1 = .middle := by
  rcases h with h | h | h | h <;> exact piece_eq_middle_of_tubeGluing g h

theorem identityRel_self_of_mem_middleDomain {a : LabeledPiece × ComplexTwoSpace} (hM : a.1.1 = .middle) (h : a.2 ∈ g.middleDomain) : IdentityRel g.pieceDomain a a :=
  ⟨by rw [pieceDomain_eq_middleDomain_of_middle g hM]; exact h, rfl⟩

theorem relAfterWalls_iff {a b : LabeledPiece × ComplexTwoSpace} : g.RelAfterWalls a b ↔ (a.2 ∈ g.pieceDomain a.1 ∧ a = b) ∨ g.PairGluingSymm a b := by
  unfold GluingData.RelAfterWalls FoldedRel IdentityRel
  constructor
  · rintro (h | ⟨a', b', ⟨_, rfl⟩, hp, ⟨_, rfl⟩⟩)
    · exact Or.inl h
    · exact Or.inr hp
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨a, b, ⟨by rw [pieceDomain_eq_middleDomain_of_middle g (piece_eq_middle_of_pairGluingSymm g h).1]; exact (mem_middleDomain_of_pairGluingSymm g h).1, rfl⟩, h,
        ⟨by rw [pieceDomain_eq_middleDomain_of_middle g (piece_eq_middle_of_pairGluingSymm g h).2]; exact (mem_middleDomain_of_pairGluingSymm g h).2, rfl⟩⟩

theorem piece_eq_of_relAfterWalls {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) : a.1.1 = b.1.1 := by
  rcases (relAfterWalls_iff g).1 h with ⟨_, rfl⟩ | hp
  · rfl
  · rw [(piece_eq_middle_of_pairGluingSymm g hp).1, (piece_eq_middle_of_pairGluingSymm g hp).2]

theorem eq_of_relAfterWalls_of_ne_middle {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) (ha : a.1.1 ≠ .middle) : a = b := by
  rcases (relAfterWalls_iff g).1 h with ⟨_, h⟩ | hp
  · exact h
  · exact absurd (piece_eq_middle_of_pairGluingSymm g hp).1 ha

theorem piece_eq_of_relAfterFolds {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterFolds a b) : a.1.1 = b.1.1 := by
  unfold GluingData.RelAfterFolds FoldedRel at h
  rcases h with h | ⟨a', b', h1, hp, h2⟩
  · exact piece_eq_of_relAfterWalls g h
  · rw [piece_eq_of_relAfterWalls g h1, (piece_eq_middle_of_foldGluing g hp).1, ← (piece_eq_middle_of_foldGluing g hp).2, piece_eq_of_relAfterWalls g h2]

theorem eq_of_relAfterFolds_of_ne_middle {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterFolds a b) (ha : a.1.1 ≠ .middle) : a = b := by
  unfold GluingData.RelAfterFolds FoldedRel at h
  rcases h with h | ⟨a', b', h1, hp, h2⟩
  · exact eq_of_relAfterWalls_of_ne_middle g h ha
  · exact absurd ((piece_eq_of_relAfterWalls g h1).trans (piece_eq_middle_of_foldGluing g hp).1) ha

theorem piece_eq_middle_and_ne_middle_of_sectorGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.SectorGluing a b) : a.1.1 = .middle ∧ b.1.1 ≠ .middle := by
  obtain ⟨i, h1, h2, -⟩ := h
  refine ⟨h1, ?_⟩
  rw [h2]
  fin_cases i <;> simp [GluingData.sectors]

theorem relAfterFolds_of_relAfterSectors_of_middle {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterSectors a b) (ha : a.1.1 = .middle) (hb : b.1.1 = .middle) : g.RelAfterFolds a b := by
  unfold GluingData.RelAfterSectors FoldedRel at h
  rcases h with h | ⟨c, d, h1, hp, h2⟩
  · exact h
  · exfalso
    rcases hp with hp | hp
    · have := (piece_eq_middle_and_ne_middle_of_sectorGluing g hp).2
      rw [piece_eq_of_relAfterFolds g h2, hb] at this
      exact this rfl
    · have := (piece_eq_middle_and_ne_middle_of_sectorGluing g hp).2
      rw [← piece_eq_of_relAfterFolds g h1, ha] at this
      exact this rfl

theorem eq_of_relAfterSectors_of_ne_middle {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterSectors a b) (ha : a.1.1 ≠ .middle) (hb : b.1.1 ≠ .middle) : a = b := by
  unfold GluingData.RelAfterSectors FoldedRel at h
  rcases h with h | ⟨c, d, h1, hp, h2⟩
  · exact eq_of_relAfterFolds_of_ne_middle g h ha
  · exfalso
    have hc := eq_of_relAfterFolds_of_ne_middle g h1 ha
    subst hc
    rcases hp with hp | hp
    · exact ha (piece_eq_middle_and_ne_middle_of_sectorGluing g hp).1
    · exact hb ((piece_eq_of_relAfterFolds g h2).symm.trans (piece_eq_middle_and_ne_middle_of_sectorGluing g hp).1)

theorem relAfterWalls_trans (hF : IsFoldingInvolution g.pieceDomain (IdentityRel g.pieceDomain) g.PairGluingSymm g.pairGluingCutoff) {a b c : LabeledPiece × ComplexTwoSpace} (h1 : g.RelAfterWalls a b)
    (h2 : g.RelAfterWalls b c) : g.RelAfterWalls a c := by
  rcases (relAfterWalls_iff g).1 h1 with ⟨_, rfl⟩ | p1
  · exact h2
  rcases (relAfterWalls_iff g).1 h2 with ⟨_, rfl⟩ | p2
  · exact h1
  have hb := identityRel_self_of_mem_middleDomain g (piece_eq_middle_of_pairGluingSymm g p1).2 (mem_middleDomain_of_pairGluingSymm g p1).2
  have := hF.rel_of_fold_of_rel b b a c (pairGluingSymm_symm g p1) p2 hb
  obtain ⟨ha, rfl⟩ := this
  exact (relAfterWalls_iff g).2 (Or.inl ⟨ha, rfl⟩)

end MonopoleEquations.ChartInjectivity
