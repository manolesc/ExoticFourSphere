import MonopoleEquations.QuotientGluingModel.LocalDiffeomorphHomologyTransfer

open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations
namespace ModelCellDecomposition

variable {g : GluingData}

theorem pieceDomain_eq_endDomain_of_ne_middle {i : LabeledPiece} (hi : i.1 ≠ .middle) : g.pieceDomain i = g.endDomain := by
  obtain ⟨p, b⟩ := i; cases p <;> simp_all [GluingData.pieceDomain]

theorem pieceDomain_eq_middleDomain_of_eq_middle {i : LabeledPiece} (hi : i.1 = .middle) : g.pieceDomain i = g.middleDomain := by
  obtain ⟨p, b⟩ := i; cases p <;> simp_all [GluingData.pieceDomain]

theorem sectorCutoff_eq_of_ne_middle {a : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 ≠ .middle) : g.sectorCutoff a = min 1 ((35 - g.scaledLogNormRadius a.2) / 5) := by
  simp [GluingData.sectorCutoff, ha]

theorem sectors_endPiece_ne_middle (i : Fin 6) : (g.sectors i).endPiece ≠ .middle := by
  fin_cases i <;> simp [GluingData.sectors]

theorem middle_of_pairGluingSymm {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : a.1.1 = .middle ∧ b.1.1 = .middle := by
  unfold GluingData.PairGluingSymm GluingData.PairGluing GluingData.TubeGluing at h
  rcases h with (h | h) | (h | h) <;> exact ⟨by tauto, by tauto⟩

theorem middle_of_foldGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) : a.1.1 = .middle ∧ b.1.1 = .middle := by
  unfold GluingData.FoldGluing GluingData.TubeGluing at h
  rcases h with h | h | h | h <;> exact ⟨h.1, h.2.1⟩

theorem middle_and_end_of_sectorGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.SectorGluing a b) : a.1.1 = .middle ∧ b.1.1 ≠ .middle ∧ a.2 ∈ g.middleDomain ∧ b.2 ∈ g.endDomain := by
  obtain ⟨i, h1, h2, -, h4, h5, -⟩ := h
  exact ⟨h1, h2 ▸ sectors_endPiece_ne_middle _, h4, h5⟩

theorem eq_of_relAfterWalls_of_ne_middle {a b : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 ≠ .middle) (h : g.RelAfterWalls a b) : a = b := by
  rcases h with h | ⟨a', b', h1, h2, -⟩
  · exact h.2
  · obtain rfl := h1.2
    exact absurd (middle_of_pairGluingSymm h2).1 ha

theorem eq_of_relAfterFolds_of_ne_middle {a b : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 ≠ .middle) (h : g.RelAfterFolds a b) : a = b := by
  rcases h with h | ⟨a', b', h1, h2, -⟩
  · exact eq_of_relAfterWalls_of_ne_middle ha h
  · obtain rfl := eq_of_relAfterWalls_of_ne_middle ha h1
    exact absurd (middle_of_foldGluing h2).1 ha

theorem relAfterFolds_refl {a : LabeledPiece × ComplexTwoSpace} (ha : a.2 ∈ g.pieceDomain a.1) : g.RelAfterFolds a a := Or.inl (Or.inl ⟨ha, rfl⟩)

theorem eq_of_relAfterSectors_of_ne_middle (hCl : g.RelClassDescription) {a b : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 ≠ .middle) (hb : b.1.1 ≠ .middle)
    (h : g.RelAfterSectors a b) : a = b := by
  rcases h with h | ⟨a', b', h1, h2, h3⟩
  · exact eq_of_relAfterFolds_of_ne_middle ha h
  · obtain rfl := eq_of_relAfterFolds_of_ne_middle ha h1
    rcases h2 with q | q
    · exact absurd (middle_and_end_of_sectorGluing q).1 ha
    · have := hCl.isMiddlePoint_of_relAfterFolds b' b ⟨(middle_and_end_of_sectorGluing q).1, (middle_and_end_of_sectorGluing q).2.2.1⟩ h3
      exact absurd this.1 hb

section
variable {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem pieceMap_eq_iff_relAfterSectors (M : QuotientModel g C X) {a b : LabeledPiece × ComplexTwoSpace} (ha : a.2 ∈ g.pieceDomain a.1) (hb : b.2 ∈ g.pieceDomain b.1) :
    M.pieceMap a.1 a.2 = M.pieceMap b.1 b.2 ↔ g.RelAfterSectors a b :=
  M.isQuotientPresentation.eq_iff_rel a.1 b.1 a.2 ha b.2 hb

theorem mem_middleImage_iff (M : QuotientModel g C X) (hCl : g.RelClassDescription) (hF3 : IsFoldingInvolution g.pieceDomain g.RelAfterFolds g.SectorGluingSymm g.sectorCutoff)
    (hCS : ∀ b : LabeledPiece × ComplexTwoSpace, b.1.1 ≠ .middle → b.2 ∈ g.endDomain → 30 < g.scaledLogNormRadius b.2 → ∃ a, g.SectorGluing a b ∧ a.2 ∈ g.setOfLogRadiusGe 0)
    (x : X) :
    x ∈ M.middleImage ↔ ∀ i : LabeledPiece, i.1 ≠ .middle → ∀ κ ∈ g.endDomain, g.scaledLogNormRadius κ ≤ 35 → M.pieceMap i κ ≠ x := by
  constructor
  · rintro ⟨a, haM, ha3, -, rfl⟩ i hi κ hκ hκ35 he
    have hR := (pieceMap_eq_iff_relAfterSectors M (a := a) (b := (i, κ)) (by rw [pieceDomain_eq_middleDomain_of_eq_middle haM.1]; exact haM.2)
      (by rw [pieceDomain_eq_endDomain_of_ne_middle hi]; exact hκ)).1 he.symm
    rcases hR with h | ⟨a', b', h1, h2, h3⟩
    · exact hi (hCl.isMiddlePoint_of_relAfterFolds a (i, κ) haM h).1
    · have e1 := hF3.height_eq_of_rel a a' h1
      have e2 := (hF3.mem_height_of_fold a' b' h2).2.2.2
      have e3 := hF3.height_eq_of_rel b' (i, κ) h3
      rw [sectorCutoff_eq_of_ne_middle (a := (i, κ)) hi] at e3
      have : 0 ≤ min 1 ((35 - g.scaledLogNormRadius κ) / 5) := le_min zero_le_one (by linarith)
      simp only [] at e3 this
      linarith
  · intro H
    obtain ⟨i, u, hu, rfl⟩ := M.isQuotientPresentation.exists_eq x
    by_cases hi : i.1 = .middle
    · have hIsM : g.IsMiddlePoint (i, u) := ⟨hi, by rw [pieceDomain_eq_middleDomain_of_eq_middle hi] at hu; exact hu⟩
      by_cases h3 : 0 < g.sectorCutoff (i, u)
      · exact ⟨(i, u), hIsM, h3, trivial, rfl⟩
      · exfalso
        obtain ⟨a', b, h1, h2⟩ := hF3.exists_fold_of_height_lt_one i u hu (by linarith)
        have hM' := hCl.isMiddlePoint_of_relAfterFolds _ _ hIsM h1
        have hg : g.SectorGluing a' b := by
          rcases h2 with q | q
          · exact q
          · exact absurd hM'.1 (middle_and_end_of_sectorGluing q).2.1
        have hb := middle_and_end_of_sectorGluing hg
        have e1 := hF3.height_eq_of_rel _ _ h1
        have e2 := (hF3.mem_height_of_fold a' b h2).2.2.2
        rw [sectorCutoff_eq_of_ne_middle hb.2.1] at e2
        have hle : g.scaledLogNormRadius b.2 ≤ 35 := by
          by_contra hc
          have : min 1 ((35 - g.scaledLogNormRadius b.2) / 5) < 0 :=
            lt_of_le_of_lt (min_le_right _ _) (by linarith [not_le.mp hc])
          linarith
        have hbU : b.2 ∈ g.pieceDomain b.1 := by rw [pieceDomain_eq_endDomain_of_ne_middle hb.2.1]; exact hb.2.2.2
        exact H b.1 hb.2.1 b.2 hb.2.2.2 hle ((pieceMap_eq_iff_relAfterSectors M (a := (i, u)) (b := b) hu hbU).2
          (Or.inr ⟨a', b, h1, h2, relAfterFolds_refl hbU⟩)).symm
    · have hK : u ∈ g.endDomain := by rw [pieceDomain_eq_endDomain_of_ne_middle hi] at hu; exact hu
      by_cases h35 : g.scaledLogNormRadius u ≤ 35
      · exact absurd rfl (H i hi u hK h35)
      · obtain ⟨a, hg, -⟩ := hCS (i, u) hi hK (by linarith [not_le.mp h35])
        have ha := middle_and_end_of_sectorGluing hg
        have haU : a.2 ∈ g.pieceDomain a.1 := by rw [pieceDomain_eq_middleDomain_of_eq_middle ha.1]; exact ha.2.2.1
        have e2 := (hF3.mem_height_of_fold a (i, u) (Or.inl hg)).2.2.2
        rw [sectorCutoff_eq_of_ne_middle (a := (i, u)) hi] at e2
        have : min 1 ((35 - g.scaledLogNormRadius u) / 5) < 0 :=
          lt_of_le_of_lt (min_le_right _ _) (by linarith [not_le.mp h35])
        refine ⟨a, ⟨ha.1, ha.2.2.1⟩, by simp only [] at e2 this; linarith, trivial, ?_⟩
        exact (pieceMap_eq_iff_relAfterSectors M haU hu).2 (Or.inr ⟨a, (i, u), relAfterFolds_refl haU, Or.inl hg, relAfterFolds_refl hu⟩)
end

end ModelCellDecomposition
end MonopoleEquations
