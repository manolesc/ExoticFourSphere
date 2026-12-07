import MonopoleEquations.QuotientGluingModel.SectorCutoffMin
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace SectorGluing
variable {g : GluingData}

lemma pieceDomain_eq_middleDomain {i : LabeledPiece} (h : i.1 = .middle) : g.pieceDomain i = g.middleDomain := by
  obtain ⟨a, b⟩ := i; simp only at h; subst h; rfl
lemma pieceDomain_eq_endDomain_of_ne_middle {i : LabeledPiece} (h : i.1 ≠ .middle) : g.pieceDomain i = g.endDomain := by
  obtain ⟨a, b⟩ := i; cases a
  · exact absurd rfl h
  · rfl
  · rfl

lemma relAfterFolds_refl_of_mem {a : LabeledPiece × ComplexTwoSpace} (h : a.2 ∈ g.pieceDomain a.1) : g.RelAfterFolds a a := Or.inl (Or.inl ⟨h, rfl⟩)

lemma middle_mem_middleDomain_of_tubeGluing {D D' : TubeFace} {fl : Bool} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing D D' fl W a b) :
    a.1.1 = .middle ∧ b.1.1 = .middle ∧ a.2 ∈ g.middleDomain ∧ b.2 ∈ g.middleDomain :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

lemma middle_mem_middleDomain_of_pairGluingSymm {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : a.1.1 = .middle ∧ b.1.1 = .middle ∧ a.2 ∈ g.middleDomain ∧ b.2 ∈ g.middleDomain := by
  rcases h with (h | h) | (h | h)
  · exact middle_mem_middleDomain_of_tubeGluing h
  · exact middle_mem_middleDomain_of_tubeGluing h
  · obtain ⟨h1, h2, h3, h4⟩ := middle_mem_middleDomain_of_tubeGluing h; exact ⟨h2, h1, h4, h3⟩
  · obtain ⟨h1, h2, h3, h4⟩ := middle_mem_middleDomain_of_tubeGluing h; exact ⟨h2, h1, h4, h3⟩

lemma middle_mem_middleDomain_of_foldGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) : a.1.1 = .middle ∧ b.1.1 = .middle ∧ a.2 ∈ g.middleDomain ∧ b.2 ∈ g.middleDomain := by
  rcases h with h | h | h | h <;> exact middle_mem_middleDomain_of_tubeGluing h

lemma eq_or_pairGluingSymm_of_relAfterWalls {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) : a = b ∨ g.PairGluingSymm a b := by
  rcases h with ⟨_, rfl⟩ | ⟨x, y, ⟨_, rfl⟩, hp, ⟨_, rfl⟩⟩
  · left; rfl
  · right; exact hp

lemma eq_or_middle_mem_middleDomain_of_relAfterFolds {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterFolds a b) :
    a = b ∨ (a.1.1 = .middle ∧ b.1.1 = .middle ∧ a.2 ∈ g.middleDomain ∧ b.2 ∈ g.middleDomain) := by
  rcases h with h | ⟨x, y, h1, h2, h3⟩
  · rcases eq_or_pairGluingSymm_of_relAfterWalls h with rfl | hp
    · left; rfl
    · right; exact middle_mem_middleDomain_of_pairGluingSymm hp
  · right
    obtain ⟨x1, y1, x2, y2⟩ := middle_mem_middleDomain_of_foldGluing h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases eq_or_pairGluingSymm_of_relAfterWalls h1 with rfl | hp
      · exact x1
      · exact (middle_mem_middleDomain_of_pairGluingSymm hp).1
    · rcases eq_or_pairGluingSymm_of_relAfterWalls h3 with rfl | hp
      · exact y1
      · exact (middle_mem_middleDomain_of_pairGluingSymm hp).2.1
    · rcases eq_or_pairGluingSymm_of_relAfterWalls h1 with rfl | hp
      · exact x2
      · exact (middle_mem_middleDomain_of_pairGluingSymm hp).2.2.1
    · rcases eq_or_pairGluingSymm_of_relAfterWalls h3 with rfl | hp
      · exact y2
      · exact (middle_mem_middleDomain_of_pairGluingSymm hp).2.2.2

lemma sectorGluing_iff_of_relAfterWalls (hg : g.IsAdmissible) (CI : SectorGluingInvariant) {a a' c : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a a') : g.SectorGluing a c ↔ g.SectorGluing a' c := by
  rcases eq_or_pairGluingSymm_of_relAfterWalls h with rfl | hp
  · exact Iff.rfl
  · exact ⟨fun h' => CI g hg a a' c (Or.inl hp) h', fun h' => CI g hg a' a c (Or.inl hp.symm) h'⟩

lemma sectorGluing_iff_of_foldGluing (hg : g.IsAdmissible) (CI : SectorGluingInvariant) (F2 : FoldGluingIsFolding) {a a' c : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a a') :
    g.SectorGluing a c ↔ g.SectorGluing a' c := by
  refine ⟨fun h' => CI g hg a a' c (Or.inr h) h', fun h' => ?_⟩
  obtain ⟨b', a'', h1, h2, h3⟩ := (F2 g hg).exists_fold_symm a a' h
  exact (sectorGluing_iff_of_relAfterWalls hg CI h3).mp (CI g hg b' a'' c (Or.inr h2) ((sectorGluing_iff_of_relAfterWalls hg CI h1).mp h'))

lemma sectorGluing_iff_of_relAfterFolds (hg : g.IsAdmissible) (CI : SectorGluingInvariant) (F2 : FoldGluingIsFolding) {a a' c : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterFolds a a') :
    g.SectorGluing a c ↔ g.SectorGluing a' c := by
  rcases h with h | ⟨x, y, h1, h2, h3⟩
  · exact sectorGluing_iff_of_relAfterWalls hg CI h
  · exact (sectorGluing_iff_of_relAfterWalls hg CI h1).trans ((sectorGluing_iff_of_foldGluing hg CI F2 h2).trans (sectorGluing_iff_of_relAfterWalls hg CI h3))

lemma mem_middleDomain_endDomain_of_sectorGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.SectorGluing a b) :
    a.1.1 = .middle ∧ b.1.1 ≠ .middle ∧ a.2 ∈ g.middleDomain ∧ b.2 ∈ g.endDomain ∧ ∃ i, g.InSector i a.2 b.2 := by
  obtain ⟨i, h1, h2, _, h4, h5, h6⟩ := h
  exact ⟨h1, by rw [h2]; exact sectors_endPiece_ne_middle _, h4, h5, i, h6⟩

lemma mem_pieceDomain_of_sectorGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.SectorGluing a b) : a.2 ∈ g.pieceDomain a.1 ∧ b.2 ∈ g.pieceDomain b.1 := by
  obtain ⟨h1, h2, h3, h4, _⟩ := mem_middleDomain_endDomain_of_sectorGluing h
  exact ⟨by rw [pieceDomain_eq_middleDomain h1]; exact h3, by rw [pieceDomain_eq_endDomain_of_ne_middle h2]; exact h4⟩

lemma sectorCutoff_eq_of_sectorGluing (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {a b : LabeledPiece × ComplexTwoSpace} (h : g.SectorGluing a b) :
    g.sectorCutoff a = min 1 ((g.scaledLogNormRadius b.2 - 35) / 5) ∧ g.sectorCutoff b = min 1 ((35 - g.scaledLogNormRadius b.2) / 5) ∧
      30 < g.scaledLogNormRadius b.2 ∧ g.scaledLogNormRadius b.2 < 40 := by
  obtain ⟨h1, h2, h3, h4, i, h5⟩ := mem_middleDomain_endDomain_of_sectorGluing h
  exact ⟨sectorCutoff_eq_of_inSector hS hN h1 h5, sectorCutoff_eq_of_ne_middle h2, h3.2.2 i _ h5, h4.2.2⟩

lemma exists_sectorGluing_of_inSector (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {a : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 = .middle) (hu : a.2 ∈ g.middleDomain)
    {i : Fin 6} {κ : ComplexTwoSpace} (h : g.InSector i a.2 κ) (h40 : g.scaledLogNormRadius κ < 40) : ∃ b, g.SectorGluing a b := by
  have tb := inNormalizedTube_of_inSector hS h
  obtain ⟨-, n1, n2⟩ := scaledLogNormRadius_eq_sectorCellRadius hS hN tb.1 tb.2 h
  exact ⟨(((g.sectors i).endPiece, xor a.1.2 (g.sectors i).flipsLabel), κ), i, ha, rfl, rfl, hu, ⟨n1, n2, h40⟩, h⟩

lemma sectorCutoff_eq_one_of_not_exists_sectorGluing (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {a : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 = .middle) (hu : a.2 ∈ g.middleDomain)
    (h : ¬∃ b, g.SectorGluing a b) : g.sectorCutoff a = 1 := by
  by_cases hx : ∃ κ, ∃ i, g.InSector i a.2 κ
  · obtain ⟨κ, i, hi⟩ := hx
    rw [sectorCutoff_eq_of_inSector hS hN ha hi]
    by_cases h40 : g.scaledLogNormRadius κ < 40
    · exact absurd (exists_sectorGluing_of_inSector hS hN ha hu hi h40) h
    · exact min_one_sub_div_five_eq_one (not_lt.mp h40)
  · exact sectorCutoff_eq_one_of_not_inSector ha hx

lemma min_one_cutoff_eq_of_mem_Ioo {x : ℝ} (h1 : 30 < x) (h2 : x < 40) :
    min 1 ((x - 35) / 5) = (x - 35) / 5 ∧ min 1 ((35 - x) / 5) = (35 - x) / 5 := by
  constructor <;> apply min_eq_right <;> rw [div_le_one (by norm_num)] <;> linarith

end SectorGluing

open SectorGluing in
theorem sectorGluingSymm_isFolding [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact TopologicalPropertiesHold] [Fact SectorGluingInvariant]
    [Fact SectorGluingInjective] [Fact SectorGluingSurjective] [Fact SectorGluingIsLocalGraph] [Fact FoldGluingIsFolding] : SectorGluingSymmIsFolding := by
  intro g hg
  have hP := (Fact.out : ParameterBoundsHold) g hg
  have hNr := (Fact.out : NormalizationPropertiesHold) g hg
  have hS := (Fact.out : TubeStripPropertiesHold) g hg
  have hN := (Fact.out : NeighborPropertiesHold) g hg
  have hT := (Fact.out : TopologicalPropertiesHold) g hg
  have CI := (Fact.out : SectorGluingInvariant)
  have CJ := (Fact.out : SectorGluingInjective) g hg
  have F2 := (Fact.out : FoldGluingIsFolding)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | _ | _, f⟩
    · exact (continuousOn_sectorCutoffMin hS hN hT hP hNr).congr (fun u _ => sectorCutoff_eq_sectorCutoffMin hS hN rfl)
    all_goals
      exact (continuousOn_min continuousOn_const ((continuousOn_const.sub continuousOn_scaledLogNormRadius).div_const 5)).congr
        (fun u _ => sectorCutoff_eq_of_ne_middle (by simp))
  · intro i u hu
    by_cases hi : i.1 = .middle
    · by_cases hx : ∃ κ, ∃ j, g.InSector j u κ
      · obtain ⟨κ, j, hj⟩ := hx
        rw [sectorCutoff_eq_of_inSector hS hN (a := (i, u)) hi hj]
        have := ((pieceDomain_eq_middleDomain hi ▸ hu) : u ∈ g.middleDomain).2.2 j _ hj
        exact lt_min (by norm_num) (by rw [lt_div_iff₀ (by norm_num)]; linarith)
      · rw [sectorCutoff_eq_one_of_not_inSector (a := (i, u)) hi hx]; norm_num
    · rw [sectorCutoff_eq_of_ne_middle hi]
      have := ((pieceDomain_eq_endDomain_of_ne_middle hi ▸ hu) : u ∈ g.endDomain).2.2
      exact lt_min (by norm_num) (by rw [lt_div_iff₀ (by norm_num)]; simp only; linarith)
  · intro a b h
    rcases eq_or_middle_mem_middleDomain_of_relAfterFolds h with rfl | ⟨ha, hb, hua, hub⟩
    · rfl
    by_cases hc : ∃ c, g.SectorGluing a c
    · obtain ⟨c, hc⟩ := hc
      rw [(sectorCutoff_eq_of_sectorGluing hS hN hc).1, (sectorCutoff_eq_of_sectorGluing hS hN ((sectorGluing_iff_of_relAfterFolds hg CI F2 h).mp hc)).1]
    · have hc' : ¬∃ c, g.SectorGluing b c := fun ⟨c, h'⟩ => hc ⟨c, (sectorGluing_iff_of_relAfterFolds hg CI F2 h).mpr h'⟩
      rw [sectorCutoff_eq_one_of_not_exists_sectorGluing hS hN ha hua hc, sectorCutoff_eq_one_of_not_exists_sectorGluing hS hN hb hub hc']
  · intro a b h
    rcases h with h | h
    · obtain ⟨m1, m2⟩ := mem_pieceDomain_of_sectorGluing h
      obtain ⟨e1, e2, l1, l2⟩ := sectorCutoff_eq_of_sectorGluing hS hN h
      obtain ⟨hmin₁, hmin₂⟩ := min_one_cutoff_eq_of_mem_Ioo l1 l2
      refine ⟨m1, m2, ?_, ?_⟩
      · rw [e1, hmin₁, div_lt_one (by norm_num)]; linarith
      · rw [e1, e2, hmin₁, hmin₂]; ring
    · obtain ⟨m1, m2⟩ := mem_pieceDomain_of_sectorGluing h
      obtain ⟨e1, e2, l1, l2⟩ := sectorCutoff_eq_of_sectorGluing hS hN h
      obtain ⟨hmin₁, hmin₂⟩ := min_one_cutoff_eq_of_mem_Ioo l1 l2
      refine ⟨m2, m1, ?_, ?_⟩
      · rw [e2, hmin₂, div_lt_one (by norm_num)]; linarith
      · rw [e1, e2, hmin₁, hmin₂]; ring
  · exact ((Fact.out : SectorGluingIsLocalGraph) g hg).2
  · intro i u hu hlt
    by_cases hi : i.1 = .middle
    · have hc : ∃ c, g.SectorGluing (i, u) c := by
        by_contra hc
        rw [sectorCutoff_eq_one_of_not_exists_sectorGluing hS hN (a := (i, u)) hi (pieceDomain_eq_middleDomain hi ▸ hu) hc] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨c, hc⟩ := hc
      exact ⟨(i, u), c, relAfterFolds_refl_of_mem hu, Or.inl hc⟩
    · rw [sectorCutoff_eq_of_ne_middle hi] at hlt
      have h30 : 30 < g.scaledLogNormRadius u := by
        rcases min_lt_iff.mp hlt with h | h
        · exact absurd h (lt_irrefl _)
        · rw [div_lt_one (by norm_num)] at h; simp only at h; linarith
      obtain ⟨a, ha, _⟩ := (Fact.out : SectorGluingSurjective) g hg (i, u) hi (pieceDomain_eq_endDomain_of_ne_middle hi ▸ hu) h30
      exact ⟨(i, u), a, relAfterFolds_refl_of_mem hu, Or.inr ha⟩
  · intro a a' b b' h h' hr
    rcases h with h | h <;> rcases h' with h' | h'
    · have h'' := (sectorGluing_iff_of_relAfterFolds hg CI F2 hr).mp h
      have := CJ.2 a' b b' h'' h'
      subst this
      exact relAfterFolds_refl_of_mem (mem_pieceDomain_of_sectorGluing h).2
    · exfalso
      have p1 := mem_middleDomain_endDomain_of_sectorGluing h
      have p2 := mem_middleDomain_endDomain_of_sectorGluing h'
      rcases eq_or_middle_mem_middleDomain_of_relAfterFolds hr with rfl | ⟨_, h2, _⟩
      · exact p2.2.1 p1.1
      · exact p2.2.1 h2
    · exfalso
      have p1 := mem_middleDomain_endDomain_of_sectorGluing h
      have p2 := mem_middleDomain_endDomain_of_sectorGluing h'
      rcases eq_or_middle_mem_middleDomain_of_relAfterFolds hr with rfl | ⟨h1, _, _⟩
      · exact p1.2.1 p2.1
      · exact p1.2.1 h1
    · rcases eq_or_middle_mem_middleDomain_of_relAfterFolds hr with rfl | ⟨h1, _, _⟩
      · exact CJ.1 b b' a h h'
      · exact absurd h1 (mem_middleDomain_endDomain_of_sectorGluing h).2.1
  · intro a b h
    have hm : a.2 ∈ g.pieceDomain a.1 ∧ b.2 ∈ g.pieceDomain b.1 := by
      rcases h with h | h
      · exact mem_pieceDomain_of_sectorGluing h
      · exact (mem_pieceDomain_of_sectorGluing h).symm
    exact ⟨b, a, relAfterFolds_refl_of_mem hm.2, h.symm, relAfterFolds_refl_of_mem hm.1⟩
  · intro a b h hr
    have hab : a.1.1 = .middle ∧ b.1.1 ≠ .middle ∨ b.1.1 = .middle ∧ a.1.1 ≠ .middle := by
      rcases h with h | h
      · exact Or.inl ⟨(mem_middleDomain_endDomain_of_sectorGluing h).1, (mem_middleDomain_endDomain_of_sectorGluing h).2.1⟩
      · exact Or.inr ⟨(mem_middleDomain_endDomain_of_sectorGluing h).1, (mem_middleDomain_endDomain_of_sectorGluing h).2.1⟩
    rcases eq_or_middle_mem_middleDomain_of_relAfterFolds hr with rfl | ⟨h1, h2, _⟩ <;> tauto

instance instFactSectorGluingSymmIsFolding
    [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact TopologicalPropertiesHold] [Fact SectorGluingInvariant]
    [Fact SectorGluingInjective] [Fact SectorGluingSurjective] [Fact SectorGluingIsLocalGraph] [Fact FoldGluingIsFolding] : Fact SectorGluingSymmIsFolding := ⟨sectorGluingSymm_isFolding⟩

end MonopoleEquations.BubbleGluing
