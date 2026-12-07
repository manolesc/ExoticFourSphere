import MonopoleEquations.QuotientGluingModel.ChartInjectivityHypotheses
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ChartInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

variable (g : GluingData)

theorem pieceDomain_swapLabel (i : LabeledPiece) : g.pieceDomain (swapLabel i) = g.pieceDomain i := by
  obtain ⟨c, l⟩ := i; cases c <;> rfl

theorem tubeGluing_swapLabel {D D' : TubeFace} {f : Bool} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing D D' f W a b) :
    g.TubeGluing D D' f W (swapIndex a) (swapIndex b) := by
  obtain ⟨h1, h2, h3, rest⟩ := h
  refine ⟨h1, h2, ?_, rest⟩
  show (!b.1.2) = xor (!a.1.2) f
  rw [h3]; cases a.1.2 <;> cases f <;> rfl

theorem pairGluingSymm_swapLabel {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : g.PairGluingSymm (swapIndex a) (swapIndex b) := by
  rcases h with (h | h) | (h | h)
  · exact Or.inl (Or.inl (tubeGluing_swapLabel g h))
  · exact Or.inl (Or.inr (tubeGluing_swapLabel g h))
  · exact Or.inr (Or.inl (tubeGluing_swapLabel g h))
  · exact Or.inr (Or.inr (tubeGluing_swapLabel g h))

theorem foldGluing_swapLabel {a b : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) : g.FoldGluing (swapIndex a) (swapIndex b) := by
  rcases h with h | h | h | h
  · exact Or.inl (tubeGluing_swapLabel g h)
  · exact Or.inr (Or.inl (tubeGluing_swapLabel g h))
  · exact Or.inr (Or.inr (Or.inl (tubeGluing_swapLabel g h)))
  · exact Or.inr (Or.inr (Or.inr (tubeGluing_swapLabel g h)))

theorem sectorGluing_swapLabel {a b : LabeledPiece × ComplexTwoSpace} (h : g.SectorGluing a b) : g.SectorGluing (swapIndex a) (swapIndex b) := by
  obtain ⟨i, h1, h2, h3, rest⟩ := h
  refine ⟨i, h1, h2, ?_, rest⟩
  show (!b.1.2) = xor (!a.1.2) (g.sectors i).flipsLabel
  rw [h3]; cases a.1.2 <;> cases (g.sectors i).flipsLabel <;> rfl

theorem sectorGluingSymm_swapLabel {a b : LabeledPiece × ComplexTwoSpace} (h : g.SectorGluingSymm a b) : g.SectorGluingSymm (swapIndex a) (swapIndex b) := by
  rcases h with h | h
  · exact Or.inl (sectorGluing_swapLabel g h)
  · exact Or.inr (sectorGluing_swapLabel g h)

theorem identityRel_swapLabel {a b : LabeledPiece × ComplexTwoSpace} (h : IdentityRel g.pieceDomain a b) : IdentityRel g.pieceDomain (swapIndex a) (swapIndex b) := by
  obtain ⟨h1, rfl⟩ := h
  exact ⟨by show a.2 ∈ g.pieceDomain (swapLabel a.1); rw [pieceDomain_swapLabel]; exact h1, rfl⟩

theorem foldedRel_swapLabel {R Φ : LabeledPiece × ComplexTwoSpace → LabeledPiece × ComplexTwoSpace → Prop} (hR : ∀ a b, R a b → R (swapIndex a) (swapIndex b))
    (hΦ : ∀ a b, Φ a b → Φ (swapIndex a) (swapIndex b)) {a b : LabeledPiece × ComplexTwoSpace} (h : FoldedRel R Φ a b) :
    FoldedRel R Φ (swapIndex a) (swapIndex b) := by
  rcases h with h | ⟨a', b', h1, h2, h3⟩
  · exact Or.inl (hR _ _ h)
  · exact Or.inr ⟨swapIndex a', swapIndex b', hR _ _ h1, hΦ _ _ h2, hR _ _ h3⟩

theorem relAfterWalls_swapLabel {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) : g.RelAfterWalls (swapIndex a) (swapIndex b) :=
  foldedRel_swapLabel (fun _ _ h => identityRel_swapLabel g h) (fun _ _ h => pairGluingSymm_swapLabel g h) h

theorem relAfterFolds_swapLabel {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterFolds a b) : g.RelAfterFolds (swapIndex a) (swapIndex b) :=
  foldedRel_swapLabel (fun _ _ h => relAfterWalls_swapLabel g h) (fun _ _ h => foldGluing_swapLabel g h) h

theorem relAfterSectors_swapLabel {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterSectors a b) : g.RelAfterSectors (swapIndex a) (swapIndex b) :=
  foldedRel_swapLabel (fun _ _ h => relAfterFolds_swapLabel g h) (fun _ _ h => sectorGluingSymm_swapLabel g h) h

theorem relAfterSectors_of_relAfterWalls {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) : g.RelAfterSectors a b := Or.inl (Or.inl h)

theorem self_ne_swapLabel (a : LabeledPiece × ComplexTwoSpace) (h : a = swapIndex a) : False := by
  have := congrArg (fun x : LabeledPiece × ComplexTwoSpace => x.1.2) h
  simp [swapIndex, swapLabel] at this

theorem snd_eq_or_exists_tubeChart_of_relAfterWalls_swapLabel {c d : LabeledPiece × ComplexTwoSpace} (hl : d.1.2 = !c.1.2) (h : g.RelAfterWalls d (swapIndex c)) :
    d.2 = c.2 ∨ ∃ q ∈ g.normalizedTubeDomain .verticalInvDeck, ∃ q' ∈ g.normalizedTubeDomain .vertical,
      (g.normalizedTubeChart .verticalInvDeck q = d.2 ∧ g.normalizedTubeChart .vertical q' = c.2) ∨ (g.normalizedTubeChart .verticalInvDeck q = c.2 ∧ g.normalizedTubeChart .vertical q' = d.2) := by
  rcases (relAfterWalls_iff g).1 h with ⟨_, he⟩ | hp
  · left; rw [he]; rfl
  right
  rcases hp with (hG | hG) | (hG | hG)
  · exfalso
    have h3 := hG.2.2.1
    change (!c.1.2) = xor d.1.2 true at h3
    rw [hl] at h3; cases c.1.2 <;> simp at h3
  · obtain ⟨-, -, -, -, -, q, hq, q', hq', hqa, hqb, -, -⟩ := hG
    exact ⟨q, hq, q', hq', Or.inl ⟨hqa, hqb⟩⟩
  · exfalso
    have h3 := hG.2.2.1
    change d.1.2 = xor (!c.1.2) true at h3
    rw [hl] at h3; cases c.1.2 <;> simp at h3
  · obtain ⟨-, -, -, -, -, q, hq, q', hq', hqa, hqb, -, -⟩ := hG
    exact ⟨q, hq, q', hq', Or.inr ⟨hqa, hqb⟩⟩

theorem ne_neg_inv_conj {z : ℂ} (hz : z ≠ 0) (h : z = -(conj z)⁻¹) : False := by
  have hc : conj z ≠ 0 := by simpa using hz
  have h2 : z * conj z = -1 := by
    calc z * conj z = -(conj z)⁻¹ * conj z := by rw [← h]
      _ = -1 := by rw [neg_mul, inv_mul_cancel₀ hc]
  rw [Complex.mul_conj] at h2
  have h3 := congrArg Complex.re h2
  simp at h3
  linarith [Complex.normSq_nonneg z]

theorem not_relAfterWalls_swapLabel_of_verticalFold (hh : ChartInjectivityHypotheses g) {D : TubeFace} (hD : D = .verticalDeck ∨ D = .verticalInv) {c d : LabeledPiece × ComplexTwoSpace}
    (hG : g.TubeGluing D D true (fun p p' => p' = verticalFoldingMap p) c d) (hdc : g.RelAfterWalls d (swapIndex c)) : False := by
  obtain ⟨-, -, hl, -, -, p, hp, p', hp', hpc, hpd, -, rfl⟩ := hG
  have hl' : d.1.2 = !c.1.2 := by rw [hl]; cases c.1.2 <;> rfl
  rcases snd_eq_or_exists_tubeChart_of_relAfterWalls_swapLabel g hl' hdc with he | ⟨q, hq, q', hq', hx | hx⟩
  · have := hh.tube_strip_properties.injOn_normalizedTubeChart D hp' hp (hpd.trans (he.trans hpc.symm))
    have hp1 : p.1 ≠ 0 := by
      intro h0
      have h1 := hp.2.2
      rcases hD with rfl | rfl <;> simp [GluingData.fromNormalized, tubeDomain, verticalTubeDomain, h0] at h1
    exact ne_neg_inv_conj hp1 (congrArg Prod.fst this).symm
  · rcases hD with rfl | rfl
    · exact false_of_normalizedTubeChart_eq_of_not_neighbor g hh.neighbor_properties (D := .verticalDeck) (D' := .verticalInvDeck) (by decide) (by decide) hp' hq
        (hpd.trans hx.1.symm)
    · exact false_of_normalizedTubeChart_eq_of_not_neighbor g hh.neighbor_properties (D := .verticalInv) (D' := .vertical) (by decide) (by decide) hp hq'
        (hpc.trans hx.2.symm)
  · rcases hD with rfl | rfl
    · exact false_of_normalizedTubeChart_eq_of_not_neighbor g hh.neighbor_properties (D := .verticalDeck) (D' := .verticalInvDeck) (by decide) (by decide) hp hq
        (hpc.trans hx.1.symm)
    · exact false_of_normalizedTubeChart_eq_of_not_neighbor g hh.neighbor_properties (D := .verticalInv) (D' := .vertical) (by decide) (by decide) hp' hq'
        (hpd.trans hx.2.symm)

theorem not_pairGluingSymm_swapLabel (hh : ChartInjectivityHypotheses g) {a : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a (swapIndex a)) : False := by
  rcases h with (hG | hG) | (hG | hG)
  · obtain ⟨-, -, -, -, -, q, hq, q', hq', hqa, hqb, -, -⟩ := hG
    exact false_of_normalizedTubeChart_eq_of_not_neighbor g hh.neighbor_properties (D := .horizontal) (D' := .horizontalNegDeck) (by decide) (by decide) hq hq' (hqa.trans hqb.symm)
  · have h3 := hG.2.2.1
    change (!a.1.2) = xor a.1.2 false at h3
    cases a.1.2 <;> simp at h3
  · obtain ⟨-, -, -, -, -, q, hq, q', hq', hqa, hqb, -, -⟩ := hG
    exact false_of_normalizedTubeChart_eq_of_not_neighbor g hh.neighbor_properties (D := .horizontal) (D' := .horizontalNegDeck) (by decide) (by decide) hq hq' (hqa.trans hqb.symm)
  · have h3 := hG.2.2.1
    change a.1.2 = xor (!a.1.2) false at h3
    cases a.1.2 <;> simp at h3

end MonopoleEquations.ChartInjectivity
