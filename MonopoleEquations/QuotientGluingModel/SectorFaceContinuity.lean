import MonopoleEquations.QuotientGluingModel.SectorChartContinuity
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SectorContinuity
open MonopoleEquations.BubbleGluing

def sectorFirstFace : Fin 6 → TubeFace := ![.verticalInv, .vertical, .verticalInv, .vertical, .verticalDeck, .verticalInvDeck]
def sectorSecondFace : Fin 6 → TubeFace := ![.verticalInvDeck, .horizontalNegDeck, .horizontal, .verticalDeck, .horizontalNeg, .horizontalNeg]

theorem sectors_chartFace_eq (g : GluingData) (i : Fin 6) : (g.sectors i).chartFace = sectorFirstFace i := by fin_cases i <;> rfl
theorem sectors_adjacentFace_eq (g : GluingData) (i : Fin 6) : (g.sectors i).adjacentFace = sectorSecondFace i := by fin_cases i <;> rfl
theorem sectorFirstFace_ne_sectorSecondFace (i : Fin 6) : sectorFirstFace i ≠ sectorSecondFace i := by fin_cases i <;> decide
theorem sectorFaces_injective : ∀ i j : Fin 6, (sectorFirstFace j = sectorFirstFace i ∨ sectorFirstFace j = sectorSecondFace i) →
    (sectorSecondFace j = sectorFirstFace i ∨ sectorSecondFace j = sectorSecondFace i) → i = j := by decide
theorem sectors_chartFace_ne_adjacentFace (g : GluingData) (i : Fin 6) : (g.sectors i).chartFace ≠ (g.sectors i).adjacentFace := by
  rw [sectors_chartFace_eq, sectors_adjacentFace_eq]; exact sectorFirstFace_ne_sectorSecondFace i

theorem mem_tube_of_inSector {g : GluingData} {i : Fin 6} {u κ : ComplexTwoSpace} (h : g.InSector i u κ) :
    u ∈ tube g.params (g.sectors i).chartFace ∧ u ∈ tube g.params (g.sectors i).adjacentFace := by
  obtain ⟨h1, p, hp, e, -⟩ := h
  exact ⟨⟨p, hp, e⟩, h1⟩

theorem inSector_index_eq {g : GluingData} (hn : g.TubeNeighborProperties) {i j : Fin 6} {u κ κ' : ComplexTwoSpace}
    (h : g.InSector i u κ) (h' : g.InSector j u κ') : i = j := by
  obtain ⟨a1, a2⟩ := mem_tube_of_inSector h
  obtain ⟨b1, b2⟩ := mem_tube_of_inSector h'
  rw [sectors_chartFace_eq] at a1 b1
  rw [sectors_adjacentFace_eq] at a2 b2
  have a : ∀ {E : TubeFace}, u ∈ tube g.params E → E = sectorFirstFace i ∨ E = sectorSecondFace i := by
    intro E hE
    rcases hn.eq_or_eq_or_eq_of_mem_tube _ _ _ u a1 a2 hE with h | h | h
    · exact absurd h (sectorFirstFace_ne_sectorSecondFace i)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  exact sectorFaces_injective i j (a b1) (a b2)

theorem inSector_coord_eq {g : GluingData} (hk : TubeAtlas g.params) {i : Fin 6} {u κ κ' : ComplexTwoSpace}
    (h : g.InSector i u κ) (h' : g.InSector i u κ') : κ = κ' := by
  obtain ⟨-, p, hp, e1, rfl⟩ := h
  obtain ⟨-, q, hq, f1, rfl⟩ := h'
  rw [(hk.tubesAreOpenCharts _).2.2.1 hp hq (e1.trans f1.symm)]

theorem inSector_coord_ne_zero {g : GluingData} (hs : g.NormalizedTubeChartProperties) (hn : g.TubeNeighborProperties) {i : Fin 6} {u κ : ComplexTwoSpace}
    (h : g.InSector i u κ) : κ.1 ≠ 0 ∧ κ.2 ≠ 0 := by
  obtain ⟨a1, a2⟩ := mem_tube_of_inSector h
  rw [← hs.image_normalizedTubeChart] at a1 a2
  obtain ⟨q, hq, eq⟩ := a1
  obtain ⟨q', hq', eq'⟩ := a2
  obtain ⟨j, -, -, hj⟩ := hn.neighbor_of_normalizedTubeChart_eq _ _ (sectors_chartFace_ne_adjacentFace g i) q hq q' hq' (eq.trans eq'.symm)
  rw [eq] at hj
  obtain ⟨n1, n2, -⟩ := hj i κ h
  exact ⟨n1, n2⟩

theorem fst_ne_zero_of_mem_tubeDomain {k : Parameters} {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ tubeDomain k D) : p.1 ≠ 0 := by
  cases D <;> exact hp.1

theorem exists_continuousAt_eventually_inSector {g : GluingData} (hk : TubeAtlas g.params) (hs : g.NormalizedTubeChartProperties) (hn : g.TubeNeighborProperties) {i : Fin 6} {u κ : ComplexTwoSpace}
    (h : g.InSector i u κ) : ∃ κf : ComplexTwoSpace → ComplexTwoSpace, ContinuousAt κf u ∧ κf u = κ ∧
      ∀ᶠ v in 𝓝 u, g.InSector i v (κf v) := by
  obtain ⟨n1, n2⟩ := inSector_coord_ne_zero hs hn h
  obtain ⟨hT, p, hp, e, rfl⟩ := h
  have hTo : IsOpen (tube g.params (g.sectors i).adjacentFace) := by
    rw [← hs.image_normalizedTubeChart]; exact hs.isOpen_image_normalizedTubeChart _ _ (hs.isOpen_normalizedTubeDomain _) subset_rfl
  have hp1 : p.1 ≠ 0 := fst_ne_zero_of_mem_tubeDomain hp
  subst e
  obtain ⟨f, hf, hfp, ef⟩ := exists_continuousAt_localInverse_of_isSmoothLocalDiffeomorphAt ((hk.tubesAreOpenCharts _).2.2.2 p hp) (hk.tubesAreOpenCharts _).1 hp
  refine ⟨fun v => (g.sectors i).chart (f v), ?_, by simp only [hfp], ?_⟩
  · exact (continuousAt_sectors_chart g i hp1 n2).comp_of_eq hf hfp
  · filter_upwards [ef, hTo.mem_nhds hT] with v a b
    exact ⟨b, f v, a.1, a.2, rfl⟩

end MonopoleEquations.SectorContinuity
