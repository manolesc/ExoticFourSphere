import MonopoleEquations.ThinTubeGluing.FundamentalCellCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace FundamentalCellBoxIntegral

def fundamentalCellTranslate (L : DeckLattice) (p : ℤ × ℤ) : Set RealFourSpace :=
  {x | x 1 / L.screwShift - p.1 ∈ Ico (0 : ℝ) 1 ∧ x 3 / L.translationPeriod - p.2 ∈ Ico (0 : ℝ) 1}

def closedShell (ρ₁ ρ₂ : ℝ) : Set RealFourSpace := {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x ≤ ρ₂}

theorem deckTransform_coord (h : CoverCoordinateDeckProperties) (L : DeckLattice) (a b : ℤ) (x : RealFourSpace) :
    L.deckTransform a b x 1 = x 1 + a * L.screwShift ∧ L.deckTransform a b x 3 = x 3 + b * L.translationPeriod := by
  have hpt := h.2.2.2.2.2.2.1
  simp only [DeckLattice.deckTransform]
  exact ⟨(hpt _ _ _).2.1, (hpt _ _ _).2.2⟩

theorem fundamentalCellTranslate_eq_preimage (h : CoverCoordinateDeckProperties) (L : DeckLattice) (p : ℤ × ℤ) : fundamentalCellTranslate L p = L.deckTransform (-p.1) (-p.2) ⁻¹' L.fundamentalCell := by
  ext x
  have e := deckTransform_coord h L (-p.1) (-p.2) x
  simp only [fundamentalCellTranslate, DeckLattice.fundamentalCell, mem_preimage, mem_ofPred_eq, e.1, e.2]
  have h1 : (x 1 + ((-p.1 : ℤ) : ℝ) * L.screwShift) / L.screwShift = x 1 / L.screwShift - p.1 := by
    rw [add_div, mul_div_assoc, div_self L.screwShift_ne_zero]; push_cast; ring
  have h2 : (x 3 + ((-p.2 : ℤ) : ℝ) * L.translationPeriod) / L.translationPeriod = x 3 / L.translationPeriod - p.2 := by
    rw [add_div, mul_div_assoc, div_self L.translationPeriod_pos.ne']; push_cast; ring
  rw [h1, h2]

theorem eq_floor_of_mem_fundamentalCellTranslate {L : DeckLattice} {p : ℤ × ℤ} {x : RealFourSpace} (hx : x ∈ fundamentalCellTranslate L p) : p = (⌊x 1 / L.screwShift⌋, ⌊x 3 / L.translationPeriod⌋) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  refine Prod.ext ?_ ?_
  · symm; rw [Int.floor_eq_iff]; constructor <;> linarith
  · symm; rw [Int.floor_eq_iff]; constructor <;> linarith

theorem mem_fundamentalCellTranslate_floor (L : DeckLattice) (x : RealFourSpace) : x ∈ fundamentalCellTranslate L (⌊x 1 / L.screwShift⌋, ⌊x 3 / L.translationPeriod⌋) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith [Int.floor_le (x 1 / L.screwShift), Int.lt_floor_add_one (x 1 / L.screwShift), Int.floor_le (x 3 / L.translationPeriod),
      Int.lt_floor_add_one (x 3 / L.translationPeriod)]

theorem comp_deckTransform_eq_of_isDeckInvariant (h : CoverCoordinateDeckProperties) {L : DeckLattice} {ρ : ℝ} {u : RealFourSpace → ℝ} (hD : IsDeckInvariant L ρ u) (a b : ℤ) :
    ∀ x ∈ tube ρ, u (L.deckTransform a b x) = u x := by
  obtain ⟨-, -, hdk0, hadd, hinv, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L
  have hT : ∀ a b, ∀ x ∈ tube ρ, L.deckTransform a b x ∈ tube ρ := fun a b x hx => by
    show threeHalvesRadius _ < ρ
    rw [(hinv a b x).1]; exact hx
  have hA : ∀ a : ℤ, ∀ x ∈ tube ρ, u (L.deckTransform a 0 x) = u x := by
    intro a
    refine Int.induction_on a ?_ ?_ ?_
    · intro x _; rw [hdk0]
    · intro n ih x hx
      have e := hadd 1 0 n 0 x
      rw [add_zero, add_comm] at e
      rw [← e]
      exact ((hD _ (hT _ _ _ hx)).1).trans (ih x hx)
    · intro n ih x hx
      have e := hadd 1 0 (-(n : ℤ) - 1) 0 x
      rw [show (1 : ℤ) + (-(n : ℤ) - 1) = -n by ring, add_zero] at e
      rw [← ih x hx, ← e]
      exact ((hD _ (hT _ _ _ hx)).1).symm
  have hB : ∀ b : ℤ, ∀ x ∈ tube ρ, u (L.deckTransform 0 b x) = u x := by
    intro b
    refine Int.induction_on b ?_ ?_ ?_
    · intro x _; rw [hdk0]
    · intro n ih x hx
      have e := hadd 0 1 0 n x
      rw [add_zero, add_comm] at e
      rw [← e]
      exact ((hD _ (hT _ _ _ hx)).2).trans (ih x hx)
    · intro n ih x hx
      have e := hadd 0 1 0 (-(n : ℤ) - 1) x
      rw [show (1 : ℤ) + (-(n : ℤ) - 1) = -n by ring, add_zero] at e
      rw [← ih x hx, ← e]
      exact ((hD _ (hT _ _ _ hx)).2).symm
  intro x hx
  have e := hadd 0 b a 0 x
  rw [zero_add, add_zero] at e
  rw [← e, hB _ _ (hT _ _ _ hx), hA _ _ hx]

theorem setIntegral_fundamentalCellTranslate_closedShell_eq (h : CoverCoordinateDeckProperties) {L : DeckLattice} {ρ : ℝ} {u : RealFourSpace → ℝ} (hu : ContinuousOn u (tube ρ)) (hD : IsDeckInvariant L ρ u)
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₂ < ρ) (p : ℤ × ℤ) :
    MeasurableSet (fundamentalCellTranslate L p ∩ closedShell ρ₁ ρ₂) ∧ IntegrableOn (fun x => u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) (fundamentalCellTranslate L p ∩ closedShell ρ₁ ρ₂) ∧
    (∫ x in fundamentalCellTranslate L p ∩ closedShell ρ₁ ρ₂, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) = ∫ x in L.fundamentalCell ∩ closedShell ρ₁ ρ₂, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  obtain ⟨-, -, -, -, hinv, hsm, -, -, hcm, hcb⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L
  have hmp : MeasurePreserving (L.deckTransform (-p.1) (-p.2)) volume volume := (hsm _ _).2.1
  have hemb : MeasurableEmbedding (L.deckTransform (-p.1) (-p.2)) := (hsm _ _).2.2.isClosedEmbedding.measurableEmbedding
  have hpre : fundamentalCellTranslate L p ∩ closedShell ρ₁ ρ₂ = L.deckTransform (-p.1) (-p.2) ⁻¹' (L.fundamentalCell ∩ closedShell ρ₁ ρ₂) := by
    rw [fundamentalCellTranslate_eq_preimage h, preimage_inter]
    congr 1
    ext x
    simp only [closedShell, mem_preimage, mem_ofPred_eq, (hinv _ _ x).1]
  have hmS : MeasurableSet (L.fundamentalCell ∩ closedShell ρ₁ ρ₂) := hcm.inter (measurableSet_threeHalvesRadius_Icc h _ _)
  have hmS' : MeasurableSet (L.deckTransform (-p.1) (-p.2) ⁻¹' (L.fundamentalCell ∩ closedShell ρ₁ ρ₂)) := hmp.measurable hmS
  have heq : EqOn (fun x => u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ((fun x => u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ∘ L.deckTransform (-p.1) (-p.2))
      (L.deckTransform (-p.1) (-p.2) ⁻¹' (L.fundamentalCell ∩ closedShell ρ₁ ρ₂)) := by
    intro x hx
    have h2 : L.deckTransform (-p.1) (-p.2) x ∈ closedShell ρ₁ ρ₂ := hx.2
    simp only [closedShell, mem_ofPred_eq, (hinv _ _ x).1] at h2
    have hxT : x ∈ tube ρ := lt_of_le_of_lt h2.2 hρ
    simp only [Function.comp, comp_deckTransform_eq_of_isDeckInvariant h hD _ _ x hxT, (hinv _ _ x).2]
  have hint : IntegrableOn (fun x => u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) (L.fundamentalCell ∩ closedShell ρ₁ ρ₂) :=
    integrableOn_mul_volumeDensity h hu hρ (A := L.mesh) (fun x hx => ⟨(hcb x hx.1).1, (hcb x hx.1).2, hx.2.2⟩)
  rw [hpre]
  refine ⟨hmS', ?_, ?_⟩
  · exact ((hmp.integrableOn_comp_preimage hemb).2 hint).congr_fun heq.symm hmS'
  · rw [setIntegral_congr_fun hmS' heq]
    exact hmp.setIntegral_preimage_emb hemb (fun x => u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) (L.fundamentalCell ∩ closedShell ρ₁ ρ₂)

theorem setIntegral_iUnion_translates_eq_card_mul (h : CoverCoordinateDeckProperties) {L : DeckLattice} {ρ : ℝ} {u : RealFourSpace → ℝ} (hu : ContinuousOn u (tube ρ)) (hD : IsDeckInvariant L ρ u)
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₂ < ρ) (t : Finset (ℤ × ℤ)) :
    MeasurableSet (⋃ p ∈ t, fundamentalCellTranslate L p ∩ closedShell ρ₁ ρ₂) ∧
    IntegrableOn (fun x => u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) (⋃ p ∈ t, fundamentalCellTranslate L p ∩ closedShell ρ₁ ρ₂) ∧
    (∫ x in ⋃ p ∈ t, fundamentalCellTranslate L p ∩ closedShell ρ₁ ρ₂, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) =
      t.card * ∫ x in L.fundamentalCell ∩ closedShell ρ₁ ρ₂, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  have hd : Set.Pairwise (↑t) (Function.onFun Disjoint fun p => fundamentalCellTranslate L p ∩ closedShell ρ₁ ρ₂) := by
    intro p _ q _ hpq
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    exact hpq ((eq_floor_of_mem_fundamentalCellTranslate hx.1).trans (eq_floor_of_mem_fundamentalCellTranslate hx'.1).symm)
  refine ⟨Finset.measurableSet_biUnion _ fun p _ => (setIntegral_fundamentalCellTranslate_closedShell_eq h hu hD hρ p).1,
    integrableOn_finset_iUnion.2 fun p _ => (setIntegral_fundamentalCellTranslate_closedShell_eq h hu hD hρ p).2.1, ?_⟩
  rw [integral_biUnion_finset t (fun p _ => (setIntegral_fundamentalCellTranslate_closedShell_eq h hu hD hρ p).1) hd (fun p _ => (setIntegral_fundamentalCellTranslate_closedShell_eq h hu hD hρ p).2.1),
    Finset.sum_congr rfl (fun p _ => (setIntegral_fundamentalCellTranslate_closedShell_eq h hu hD hρ p).2.2), Finset.sum_const, nsmul_eq_mul]

end FundamentalCellBoxIntegral
end MonopoleEquations
