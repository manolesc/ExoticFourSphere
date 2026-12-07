import MonopoleEquations.QuotientGluingModel.LogNormBandHomology

open Set

noncomputable section
namespace MonopoleEquations
namespace RadialRegionHomology
open FourManifoldQuotient MonopoleEquations.BubbleGluing

theorem gluingData_scaledLogNorm_eq (g : GluingData) (z : ℂ) : g.scaledLogNorm z = scaledLogNorm g.heightUnit z := rfl

theorem mem_iff_mem_min {I : Set ℝ} {Q : Set (ℝ × ℝ)} (hQ80 : ∀ ρ ∈ I, ∀ r, 80 ≤ r → (ρ, r) ∈ Q)
    {ρ r : ℝ} (hρ : ρ ∈ I) : (ρ, r) ∈ Q ↔ (ρ, min r 90) ∈ Q := by
  rcases le_total r 90 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    exact ⟨fun _ => hQ80 ρ hρ 90 (by norm_num), fun _ => hQ80 ρ hρ r (by linarith)⟩

theorem radialRegion_eq {g : GluingData} (Nbr : g.TubeNeighborProperties) (Nrm : g.FromNormalizedProperties) {D : TubeFace} {I : Set ℝ}
    {Q : Fin 3 → Set (ℝ × ℝ)} (hI50 : I ⊆ Ioo (-50) 50) (hQ100 : ∀ j, ∀ z ∈ Q j, -100 < z.2) :
    g.radialRegion D I Q = {p | p ∈ logNormBandSet g.heightUnit I 1 ∧ ∀ j, (scaledLogNorm g.heightUnit p.1, g.neighborOffset D j p.2) ∈ Q j} := by
  ext p
  constructor
  · rintro ⟨hd, hI, hq⟩
    exact ⟨⟨Nrm.fst_ne_zero_of_mem_normalizedTubeDomain D p hd, hI, hd.1, hd.2.1⟩, hq⟩
  · rintro ⟨ht, hq⟩
    exact ⟨Nbr.mem_normalizedTubeDomain_of_bounds D p ht.1 ht.2.2.1 ht.2.2.2 (abs_lt.2 (hI50 ht.2.1)) (fun j => hQ100 j _ (hq j)),
      ht.2.1, hq⟩

theorem hasFiniteHomology_iUnion_fin_three [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] {Y : Type} [TopologicalSpace Y] (A : Fin 3 → Set Y)
    (ho : ∀ j, IsOpen (A j)) (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hf : ∀ j, HasFiniteHomology ↥(A j)) :
    HasFiniteHomology ↥(⋃ j, A j) := by
  have he : ⋃ j, A j = A 0 ∪ A 1 ∪ A 2 := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨j, hj⟩
      fin_cases j
      · exact Or.inl (Or.inl hj)
      · exact Or.inl (Or.inr hj)
      · exact Or.inr hj
    · rintro ((h | h) | h) <;> exact ⟨_, h⟩
  rw [he]
  exact hasFiniteHomology_union_of_disjoint_isOpen ((ho 0).union (ho 1)) (ho 2)
    (disjoint_union_left.2 ⟨hd 0 2 (by decide), hd 1 2 (by decide)⟩)
    (hasFiniteHomology_union_of_disjoint_isOpen (ho 0) (ho 1) (hd 0 1 (by decide)) (hf 0) (hf 1)) (hf 2)

def coordContinuitySet : Set ComplexTwoSpace := {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1}

theorem isOpen_coordContinuitySet : IsOpen coordContinuitySet :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun continuous_snd continuous_const).inter (isOpen_ne_fun continuous_snd continuous_const))

theorem continuousOn_scaledLogNorm (s : ℝ) : ContinuousOn (fun p : ComplexTwoSpace => scaledLogNorm s p.1) coordContinuitySet := fun p hp =>
  (ContinuousAt.comp (f := Prod.fst) (continuousAt_scaledLogNorm s hp.1) continuous_fst.continuousAt).continuousWithinAt

theorem isOpen_logNormBandSet (s : ℝ) {I : Set ℝ} (hIo : IsOpen I) : IsOpen (logNormBandSet s I 1) := by
  have : logNormBandSet s I 1 = coordContinuitySet ∩ (fun p : ComplexTwoSpace => scaledLogNorm s p.1) ⁻¹' I := by
    ext p; simp only [logNormBandSet, coordContinuitySet, mem_ofPred_eq, mem_inter_iff, mem_preimage]; tauto
  rw [this]; exact (continuousOn_scaledLogNorm s).isOpen_inter_preimage isOpen_coordContinuitySet hIo

theorem isOpen_radialDataSet {m : LinearFractionalCoordChange} {er : ℂ → ℝ} (hm : m.IsLogRadialChart 1 er) (s : ℝ) {I : Set ℝ} {Q : Set (ℝ × ℝ)}
    (hI : IsOpen I) (hQ : IsOpen Q) : IsOpen (radialDataSet s I Q 1 er) := by
  have hG : ContinuousOn (fun p : ComplexTwoSpace => min (er p.2) 90) coordContinuitySet :=
    hm.continuousOn_min_radial.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have : radialDataSet s I Q 1 er = coordContinuitySet ∩ (fun p : ComplexTwoSpace => (scaledLogNorm s p.1, min (er p.2) 90)) ⁻¹' ((I ×ˢ Iio 90) ∩ Q) := by
    ext p
    simp only [radialDataSet, coordContinuitySet, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_prod, mem_Iio]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      rw [min_eq_left h4.le]
      exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩, h5⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩, h5⟩
      have h4' : er p.2 < 90 := by
        by_contra hc; rw [min_eq_right (not_lt.1 hc)] at h4; exact lt_irrefl _ h4
      rw [min_eq_left h4'.le] at h5
      exact ⟨h1, h2, h3, h4', h5⟩
  rw [this]
  exact ((continuousOn_scaledLogNorm s).prodMk hG).isOpen_inter_preimage isOpen_coordContinuitySet ((hI.prod isOpen_Iio).inter hQ)

theorem isRotationInvariant_and_isOpen_radialRegion {g : GluingData} (hs : 0 < g.heightUnit) (Nbr : g.TubeNeighborProperties) (Nrm : g.FromNormalizedProperties) (D : TubeFace) {I : Set ℝ}
    {Q : Fin 3 → Set (ℝ × ℝ)} (hIo : IsOpen I) (hI50 : I ⊆ Ioo (-50) 50) (hQo : ∀ j, IsOpen (Q j))
    (hQ100 : ∀ j, ∀ z ∈ Q j, -100 < z.2) (hQ80 : ∀ j, ∀ ρ ∈ I, ∀ r, 80 ≤ r → (ρ, r) ∈ Q j) :
    IsRotationInvariant (g.radialRegion D I Q) ∧ IsOpen (g.radialRegion D I Q) := by
  choose m hm using exists_isLogRadialChart_neighborOffset g hs D
  have hRot : IsRotationInvariant (g.radialRegion D I Q) := by
    rw [radialRegion_eq Nbr Nrm hI50 hQ100]
    rintro p ⟨ht, hq⟩
    refine ⟨ht.1, fun u => ⟨⟨mul_ne_zero (Circle.coe_ne_zero u) ht.1, ?_, ht.2.2⟩, fun j => ?_⟩⟩
    · show scaledLogNorm g.heightUnit ((u : ℂ) * p.1) ∈ I
      rw [scaledLogNorm_circle_mul]; exact ht.2.1
    · show (scaledLogNorm g.heightUnit ((u : ℂ) * p.1), g.neighborOffset D j p.2) ∈ Q j
      rw [scaledLogNorm_circle_mul]; exact hq j
  have hG : ∀ j, ContinuousOn (fun p : ComplexTwoSpace => min (g.neighborOffset D j p.2) 90) coordContinuitySet := fun j =>
    (hm j).continuousOn_min_radial.comp continuous_snd.continuousOn (fun p hp => hp.2)
  have hF : ∀ j, ContinuousOn (fun p : ComplexTwoSpace => (scaledLogNorm g.heightUnit p.1, min (g.neighborOffset D j p.2) 90)) coordContinuitySet := fun j =>
    (continuousOn_scaledLogNorm _).prodMk (hG j)
  have hRad : g.radialRegion D I Q =
      logNormBandSet g.heightUnit I 1 ∩ ⋂ j, (coordContinuitySet ∩ (fun p : ComplexTwoSpace => (scaledLogNorm g.heightUnit p.1, min (g.neighborOffset D j p.2) 90)) ⁻¹' Q j) := by
    rw [radialRegion_eq Nbr Nrm hI50 hQ100]; ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    constructor
    · rintro ⟨ht, hq⟩
      exact ⟨ht, fun j => ⟨⟨ht.1, ht.2.2.1, ht.2.2.2⟩, (mem_iff_mem_min (hQ80 j) ht.2.1).1 (hq j)⟩⟩
    · rintro ⟨ht, hq⟩
      exact ⟨ht, fun j => (mem_iff_mem_min (hQ80 j) ht.2.1).2 (hq j).2⟩
  refine ⟨hRot, ?_⟩
  rw [hRad]
  exact (isOpen_logNormBandSet _ hIo).inter (isOpen_iInter_of_finite fun j =>
    (hF j).isOpen_inter_preimage isOpen_coordContinuitySet (hQo j))

theorem radialRegionFiniteHomology [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] [Fact AlternatingRankSumPuncturedPlaneAndArrangement] [Fact BubbleGluing.TubeStripPropertiesHold]
    [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.NormalizationPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold] : BubbleGluing.RadialRegionFiniteHomology := by
  intro g hg D I Q hIo hIc hI50 hQo hQ100 hQ80 hQf
  have hS := (Fact.out : BubbleGluing.TubeStripPropertiesHold) g hg
  have Nbr := (Fact.out : BubbleGluing.NeighborPropertiesHold) g hg
  have Nrm := (Fact.out : BubbleGluing.NormalizationPropertiesHold) g hg
  have hs : 0 < g.heightUnit := by
    have := ((Fact.out : BubbleGluing.ParameterBoundsHold) g hg).depth_ge
    unfold GluingData.heightUnit; linarith
  choose m hm using exists_isLogRadialChart_neighborOffset g hs D
  obtain ⟨hRot, hRo⟩ := isRotationInvariant_and_isOpen_radialRegion hs Nbr Nrm D hIo hI50 hQo hQ100 hQ80
  refine ⟨hRot, hRo, ?_⟩
  rcases I.eq_empty_or_nonempty with hIe | hne
  · apply hasFiniteHomology_of_eq_empty
    ext p; simp [GluingData.radialRegion, hIe]
  have hG : ∀ j, ContinuousOn (fun p : ComplexTwoSpace => min (g.neighborOffset D j p.2) 90) coordContinuitySet := fun j =>
    (hm j).continuousOn_min_radial.comp continuous_snd.continuousOn (fun p hp => hp.2)
  have hTo := isOpen_logNormBandSet g.heightUnit hIo
  let Vs : Fin 3 → Set ComplexTwoSpace := fun j => {p | p ∈ logNormBandSet g.heightUnit I 1 ∧ g.neighborOffset D j p.2 < 90}
  have hVs : ∀ j, IsOpen (Vs j) := by
    intro j
    have : Vs j = logNormBandSet g.heightUnit I 1 ∩ (coordContinuitySet ∩ (fun p : ComplexTwoSpace => min (g.neighborOffset D j p.2) 90) ⁻¹' Iio 90) := by
      ext p; simp only [Vs, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio, min_lt_iff]
      constructor
      · rintro ⟨ht, h⟩; exact ⟨ht, ⟨ht.1, ht.2.2.1, ht.2.2.2⟩, Or.inl h⟩
      · rintro ⟨ht, -, h | h⟩
        · exact ⟨ht, h⟩
        · exact absurd h (lt_irrefl _)
    rw [this]; exact hTo.inter ((hG j).isOpen_inter_preimage isOpen_coordContinuitySet isOpen_Iio)
  let Ws : Fin 3 → Set ComplexTwoSpace := fun j => radialDataSet g.heightUnit I (Q j) 1 (g.neighborOffset D j)
  have hWs : ∀ j, IsOpen (Ws j) := fun j => isOpen_radialDataSet (hm j) g.heightUnit hIo (hQo j)
  have hU : g.radialRegion D I Q ∪ ⋃ j, Vs j = logNormBandSet g.heightUnit I 1 := by
    rw [radialRegion_eq Nbr Nrm hI50 hQ100]
    ext p
    simp only [Vs, mem_union, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro (⟨ht, -⟩ | ⟨j, ht, -⟩) <;> exact ht
    · intro ht
      by_cases hq : ∀ j, (scaledLogNorm g.heightUnit p.1, g.neighborOffset D j p.2) ∈ Q j
      · exact Or.inl ⟨ht, hq⟩
      · push Not at hq
        obtain ⟨j, hj⟩ := hq
        refine Or.inr ⟨j, ht, ?_⟩
        by_contra hc
        exact hj (hQ80 j _ ht.2.1 _ (by linarith [not_lt.1 hc]))
  have hInt : g.radialRegion D I Q ∩ ⋃ j, Vs j = ⋃ j, Ws j := by
    rw [radialRegion_eq Nbr Nrm hI50 hQ100]
    ext p
    simp only [Vs, Ws, radialDataSet, logNormBandSet, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨⟨ht, hq⟩, j, -, hj⟩
      exact ⟨j, ht.1, ht.2.1, ht.2.2, hj, hq j⟩
    · rintro ⟨j, h1, h2, h3, h4, h5⟩
      refine ⟨⟨⟨h1, h2, h3⟩, fun i => ?_⟩, j, ⟨h1, h2, h3⟩, h4⟩
      by_cases hij : i = j
      · subst hij; exact h5
      · apply hQ80 i _ h2
        by_contra hc
        exact hij (hS.eq_of_neighborOffset_lt D i j p.2 h3.1 h3.2 (by linarith) (by linarith))
  have hWd : ∀ i j, i ≠ j → Disjoint (Ws i) (Ws j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro p ⟨-, -, h3, h4, -⟩ ⟨-, -, -, h4', -⟩
    exact hij (hS.eq_of_neighborOffset_lt D i j p.2 h3.1 h3.2 (by linarith) (by linarith))
  have hWf : HasFiniteHomology ↥(⋃ j, Ws j) :=
    hasFiniteHomology_iUnion_fin_three Ws hWs hWd (fun j => (hm j).hasFiniteHomology_radialDataSet hs.ne' I (Q j) (hQf j))
  exact ((Fact.out : AlternatingRankSumOpenUnionFormula) ComplexTwoSpace (g.radialRegion D I Q) (⋃ j, Vs j) hRo (isOpen_iUnion hVs)).2.1
    (hasFiniteHomology_congr_set hU.symm (hasFiniteHomology_logNormBandSet hs.ne' I hIc hne 1)) (hasFiniteHomology_congr_set hInt.symm hWf) |>.1

end RadialRegionHomology
end MonopoleEquations
