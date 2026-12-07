import MonopoleEquations.QuotientGluingModel.CornerTransitionBounds
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ExtendedCoverInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

variable (g : GluingData)

theorem false_of_verticalGluingMap_corner_mem_deckTube (hO : g.IsAdmissible) (hA : g.CutoffProfileProperties) {p r s : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInvDeck)
    (hp' : verticalGluingMap p ∈ g.normalizedTubeDomain .vertical) (hr : r ∈ g.normalizedTubeDomain .horizontalNeg) (he : g.normalizedTubeChart .verticalInvDeck p = g.normalizedTubeChart .horizontalNeg r)
    (hs : s ∈ g.normalizedTubeDomain .horizontalDeck) (he' : g.normalizedTubeChart .vertical (verticalGluingMap p) = g.normalizedTubeChart .horizontalDeck s) : False := by
  have c1' : IsCornerZeroInfinity (g.fromNormalized .horizontalNeg r) (g.fromNormalized .verticalInvDeck p) := by
    simpa [IsCornerGluing] using isCornerGluing_of_normalizedTubeChart_eq g hO (by decide) hr hp he.symm
  have c2' : IsCornerZeroInfinity (g.fromNormalized .horizontalDeck s) (g.fromNormalized .vertical (verticalGluingMap p)) := by
    simpa [IsCornerGluing] using isCornerGluing_of_normalizedTubeChart_eq g hO (by decide) hs hp' he'.symm
  have b1 := norm_fromNormalized_fst_lt_tubeRadius g (by simp) hr
  have b2 := norm_fromNormalized_fst_lt_tubeRadius g (by simp) hs
  rw [c1'.1, fromNormalized_snd_of_vertical g (by simp) p] at b1
  rw [c2'.1, fromNormalized_snd_of_vertical g (by simp) (verticalGluingMap p)] at b2
  exact false_of_norm_transitionAtInfinity_lt_of_one_sub_inv hp.1 (tubeRadius_params_lt g hA).le b1 b2

theorem false_of_verticalFoldingMap_corner_mem_negTube (hO : g.IsAdmissible) (hA : g.CutoffProfileProperties) {p r r' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalDeck)
    (hp' : verticalFoldingMap p ∈ g.normalizedTubeDomain .verticalDeck) (hr : r ∈ g.normalizedTubeDomain .horizontalNeg) (he : g.normalizedTubeChart .horizontalNeg r = g.normalizedTubeChart .verticalDeck p)
    (hr' : r' ∈ g.normalizedTubeDomain .horizontalNeg) (he' : g.normalizedTubeChart .horizontalNeg r' = g.normalizedTubeChart .verticalDeck (verticalFoldingMap p)) : False := by
  have c1' : IsCornerInfinityZero (g.fromNormalized .horizontalNeg r) (g.fromNormalized .verticalDeck p) := by
    simpa [IsCornerGluing] using isCornerGluing_of_normalizedTubeChart_eq g hO (by decide) hr hp he
  have c2' : IsCornerInfinityZero (g.fromNormalized .horizontalNeg r') (g.fromNormalized .verticalDeck (verticalFoldingMap p)) := by
    simpa [IsCornerGluing] using isCornerGluing_of_normalizedTubeChart_eq g hO (by decide) hr' hp' he'
  have b1 := norm_fromNormalized_fst_mul_snd_lt_tubeRadius g (by simp) hr
  have b2 := norm_fromNormalized_fst_mul_snd_lt_tubeRadius g (by simp) hr'
  rw [← norm_neg, ← c1'.2, fromNormalized_snd_of_vertical g (by simp) p] at b1
  rw [← norm_neg, ← c2'.2, fromNormalized_snd_of_vertical g (by simp) (verticalFoldingMap p)] at b2
  exact false_of_norm_transitionAtZero_lt_of_one_sub_conj hp.1 (tubeRadius_params_lt g hA).le b1 b2

theorem false_of_tubeStrip_verticalDeck_eq_vertical (hB : g.TubeNeighborProperties) (hM : g.MiddleDomainProperties) {p s : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .verticalDeck 1)
    (hs : s ∈ g.tubeStrip .vertical 1) (he : g.normalizedTubeChart .verticalDeck p = g.normalizedTubeChart .vertical s) : False := by
  obtain ⟨j, hj, hlr, -⟩ :=
    hB.neighbor_of_normalizedTubeChart_eq .verticalDeck .vertical (by decide) p (mem_normalizedTubeDomain_of_mem_tubeStrip g hM hp).1 s (mem_normalizedTubeDomain_of_mem_tubeStrip g hM hs).1 he
  have hk := hp.2.2.2.2.2 j
  obtain ⟨a1, a2⟩ := scaledLogNorm_mem_Ioo_of_mem_tubeStrip g hp
  obtain ⟨b1, b2⟩ := scaledLogNorm_mem_Ioo_of_mem_tubeStrip g hs
  fin_cases j <;> simp [neighbor] at hj
  simp [neighborLogRadius, logCellCoords] at hlr hk
  obtain ⟨-, hk⟩ := hk
  simp only [lt_abs] at hk
  rcases hk with (h | h) | (h | h) <;> linarith

end MonopoleEquations.ExtendedCoverInjectivity
