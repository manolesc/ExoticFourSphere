import MonopoleEquations.QuotientGluingModel.TubeNeighborGluing
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FaceTubeGluing
open MonopoleEquations.BubbleGluing

variable {g : GluingData}
variable [Fact MonopoleEquations.BubbleGluing.ParameterBoundsHold] [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NeighborPropertiesHold] [Fact MonopoleEquations.BubbleGluing.MiddleDomainPropertiesHold]
  [Fact MonopoleEquations.BubbleGluing.GluingMapsAreStripGluingMaps] [Fact MonopoleEquations.BubbleGluing.HorizontalDeckFoldRelProperties] [Fact MonopoleEquations.BubbleGluing.TubeChartsCompatibleAtCrossings]

lemma relAfterWalls_verticalFoldingMap_of_crossing (hg : g.IsAdmissible) (l : Bool) {p r r' : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontal 1)
    (hr : r ∈ g.tubeStrip .verticalDeck 1) (hr' : r' ∈ g.tubeStrip .verticalInv 1)
    (hs : verticalFoldingMap r ∈ g.tubeStrip .verticalDeck 1)
    (e : g.normalizedTubeChart .horizontal p = g.normalizedTubeChart .verticalDeck r) (e' : g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) = g.normalizedTubeChart .verticalInv r') :
    g.RelAfterWalls ((.middle, l), g.normalizedTubeChart .verticalDeck (verticalFoldingMap r)) ((.middle, xor l true), g.normalizedTubeChart .verticalInv (verticalFoldingMap r')) := by
  have S := (Fact.out : MonopoleEquations.BubbleGluing.TubeStripPropertiesHold) g hg
  have N := (Fact.out : MonopoleEquations.BubbleGluing.NeighborPropertiesHold) g hg
  have M := (Fact.out : MonopoleEquations.BubbleGluing.MiddleDomainPropertiesHold) g hg
  have JC := (Fact.out : MonopoleEquations.BubbleGluing.TubeChartsCompatibleAtCrossings) g hg
  obtain ⟨r0, hr0, e0, h1, h2⟩ := JC.1 p hp r (mem_normalizedTubeDomain_of_mem_tubeStrip M hr) e (by linarith [hr.2.2.2.2.1])
  have := S.injOn_normalizedTubeChart .verticalInv (mem_normalizedTubeDomain_of_mem_tubeStrip M hr') hr0 (e'.symm.trans e0)
  subst this
  obtain ⟨j, ej, e2, -⟩ := N.neighbor_of_normalizedTubeChart_eq .verticalDeck .horizontal (by decide) r (mem_normalizedTubeDomain_of_mem_tubeStrip M hr) p (mem_normalizedTubeDomain_of_mem_tubeStrip M hp) e.symm
  have hj : j = 1 := by
    revert ej; fin_cases j <;> simp [neighbor]
  subst hj
  have e2 : g.scaledLogNorm p.1 = g.scaledLogNorm (transitionAtInfinity r.2) + 1000 := e2
  have her : g.neighborOffset .verticalDeck 1 (verticalFoldingMap r).2 < 1 := by
    show g.scaledLogNorm (transitionAtInfinity (1 - conj r.2)) + 1000 < 1
    rw [transitionAtInfinity_one_sub_conj, scaledLogNorm_neg, scaledLogNorm_conj]
    linarith [hp.2.2.2.2.1]
  obtain ⟨pb, hb, eb⟩ := exists_mem_tubeStrip_neighbor_of_neighborOffset_lt N M (D := .verticalDeck) 1 hs her (fun _ _ => rfl) (by decide)
  have hb : pb ∈ g.tubeStrip .horizontal 1 := hb
  have eb : g.normalizedTubeChart .horizontal pb = g.normalizedTubeChart .verticalDeck (verticalFoldingMap r) := eb
  have hb' := ((Fact.out : MonopoleEquations.BubbleGluing.GluingMapsAreStripGluingMaps) g hg).1.1.1 hb
  obtain ⟨r1, -, e1, f1, f2⟩ := JC.1 pb hb (verticalFoldingMap r) (mem_normalizedTubeDomain_of_mem_tubeStrip M hs) eb (by linarith [hs.2.2.2.2.1])
  have hr1 : r1 = verticalFoldingMap r' := by
    refine Prod.ext ?_ (eq_of_transitionAtInfinity_eq ?_)
    · rw [f1]; simp [verticalFoldingMap, h1]
    · rw [f2]
      simp only [verticalFoldingMap]
      rw [transitionAtInfinity_one_sub_conj, transitionAtInfinity_one_sub_conj, h2]
      simp [map_div₀, map_neg, map_pow, Complex.conj_ofReal, neg_div, div_neg]
  rw [← eb, ← hr1, ← e1]
  exact relAfterWalls_horizontalGluingMap M l hb hb'

lemma relAfterWalls_horizontalNegFoldingMap_of_crossing (hg : g.IsAdmissible) (l : Bool) {p r r' s : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontal 1)
    (hr : r ∈ g.tubeStrip .horizontalDeck 1) (hs : s ∈ g.tubeStrip .horizontalDeck 1) (hf : g.HorizontalDeckFoldRel r s)
    (hr' : r' ∈ g.tubeStrip .horizontalNeg 1)
    (e : g.normalizedTubeChart .horizontal p = g.normalizedTubeChart .horizontalDeck r) (e' : g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) = g.normalizedTubeChart .horizontalNeg r') :
    g.RelAfterWalls ((.middle, l), g.normalizedTubeChart .horizontalDeck s) ((.middle, xor l true), g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap r')) := by
  have P := (Fact.out : MonopoleEquations.BubbleGluing.ParameterBoundsHold) g hg
  have S := (Fact.out : MonopoleEquations.BubbleGluing.TubeStripPropertiesHold) g hg
  have N := (Fact.out : MonopoleEquations.BubbleGluing.NeighborPropertiesHold) g hg
  have M := (Fact.out : MonopoleEquations.BubbleGluing.MiddleDomainPropertiesHold) g hg
  have JC := (Fact.out : MonopoleEquations.BubbleGluing.TubeChartsCompatibleAtCrossings) g hg
  obtain ⟨j, ej, e2, -⟩ := N.neighbor_of_normalizedTubeChart_eq .horizontalDeck .horizontal (by decide) r (mem_normalizedTubeDomain_of_mem_tubeStrip M hr) p (mem_normalizedTubeDomain_of_mem_tubeStrip M hp) e.symm
  have hj : j = 2 := by
    revert ej; fin_cases j <;> simp [neighbor]
  subst hj
  have e2 : g.scaledLogNorm p.1 = g.scaledLogNorm (localCoordAtOne r.2) + 1000 := e2
  have x1 : g.scaledLogNorm (localCoordAtOne r.2) < -999 := by linarith [hp.2.2.2.2.1]
  obtain ⟨xn, xs⟩ := ne_zero_and_norm_lt_of_scaledLogNorm_lt P x1
  have hsr : s = horizontalNegFoldingMap r :=
    ((Fact.out : MonopoleEquations.BubbleGluing.HorizontalDeckFoldRelProperties) g hg).2.2.2.2 r hr s hs hf (norm_sub_one_lt_of_norm_localCoordAtOne_lt xn xs)
  subst hsr
  obtain ⟨r0, hr0, e0, h1, h2⟩ := JC.2.1 p hp r (mem_normalizedTubeDomain_of_mem_tubeStrip M hr) e (by linarith [hr.2.2.2.2.1])
  have := S.injOn_normalizedTubeChart .horizontalNeg (mem_normalizedTubeDomain_of_mem_tubeStrip M hr') hr0 (e'.symm.trans e0)
  subst this
  have xr := localCoordAtOne_inv_conj hr.2.1
  have her : g.neighborOffset .horizontalDeck 2 (horizontalNegFoldingMap r).2 < 1 := by
    show g.scaledLogNorm (localCoordAtOne (conj r.2)⁻¹) + 1000 < 1
    rw [xr, scaledLogNorm_neg, scaledLogNorm_conj]
    linarith [hp.2.2.2.2.1]
  obtain ⟨pb, hb, eb⟩ := exists_mem_tubeStrip_neighbor_of_neighborOffset_lt N M (D := .horizontalDeck) 2 hs her (fun _ _ => rfl) (by decide)
  have hb : pb ∈ g.tubeStrip .horizontal 1 := hb
  have eb : g.normalizedTubeChart .horizontal pb = g.normalizedTubeChart .horizontalDeck (horizontalNegFoldingMap r) := eb
  have hb' := ((Fact.out : MonopoleEquations.BubbleGluing.GluingMapsAreStripGluingMaps) g hg).1.1.1 hb
  obtain ⟨r1, -, e1, f1, f2⟩ := JC.2.1 pb hb (horizontalNegFoldingMap r) (mem_normalizedTubeDomain_of_mem_tubeStrip M hs) eb
    (by linarith [hs.2.2.2.2.1])
  have hq : (g.expNegDepth : ℂ) ≠ 0 := by
    have : 0 < g.expNegDepth := Real.exp_pos _
    exact_mod_cast this.ne'
  have hcoord : localCoordAtOne r1.2 = g.expNegDepth ^ 2 / localCoordAtOne r.2 := by
    rw [f2]
    show -(g.expNegDepth : ℂ) ^ 2 / conj (localCoordAtOne (conj r.2)⁻¹) = _
    rw [xr]
    simp [map_neg, neg_div, div_neg]
  have hr1 : r1 = horizontalNegFoldingMap r' := by
    refine Prod.ext ?_ (eq_of_localCoordAtOne_eq ?_ ?_)
    · rw [f1]; simp [horizontalNegFoldingMap, h1]
    · rw [hcoord]; exact div_ne_zero (pow_ne_zero 2 hq) xn
    · rw [hcoord]
      show _ = localCoordAtOne (conj r'.2)⁻¹
      rw [localCoordAtOne_inv_conj hr'.2.1, h2]
      simp [map_div₀, map_neg, map_pow, Complex.conj_ofReal, neg_div]
  rw [← eb, ← hr1, ← e1]
  exact relAfterWalls_horizontalGluingMap M l hb hb'

end MonopoleEquations.FaceTubeGluing
