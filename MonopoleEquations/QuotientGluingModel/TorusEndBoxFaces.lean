import MonopoleEquations.QuotientGluingModel.InvolutiveStripFold
import MonopoleEquations.QuotientGluingModel.FibrePushAndNeckRegions
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TorusEndBoxes
open MonopoleEquations.BubbleGluing
variable {g : GluingData}

def boxFace : Bool → TubeFace
  | false => .verticalDeck
  | true => .horizontalDeck
def boxIndex : Bool → Fin 3
  | false => 1
  | true => 2

lemma neighbor_boxFace_boxIndex (i : Bool) : neighbor (boxFace i) (boxIndex i) = .horizontal := by cases i <;> rfl
lemma isTorusEnd_boxFace_boxIndex (i : Bool) : isTorusEnd (boxFace i) (boxIndex i) = true := by cases i <;> rfl
lemma isFoldGluingFace_boxFace (i : Bool) : IsFoldGluingFace (boxFace i) := by cases i <;> simp [boxFace, IsFoldGluingFace]
lemma neighborLogRadius_boxFace_boxIndex (i : Bool) (ρ e : ℝ) : neighborLogRadius (boxFace i) (boxIndex i) ρ e = e := by
  cases i <;> simp [boxFace, boxIndex, neighborLogRadius]
lemma boxFace_ne_horizontal (i : Bool) : boxFace i ≠ .horizontal := by cases i <;> decide

def IsBoxPoint (g : GluingData) (u : ComplexTwoSpace) : Prop :=
  u ∈ g.middleDomain ∧ (∃ q ∈ g.tubeStrip .horizontal 1, g.normalizedTubeChart .horizontal q = u) ∧ (∀ q ∈ g.normalizedTubeDomain .horizontalNegDeck, g.normalizedTubeChart .horizontalNegDeck q ≠ u) ∧
  (∀ q ∈ g.normalizedTubeDomain .verticalInvDeck, g.normalizedTubeChart .verticalInvDeck q = u → 1 ≤ g.scaledLogNorm q.1) ∧
  (∀ q ∈ g.normalizedTubeDomain .vertical, g.normalizedTubeChart .vertical q = u → 1 ≤ g.scaledLogNorm q.1)

lemma neighborOffset_of_mem_torusEndNeighborhood {i : Bool} {p : ComplexTwoSpace} (hp : p ∈ g.torusEndNeighborhood (boxFace i) (boxIndex i)) :
    |g.neighborOffset (boxFace i) (boxIndex i) p.2| < 1 := by
  have := hp.2.2; rwa [neighborLogRadius_boxFace_boxIndex] at this

lemma neighborOffset_ge_of_ne_boxIndex (hS : g.NormalizedTubeChartProperties) {i : Bool} {j' : Fin 3} {p : ComplexTwoSpace}
    (hsub : g.torusEndNeighborhood (boxFace i) (boxIndex i) ⊆ g.tubeStrip (boxFace i) 1) (hp : p ∈ g.torusEndNeighborhood (boxFace i) (boxIndex i))
    (hj : j' ≠ boxIndex i) : 100 ≤ g.neighborOffset (boxFace i) j' p.2 := by
  by_contra h
  rw [not_le] at h
  have hs := hsub hp
  exact hj (hS.eq_of_neighborOffset_lt (boxFace i) j' (boxIndex i) p.2 hs.2.1 hs.2.2.1 h
    (by linarith [(abs_lt.mp (neighborOffset_of_mem_torusEndNeighborhood hp)).2]))

lemma isBoxPoint_normalizedTubeChart (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (i : Bool)
    (hsub : g.torusEndNeighborhood (boxFace i) (boxIndex i) ⊆ g.tubeStrip (boxFace i) 1) {p : ComplexTwoSpace} (hp : p ∈ g.torusEndNeighborhood (boxFace i) (boxIndex i)) :
    IsBoxPoint g (g.normalizedTubeChart (boxFace i) p) := by
  have hs := hsub hp
  have hd : p ∈ g.normalizedTubeDomain (boxFace i) := hp.1
  have hMt := (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hs).2
  have hl := abs_lt.mp hp.2.1
  have he := abs_lt.mp (neighborOffset_of_mem_torusEndNeighborhood hp)
  refine ⟨hMt, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, hqe⟩ := hN.exists_normalizedTubeChart_neighbor_eq (boxFace i) (boxIndex i) p hd (by linarith)
    rw [neighbor_boxFace_boxIndex] at hq hqe
    obtain ⟨j, hj, hlj, -⟩ := hN.neighbor_of_normalizedTubeChart_eq (boxFace i) .horizontal (boxFace_ne_horizontal i) p hd q hq hqe.symm
    have : j = boxIndex i := neighbor_injective _ _ _ (hj.symm.trans (neighbor_boxFace_boxIndex i).symm)
    subst this
    rw [neighborLogRadius_boxFace_boxIndex] at hlj
    exact ⟨q, mem_tubeStrip_of_scaledLogNorm_lt_one hM hq (by rw [hqe]; exact hMt) (by linarith), hqe⟩
  · intro q hq hqe
    cases i
    · exact false_of_normalizedTubeChart_eq_of_not_neighbor hN (D := .verticalDeck) (D' := .horizontalNegDeck) (by decide) (by decide) hd hq hqe.symm
    · exact false_of_normalizedTubeChart_eq_of_not_neighbor hN (D := .horizontalDeck) (D' := .horizontalNegDeck) (by decide) (by decide) hd hq hqe.symm
  · intro q hq hqe
    cases i
    · exact (false_of_normalizedTubeChart_eq_of_not_neighbor hN (D := .verticalDeck) (D' := .verticalInvDeck) (by decide) (by decide) hd hq hqe.symm).elim
    · obtain ⟨j, hj, hlj, -⟩ := hN.neighbor_of_normalizedTubeChart_eq .horizontalDeck .verticalInvDeck (by decide) p hd q hq hqe.symm
      have : j = 1 := neighbor_injective .horizontalDeck j 1 (hj.symm.trans rfl)
      subst this
      have hoffset : 100 ≤ g.neighborOffset .horizontalDeck 1 p.2 := neighborOffset_ge_of_ne_boxIndex hS (i := true) (j' := 1) hsub hp (by decide)
      rw [hlj]; simp only [neighborLogRadius]; linarith
  · intro q hq hqe
    cases i
    · obtain ⟨j, hj, hlj, -⟩ := hN.neighbor_of_normalizedTubeChart_eq .verticalDeck .vertical (by decide) p hd q hq hqe.symm
      have : j = 2 := neighbor_injective .verticalDeck j 2 (hj.symm.trans rfl)
      subst this
      have hoffset : 100 ≤ g.neighborOffset .verticalDeck 2 p.2 := neighborOffset_ge_of_ne_boxIndex hS (i := false) (j' := 2) hsub hp (by decide)
      rw [hlj]; simp [neighborLogRadius]; linarith
    · obtain ⟨j, hj, hlj, -⟩ := hN.neighbor_of_normalizedTubeChart_eq .horizontalDeck .vertical (by decide) p hd q hq hqe.symm
      have : j = 0 := neighbor_injective .horizontalDeck j 0 (hj.symm.trans rfl)
      subst this
      have hoffset : 100 ≤ g.neighborOffset .horizontalDeck 0 p.2 := neighborOffset_ge_of_ne_boxIndex hS (i := true) (j' := 0) hsub hp (by decide)
      rw [hlj]; simp only [neighborLogRadius]; linarith

lemma scaledLogNorm_verticalGluingMap (p : ComplexTwoSpace) : g.scaledLogNorm (verticalGluingMap p).1 = -g.scaledLogNorm p.1 := by
  simp [GluingData.scaledLogNorm, logNorm, verticalGluingMap, neg_div]

lemma exists_horizontalNegDeck_of_pairGluingSymm {c d : LabeledPiece × ComplexTwoSpace} (hc : IsBoxPoint g c.2) (h : g.PairGluingSymm c d) :
    d.1.2 = !c.1.2 ∧ ∃ q' ∈ g.normalizedTubeDomain .horizontalNegDeck, g.normalizedTubeChart .horizontalNegDeck q' = d.2 := by
  rcases h with (h | h) | (h | h)
  · obtain ⟨-, -, hl, -, -, p, hp, p', hp', e1, e2, -, -⟩ := h
    exact ⟨by rw [hl]; cases c.1.2 <;> rfl, p', hp', e2⟩
  · obtain ⟨-, -, -, -, -, p, hp, p', hp', e1, e2, hl, -⟩ := h
    have := hc.2.2.2.1 p hp e1; linarith
  · obtain ⟨-, -, -, -, -, p, hp, p', hp', e1, e2, -, -⟩ := h
    exact (hc.2.2.1 p' hp' e2).elim
  · obtain ⟨-, -, -, hdM, -, p, hp, p', hp', e1, e2, -, hW⟩ := h
    have h0 := hdM.2.1 .verticalInvDeck p hp e1
    have := hc.2.2.2.2 p' hp' e2
    rw [hW, scaledLogNorm_verticalGluingMap] at this; linarith

lemma exists_foldFace_of_foldGluing (hM : g.MiddleDomainProperties) (hG : ∀ D W, IsTubeFold g D W → IsInvolutiveStripFold g D W) {a b : LabeledPiece × ComplexTwoSpace}
    (h : g.FoldGluing a b) :
    b.1.2 = !a.1.2 ∧ ∃ D, IsFoldGluingFace D ∧
      ∃ x ∈ g.tubeStrip D 1, ∃ x' ∈ g.tubeStrip D 1, g.normalizedTubeChart D x = a.2 ∧ g.normalizedTubeChart D x' = b.2 := by
  obtain ⟨D, W, hF, hGl⟩ := foldGluing_iff.mp h
  obtain ⟨x, hx, x', hx', e1, e2, -⟩ := exists_mem_tubeStrip_of_tubeGluing hM (hG D W hF) hGl
  exact ⟨by rw [hGl.2.2.1]; cases a.1.2 <;> rfl, D, isFoldGluingFace_of_isTubeFold hF, x, hx, x', hx', e1, e2⟩

lemma eq_of_relAfterFolds_of_isBoxPoint (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hC : g.RelClassDescription)
    (hG : ∀ D W, IsTubeFold g D W → IsInvolutiveStripFold g D W) {a b : LabeledPiece × ComplexTwoSpace}
    (ha : a.1.2 = true) (hb : b.1.2 = true) (hpa : IsBoxPoint g a.2) (hpb : IsBoxPoint g b.2)
    (h : g.RelAfterFolds a b) : a = b := by
  rcases h with h | ⟨a', b', h1, h2, h3⟩
  · rcases (hC.relAfterWalls_iff a b).mp h with ⟨-, e⟩ | h
    · exact e
    · have := (exists_horizontalNegDeck_of_pairGluingSymm hpa h).1; rw [ha, hb] at this; simp at this
  · obtain ⟨hlab, D, hD, x, hx, x', hx', ex, ex'⟩ := exists_foldFace_of_foldGluing hM hG h2
    rcases (hC.relAfterWalls_iff a a').mp h1 with ⟨-, rfl⟩ | g1 <;>
      rcases (hC.relAfterWalls_iff b' b).mp h3 with ⟨-, rfl⟩ | g3
    · rw [ha, hb] at hlab; simp at hlab
    · obtain ⟨q, hq, hqe⟩ := hpa.2.1
      obtain ⟨-, q'', hq'', hqe''⟩ := exists_horizontalNegDeck_of_pairGluingSymm hpb (Or.symm g3)
      exact (false_of_foldStrip_meets_horizontal_and_negDeck hN hD (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hx).1 (scaledLogNorm_lt_one_of_mem_tubeStrip hx) hq (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hq).1
        (ex.trans hqe.symm) (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hx').1 hq'' (ex'.trans hqe''.symm)).elim
    · obtain ⟨q, hq, hqe⟩ := hpb.2.1
      obtain ⟨-, q', hq', hqe'⟩ := exists_horizontalNegDeck_of_pairGluingSymm hpa g1
      exact (false_of_foldStrip_meets_horizontal_and_negDeck hN hD (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hx').1 (scaledLogNorm_lt_one_of_mem_tubeStrip hx') hq (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hq).1
        (ex'.trans hqe.symm) (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hx).1 hq' (ex.trans hqe'.symm)).elim
    · have l1 := (exists_horizontalNegDeck_of_pairGluingSymm hpa g1).1
      have l3 := (exists_horizontalNegDeck_of_pairGluingSymm hpb (Or.symm g3)).1
      rw [l1, l3, ha, hb] at hlab; simp at hlab

end MonopoleEquations.TorusEndBoxes
