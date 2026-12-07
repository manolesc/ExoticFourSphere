import MonopoleEquations.QuotientGluingModel.FibrePushAndNeckRegions
import Mathlib.Analysis.Convex.Contractible
open scoped Topology
open Set Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorBoxDecomposition

def sectorVerticalFace : Fin 6 → TubeFace := ![.verticalInv, .vertical, .verticalInv, .vertical, .verticalDeck, .verticalInvDeck]
def sectorOtherFace : Fin 6 → TubeFace := ![.verticalInvDeck, .horizontalNegDeck, .horizontal, .verticalDeck, .horizontalNeg, .horizontalNeg]
def sectorEndIndex : Fin 6 → Fin 3 := ![2, 0, 0, 2, 0, 1]
def sectorEndTransition : Fin 6 → ℂ → ℂ := ![localCoordAtOne, transitionAtZero, transitionAtZero, localCoordAtOne, transitionAtZero, transitionAtInfinity]

lemma sectors_chartFace_and_adjacentFace (g : GluingData) (i : Fin 6) : (g.sectors i).chartFace = sectorVerticalFace i ∧ (g.sectors i).adjacentFace = sectorOtherFace i := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

lemma neighbor_sectorEndIndex : ∀ i, neighbor (sectorVerticalFace i) (sectorEndIndex i) = sectorOtherFace i := by decide
lemma eq_sectorEndIndex_of_neighbor_eq : ∀ i j, neighbor (sectorVerticalFace i) j = sectorOtherFace i → j = sectorEndIndex i := by decide
lemma sectorVerticalFace_ne_sectorOtherFace : ∀ i, sectorVerticalFace i ≠ sectorOtherFace i := by decide
lemma eq_of_sectorFaces_overlap : ∀ i i' : Fin 6, (sectorVerticalFace i = sectorVerticalFace i' ∨ sectorOtherFace i = sectorVerticalFace i') →
    (sectorVerticalFace i = sectorOtherFace i' ∨ sectorOtherFace i = sectorOtherFace i') → i = i' := by decide

lemma neighborOffset_sectorEndIndex_eq (g : GluingData) (i : Fin 6) (w : ℂ) : g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) w = g.scaledLogNorm (sectorEndTransition i w) + 2000 / 3 := by
  fin_cases i <;> rfl

lemma bounds_of_neighborLogRadius_pos_of_norm_logCellCoords_lt (i : Fin 6) {ρ e : ℝ} (h0 : 0 < ρ) (h1 : 0 < neighborLogRadius (sectorVerticalFace i) (sectorEndIndex i) ρ e)
    (h2 : ‖logCellCoords (sectorVerticalFace i) (sectorEndIndex i) ρ e‖ < 38) : ρ < 50 ∧ -40 < e ∧ e < 79 := by
  fin_cases i <;> simp [sectorVerticalFace, sectorEndIndex, neighborLogRadius, logCellCoords, Prod.norm_def, abs_lt] at h1 h2 ⊢ <;>
    obtain ⟨⟨a, b⟩, c, d⟩ := h2 <;> refine ⟨by linarith, by linarith, by linarith⟩

lemma neighborLogRadius_pos_of_le (i : Fin 6) (j : Fin 3) {ρ e : ℝ} (h0 : 0 < ρ) (h1 : 100 ≤ e) :
    0 < neighborLogRadius (sectorVerticalFace i) j ρ e := by
  fin_cases i <;> fin_cases j <;> simp [sectorVerticalFace, neighborLogRadius] <;> linarith

lemma continuous_neighborLogRadius (i : Fin 6) : Continuous (fun z : ℝ × ℝ => neighborLogRadius (sectorVerticalFace i) (sectorEndIndex i) z.1 z.2) := by
  fin_cases i <;> simp [sectorVerticalFace, sectorEndIndex, neighborLogRadius] <;> fun_prop

lemma continuous_logCellCoords (i : Fin 6) : Continuous (fun z : ℝ × ℝ => logCellCoords (sectorVerticalFace i) (sectorEndIndex i) z.1 z.2) := by
  fin_cases i <;> simp [sectorVerticalFace, sectorEndIndex, logCellCoords] <;> (try refine ⟨?_, ?_⟩) <;> fun_prop

lemma isLinearMap_neighborLogRadius (i : Fin 6) : IsLinearMap ℝ (fun z : ℝ × ℝ => neighborLogRadius (sectorVerticalFace i) (sectorEndIndex i) z.1 z.2) := by
  fin_cases i <;> constructor <;> intros <;> simp [sectorVerticalFace, sectorEndIndex, neighborLogRadius] <;> ring

lemma isLinearMap_logCellCoords (i : Fin 6) : IsLinearMap ℝ (fun z : ℝ × ℝ => logCellCoords (sectorVerticalFace i) (sectorEndIndex i) z.1 z.2) := by
  fin_cases i <;> constructor <;> intros <;> simp [sectorVerticalFace, sectorEndIndex, logCellCoords] <;> (try refine ⟨?_, ?_⟩) <;> ring

lemma scaledLogNorm_zero (g : GluingData) : g.scaledLogNorm 0 = 0 := by simp [GluingData.scaledLogNorm, logNorm]

lemma continuousAt_scaledLogNorm (g : GluingData) {z : ℂ} (hz : z ≠ 0) : ContinuousAt g.scaledLogNorm z := by
  show ContinuousAt (fun z : ℂ => Real.log ‖z‖ / g.heightUnit) z
  exact ((Real.continuousAt_log (norm_ne_zero_iff.2 hz)).comp continuous_norm.continuousAt).div_const _

lemma continuousAt_localCoordAtOne (w : ℂ) (h : localCoordAtOne w ≠ 0) : ContinuousAt localCoordAtOne w := by
  have h2 : w + 1 ≠ 0 := fun e => h (by simp [localCoordAtOne, e])
  unfold localCoordAtOne; exact ContinuousAt.div (by fun_prop) (by fun_prop) h2
lemma continuousAt_transitionAtZero (w : ℂ) (h : transitionAtZero w ≠ 0) : ContinuousAt transitionAtZero w := by
  have h2 : 2 - w ≠ 0 := fun e => h (by simp [transitionAtZero, e])
  unfold transitionAtZero; exact ContinuousAt.div (by fun_prop) (by fun_prop) h2
lemma continuousAt_transitionAtInfinity (w : ℂ) (h : transitionAtInfinity w ≠ 0) : ContinuousAt transitionAtInfinity w := by
  have h2 : 2 * w - 1 ≠ 0 := fun e => h (by simp [transitionAtInfinity, e])
  unfold transitionAtInfinity; exact ContinuousAt.div (by fun_prop) (by fun_prop) h2

lemma sectorEndTransition_eq_or_eq_or_eq (i : Fin 6) : sectorEndTransition i = localCoordAtOne ∨ sectorEndTransition i = transitionAtZero ∨ sectorEndTransition i = transitionAtInfinity := by
  fin_cases i <;> simp [sectorEndTransition]

lemma continuousAt_sectorEndTransition (i : Fin 6) (w : ℂ) (h : sectorEndTransition i w ≠ 0) : ContinuousAt (sectorEndTransition i) w := by
  rcases sectorEndTransition_eq_or_eq_or_eq i with e | e | e <;> rw [e] at h ⊢
  · exact continuousAt_localCoordAtOne w h
  · exact continuousAt_transitionAtZero w h
  · exact continuousAt_transitionAtInfinity w h

lemma continuousAt_neighborOffset (g : GluingData) (i : Fin 6) (w : ℂ) (h : g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) w < 100) :
    ContinuousAt (fun w => g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) w) w := by
  have hf : (fun w => g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) w) = fun w => g.scaledLogNorm (sectorEndTransition i w) + 2000 / 3 :=
    funext (neighborOffset_sectorEndIndex_eq g i)
  rw [neighborOffset_sectorEndIndex_eq] at h
  have h0 : sectorEndTransition i w ≠ 0 := by
    intro e; rw [e, scaledLogNorm_zero] at h; norm_num at h
  rw [hf]
  exact ((continuousAt_scaledLogNorm g h0).comp (continuousAt_sectorEndTransition i w h0)).add continuousAt_const

def sectorBox (g : GluingData) (i : Fin 6) : Set ComplexTwoSpace :=
  {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ 0 < g.scaledLogNorm p.1 ∧
    0 < neighborLogRadius (sectorVerticalFace i) (sectorEndIndex i) (g.scaledLogNorm p.1) (g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) p.2) ∧
    ‖logCellCoords (sectorVerticalFace i) (sectorEndIndex i) (g.scaledLogNorm p.1) (g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) p.2)‖ < 38}
def cellClosedDisc (g : GluingData) (i : Fin 6) : Set ComplexTwoSpace :=
  {p ∈ sectorBox g i | ‖logCellCoords (sectorVerticalFace i) (sectorEndIndex i) (g.scaledLogNorm p.1) (g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) p.2)‖ ≤ 35}

lemma isOpen_sectorBox (g : GluingData) (i : Fin 6) : IsOpen (sectorBox g i) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨h1, h2, h3, h4, h5, h6⟩
  have hb := bounds_of_neighborLogRadius_pos_of_norm_logCellCoords_lt i h4 h5 h6
  have cE : ContinuousAt (fun q : ComplexTwoSpace => g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) q.2) p :=
    (continuousAt_neighborOffset g i p.2 (by linarith)).comp continuous_snd.continuousAt
  have cL : ContinuousAt (fun q : ComplexTwoSpace => g.scaledLogNorm q.1) p := (continuousAt_scaledLogNorm g h1).comp continuous_fst.continuousAt
  have cP : ContinuousAt (fun q : ComplexTwoSpace => ((g.scaledLogNorm q.1, g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) q.2) : ℝ × ℝ)) p :=
    cL.prodMk cE
  have cN : ContinuousAt (fun q : ComplexTwoSpace => neighborLogRadius (sectorVerticalFace i) (sectorEndIndex i) (g.scaledLogNorm q.1) (g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) q.2)) p :=
    (continuous_neighborLogRadius i).continuousAt.comp cP
  have cK : ContinuousAt (fun q : ComplexTwoSpace => ‖logCellCoords (sectorVerticalFace i) (sectorEndIndex i) (g.scaledLogNorm q.1) (g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) q.2)‖) p :=
    continuous_norm.continuousAt.comp ((continuous_logCellCoords i).continuousAt.comp cP)
  filter_upwards [continuous_fst.continuousAt.eventually_ne h1,
    continuous_snd.continuousAt.eventually_ne h2, continuous_snd.continuousAt.eventually_ne h3,
    cL.eventually (Ioi_mem_nhds h4), cN.eventually (Ioi_mem_nhds h5),
    cK.eventually (Iio_mem_nhds h6)] with q a b c d e f
  exact ⟨a, b, c, d, e, f⟩

lemma mem_sectorBox_congr_of_norm_eq (g : GluingData) (i : Fin 6) {p q : ComplexTwoSpace} (hp : p.1 ≠ 0) (hq : q.1 ≠ 0) (e : ‖q.1‖ = ‖p.1‖)
    (e2 : q.2 = p.2) : (q ∈ sectorBox g i ↔ p ∈ sectorBox g i) ∧ (q ∈ cellClosedDisc g i ↔ p ∈ cellClosedDisc g i) := by
  have hl : g.scaledLogNorm q.1 = g.scaledLogNorm p.1 := by simp [GluingData.scaledLogNorm, logNorm, e]
  simp only [cellClosedDisc, sectorBox, mem_ofPred_eq, hl, e2]
  exact ⟨by simp [hp, hq], by simp [hp, hq]⟩

lemma isRotationInvariant_of_forall_norm_eq {S : Set ComplexTwoSpace} (h0 : ∀ p ∈ S, p.1 ≠ 0)
    (h : ∀ p ∈ S, ∀ q : ComplexTwoSpace, q.1 ≠ 0 → ‖q.1‖ = ‖p.1‖ → q.2 = p.2 → q ∈ S) : IsRotationInvariant S := by
  intro p hp
  refine ⟨h0 p hp, fun u => h p hp _ ?_ ?_ rfl⟩
  · exact mul_ne_zero (Circle.coe_ne_zero u) (h0 p hp)
  · simp [norm_mul, Circle.norm_coe]

lemma isRotationInvariant_sectorBox (g : GluingData) (i : Fin 6) : IsRotationInvariant (sectorBox g i) ∧ IsRotationInvariant (sectorBox g i \ cellClosedDisc g i) := by
  constructor
  · exact isRotationInvariant_of_forall_norm_eq (fun p hp => hp.1)
      (fun p hp q hq e e2 => (mem_sectorBox_congr_of_norm_eq g i hp.1 hq e e2).1.2 hp)
  · exact isRotationInvariant_of_forall_norm_eq (fun p hp => hp.1.1)
      (fun p hp q hq e e2 => ⟨(mem_sectorBox_congr_of_norm_eq g i hp.1.1 hq e e2).1.2 hp.1,
        fun hz => hp.2 ((mem_sectorBox_congr_of_norm_eq g i hp.1.1 hq e e2).2.1 hz)⟩)

lemma continuousAt_normalizedTubeChart {g : GluingData} (hS : g.NormalizedTubeChartProperties) (D : TubeFace) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) :
    ContinuousAt (g.normalizedTubeChart D) p := by
  obtain ⟨Φ, h1, h2⟩ := hS.isSmoothLocalDiffeomorphAt_normalizedTubeChart D p hp
  have c : ContinuousAt Φ.toOpenPartialHomeomorph p := Φ.toOpenPartialHomeomorph.continuousAt h1
  refine c.congr ?_
  filter_upwards [Φ.open_source.mem_nhds h1] with x hx
  exact (h2 hx).symm

lemma isOpenEmbedding_normalizedTubeChart {g : GluingData} (hS : g.NormalizedTubeChartProperties) (D : TubeFace) {S : Set ComplexTwoSpace} (hSo : IsOpen S)
    (hs : S ⊆ g.normalizedTubeDomain D) : Topology.IsOpenEmbedding (fun p : ↥S => g.normalizedTubeChart D p.1) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_iff_continuousAt.2 fun p =>
      (continuousAt_normalizedTubeChart hS D (hs p.2)).comp continuous_subtype_val.continuousAt
  · intro a b e; exact Subtype.ext (hS.injOn_normalizedTubeChart D (hs a.2) (hs b.2) e)
  · intro U hU
    have : (fun p : ↥S => g.normalizedTubeChart D p.1) '' U = g.normalizedTubeChart D '' (Subtype.val '' U) := by
      rw [image_image]
    rw [this]
    exact hS.isOpen_image_normalizedTubeChart D _ (hSo.isOpenMap_subtype_val U hU) (fun x ⟨y, _, e⟩ => e ▸ hs y.2)

lemma mem_normalizedTubeDomain_and_bounds_of_mem_sectorBox {g : GluingData} (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {i : Fin 6} {p : ComplexTwoSpace} (hp : p ∈ sectorBox g i) :
    p ∈ g.normalizedTubeDomain (sectorVerticalFace i) ∧ (∀ j, j ≠ sectorEndIndex i → 100 ≤ g.neighborOffset (sectorVerticalFace i) j p.2) ∧
      g.scaledLogNorm p.1 < 50 ∧ -40 < g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) p.2 ∧ g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) p.2 < 79 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have hb := bounds_of_neighborLogRadius_pos_of_norm_logCellCoords_lt i h4 h5 h6
  have far : ∀ j, j ≠ sectorEndIndex i → 100 ≤ g.neighborOffset (sectorVerticalFace i) j p.2 := by
    intro j hj
    by_contra hc; push Not at hc
    exact hj (hS.eq_of_neighborOffset_lt (sectorVerticalFace i) (sectorEndIndex i) j p.2 h2 h3 (by linarith) hc).symm
  refine ⟨hN.mem_normalizedTubeDomain_of_bounds (sectorVerticalFace i) p h1 h2 h3 (abs_lt.2 ⟨by linarith, hb.1⟩) (fun j => ?_), far, hb⟩
  by_cases hj : j = sectorEndIndex i
  · subst hj; linarith
  · linarith [far j hj]

end MonopoleEquations.SectorBoxDecomposition
