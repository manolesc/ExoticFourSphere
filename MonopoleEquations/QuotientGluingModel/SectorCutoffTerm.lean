import MonopoleEquations.QuotientGluingModel.SectorEndContinuity
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace SectorGluing
variable {g : GluingData}

lemma sectorEndNumerator_div_ne_zero (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {i : Fin 6} {u : ComplexTwoSpace} (h : InNormalizedTube g (sectorVerticalFace i) u)
    (h' : InNormalizedTube g (sectorOtherFace i) u) :
    sectorEndNumerator i (normalizedTubeInv g (sectorVerticalFace i) u).2 / sectorEndDenominator i (normalizedTubeInv g (sectorVerticalFace i) u).2 ≠ 0 := by
  have := (scaledLogNormRadius_eq_sectorCellRadius hS hN h h' (inSector_of_inNormalizedTube hS h h')).2.2
  have hc : ∀ z : ℂ, (starRingEnd ℂ) 2 - (starRingEnd ℂ) z = 0 ↔ 2 - z = 0 := fun z => by
    rw [← map_sub, map_eq_zero]
  generalize normalizedTubeInv g (sectorVerticalFace i) u = p at this ⊢
  fin_cases i <;> simp [GluingData.sectors, GluingData.fromNormalized, sectorVerticalFace, sectorEndNumerator, sectorEndDenominator, localCoordAtOne, transitionAtZero, transitionAtInfinity, hc] at this ⊢ <;> tauto

lemma continuousAt_sectorCellRadius (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) (hNr : g.FromNormalizedProperties) {i : Fin 6} {u0 : ComplexTwoSpace}
    (h : InNormalizedTube g (sectorVerticalFace i) u0) (h' : InNormalizedTube g (sectorOtherFace i) u0) : ContinuousAt (sectorCellRadius g i) u0 := by
  have hi := continuousAt_normalizedTubeInv hS h
  have ne1 : (normalizedTubeInv g (sectorVerticalFace i) u0).1 ≠ 0 := hNr.fst_ne_zero_of_mem_normalizedTubeDomain _ _ (normalizedTubeInv_mem_and_chart_eq h).1
  have h1 : ContinuousAt (fun u => g.scaledLogNorm (normalizedTubeInv g (sectorVerticalFace i) u).1) u0 :=
    ContinuousAt.comp (g := g.scaledLogNorm) (continuousAt_scaledLogNorm ne1) hi.fst
  have h2 : ContinuousAt (fun u => g.neighborOffset (sectorVerticalFace i) (sectorEnd i) (normalizedTubeInv g (sectorVerticalFace i) u).2) u0 := by
    simp_rw [neighborOffset_sectorEnd]
    have h3 : ContinuousAt (fun u => g.scaledLogNorm (sectorEndNumerator i (normalizedTubeInv g (sectorVerticalFace i) u).2 / sectorEndDenominator i (normalizedTubeInv g (sectorVerticalFace i) u).2)) u0 :=
      ContinuousAt.comp (g := fun w => g.scaledLogNorm (sectorEndNumerator i w / sectorEndDenominator i w)) (f := fun u => (normalizedTubeInv g (sectorVerticalFace i) u).2)
        (continuousAt_scaledLogNorm_sectorEnd_div i (sectorEndNumerator_div_ne_zero hS hN h h')) hi.snd
    exact h3.add continuousAt_const
  exact ContinuousAt.comp (g := fun r : ℝ × ℝ => ‖logCellCoords (sectorVerticalFace i) (sectorEnd i) r.1 r.2‖)
    (continuous_norm_logCellCoords i).continuousAt (h1.prodMk h2)

open Classical in
def sectorCutoffTerm (g : GluingData) (i : Fin 6) (u : ComplexTwoSpace) : ℝ :=
  if InNormalizedTube g (sectorVerticalFace i) u ∧ InNormalizedTube g (sectorOtherFace i) u then min 1 ((sectorCellRadius g i u - 35) / 5) else 1

lemma sectorCutoffTerm_le_one (i : Fin 6) (u : ComplexTwoSpace) : sectorCutoffTerm g i u ≤ 1 := by
  unfold sectorCutoffTerm; split_ifs
  · exact min_le_left _ _
  · exact le_rfl

lemma middleDomain_subset_setOfLogRadiusGe : g.middleDomain ⊆ g.setOfLogRadiusGe (-50) := fun u hu =>
  ⟨hu.1, fun D p hp e => by have := hu.2.1 D p hp e; linarith⟩

lemma continuousOn_sectorCutoffTerm (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) (hT : g.TopologicalProperties) (hP : g.CutoffProfileProperties) (hNr : g.FromNormalizedProperties)
    (i : Fin 6) : ContinuousOn (sectorCutoffTerm g i) g.middleDomain := by
  intro u0 hu0
  by_cases hs : InNormalizedTube g (sectorVerticalFace i) u0 ∧ InNormalizedTube g (sectorOtherFace i) u0
  · have hopen : IsOpen {u | InNormalizedTube g (sectorVerticalFace i) u ∧ InNormalizedTube g (sectorOtherFace i) u} :=
      (isOpen_inNormalizedTube hS _).inter (isOpen_inNormalizedTube hS _)
    have heq : (fun u => min 1 ((sectorCellRadius g i u - 35) / 5)) =ᶠ[𝓝 u0] sectorCutoffTerm g i := by
      filter_upwards [hopen.mem_nhds hs] with u hu
      unfold sectorCutoffTerm; rw [if_pos hu]
    have hc : ContinuousAt (fun u => min 1 ((sectorCellRadius g i u - 35) / 5)) u0 :=
      continuousAt_const.min (((continuousAt_sectorCellRadius hS hN hNr hs.1 hs.2).sub continuousAt_const).div_const _)
    exact (hc.congr heq).continuousWithinAt
  · have h1 : sectorCutoffTerm g i u0 = 1 := by unfold sectorCutoffTerm; rw [if_neg hs]
    rw [ContinuousWithinAt, h1]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun u =>
      (sectorCutoffTerm_le_one i u).trans_lt ha⟩
    by_contra hc
    rw [Filter.not_eventually, frequently_nhdsWithin_iff] at hc
    have ht : 35 + 5 * a < 40 := by linarith
    set t := 35 + 5 * a
    set A := {u | u ∈ g.middleDomain ∧ InNormalizedTube g (sectorVerticalFace i) u ∧ InNormalizedTube g (sectorOtherFace i) u ∧ sectorCellRadius g i u ≤ t}
    have hcl : u0 ∈ closure A := by
      rw [mem_closure_iff_frequently]
      refine hc.mono fun u ⟨hu, hm⟩ => ?_
      by_cases hs' : InNormalizedTube g (sectorVerticalFace i) u ∧ InNormalizedTube g (sectorOtherFace i) u
      · refine ⟨hm, hs'.1, hs'.2, ?_⟩
        unfold sectorCutoffTerm at hu; rw [if_pos hs', not_lt] at hu
        rcases min_le_iff.mp hu with h | h
        · linarith
        · rw [div_le_iff₀ (by norm_num)] at h; linarith
      · exfalso; unfold sectorCutoffTerm at hu; rw [if_neg hs'] at hu; exact hu ha
    have hbd : ∀ u ∈ A, g.scaledLogNorm (normalizedTubeInv g (sectorVerticalFace i) u).1 ≤ 5 / 4 * t ∧
        g.neighborOffset (sectorVerticalFace i) (sectorEnd i) (normalizedTubeInv g (sectorVerticalFace i) u).2 ≤ 2 * t + 4 := fun u hu =>
      le_of_norm_logCellCoords_le i (hu.1.2.1 _ _ (normalizedTubeInv_mem_and_chart_eq hu.2.1).1 (normalizedTubeInv_mem_and_chart_eq hu.2.1).2) hu.2.2.2
    have hA : A ⊆ g.setOfLogRadiusGe (-50) := fun u hu => middleDomain_subset_setOfLogRadiusGe hu.1
    have hr : g.truncLogRadius (sectorVerticalFace i) 50 u0 ≤ 5 / 4 * t :=
      ContinuousWithinAt.closure_le hcl (((hT.continuousOn_truncLogRadius (sectorVerticalFace i) 50 le_rfl) u0 (middleDomain_subset_setOfLogRadiusGe hu0)).mono hA)
        continuousWithinAt_const (fun u hu => by
          have e := hS.truncLogRadius_normalizedTubeChart (sectorVerticalFace i) 50 _ (normalizedTubeInv_mem_and_chart_eq hu.2.1).1
          rw [(normalizedTubeInv_mem_and_chart_eq hu.2.1).2] at e
          rw [e]; exact (min_le_left _ _).trans (hbd u hu).1)
    have hT0 : InNormalizedTube g (sectorVerticalFace i) u0 := by
      by_contra h
      rw [hS.truncLogRadius_of_not_mem_tube _ 50 u0 (fun h' => h ((inNormalizedTube_iff_mem_tube hS).mpr h'))] at hr
      linarith
    obtain ⟨hp0, e0⟩ := normalizedTubeInv_mem_and_chart_eq hT0
    have hw : (normalizedTubeInv g (sectorVerticalFace i) u0).2 ∈ closure ((fun u => (normalizedTubeInv g (sectorVerticalFace i) u).2) '' A) :=
      mem_closure_image (continuousAt_normalizedTubeInv hS hT0).snd hcl
    have hlr : g.scaledLogNorm (sectorEndNumerator i (normalizedTubeInv g (sectorVerticalFace i) u0).2 / sectorEndDenominator i (normalizedTubeInv g (sectorVerticalFace i) u0).2) ≤ -570 := by
      refine scaledLogNorm_div_le_of_mem_closure (heightUnit_pos hP) (continuous_sectorEndNumerator i) (continuous_sectorEndDenominator i) (by norm_num) ?_ hw
        (sectorEndNumerator_ne_zero i hp0.1 hp0.2.1)
      rintro _ ⟨u, hu, rfl⟩
      have := (hbd u hu).2
      rw [neighborOffset_sectorEnd] at this
      linarith
    have her : g.neighborOffset (sectorVerticalFace i) (sectorEnd i) (normalizedTubeInv g (sectorVerticalFace i) u0).2 < 100 := by rw [neighborOffset_sectorEnd]; linarith
    obtain ⟨p', hp', e'⟩ := hN.exists_normalizedTubeChart_neighbor_eq (sectorVerticalFace i) (sectorEnd i) _ hp0 her
    rw [neighbor_sectorEnd i] at hp' e'
    rw [e0] at e'
    exact hs ⟨hT0, p', hp', e'⟩

end SectorGluing
end MonopoleEquations.BubbleGluing
