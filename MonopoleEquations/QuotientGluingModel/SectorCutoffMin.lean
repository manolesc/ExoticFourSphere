import MonopoleEquations.QuotientGluingModel.SectorCutoffTerm
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace SectorGluing
variable {g : GluingData}

lemma continuousOn_min {f f' : ComplexTwoSpace → ℝ} {s : Set ComplexTwoSpace} (hf : ContinuousOn f s) (hg : ContinuousOn f' s) :
    ContinuousOn (fun u => min (f u) (f' u)) s :=
  continuous_min.comp_continuousOn (hf.prodMk hg)

def sectorCutoffMin (g : GluingData) (u : ComplexTwoSpace) : ℝ :=
  min (min (min (sectorCutoffTerm g 0 u) (sectorCutoffTerm g 1 u)) (min (sectorCutoffTerm g 2 u) (sectorCutoffTerm g 3 u)))
    (min (sectorCutoffTerm g 4 u) (sectorCutoffTerm g 5 u))

lemma continuousOn_sectorCutoffMin (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) (hT : g.TopologicalProperties) (hP : g.CutoffProfileProperties) (hNr : g.FromNormalizedProperties) :
    ContinuousOn (sectorCutoffMin g) g.middleDomain := by
  unfold sectorCutoffMin
  have := continuousOn_sectorCutoffTerm hS hN hT hP hNr
  exact continuousOn_min (continuousOn_min (continuousOn_min (this 0) (this 1)) (continuousOn_min (this 2) (this 3))) (continuousOn_min (this 4) (this 5))

lemma sectorCutoffMin_eq_of_forall_le {u : ComplexTwoSpace} {v : ℝ} {i : Fin 6} (hi : sectorCutoffTerm g i u = v) (hall : ∀ j, v ≤ sectorCutoffTerm g j u) :
    sectorCutoffMin g u = v := by
  apply le_antisymm
  · rw [← hi]; unfold sectorCutoffMin
    fin_cases i <;> simp
  · unfold sectorCutoffMin
    simp only [le_min_iff]
    exact ⟨⟨⟨hall 0, hall 1⟩, ⟨hall 2, hall 3⟩⟩, ⟨hall 4, hall 5⟩⟩

lemma scaledLogNormRadius_eq_of_inSector (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {i i' : Fin 6} {u κ κ' : ComplexTwoSpace} (h : g.InSector i u κ)
    (h' : g.InSector i' u κ') : g.scaledLogNormRadius κ = g.scaledLogNormRadius κ' := by
  have tb := inNormalizedTube_of_inSector hS h
  exact (scaledLogNormRadius_eq_sectorCellRadius hS hN tb.1 tb.2 h).1.trans (scaledLogNormRadius_eq_sectorCellRadius hS hN tb.1 tb.2 h').1.symm

lemma sectorCutoff_eq_of_inSector (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {a : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 = .middle) {i : Fin 6} {κ : ComplexTwoSpace}
    (h : g.InSector i a.2 κ) : g.sectorCutoff a = min 1 ((g.scaledLogNormRadius κ - 35) / 5) := by
  unfold GluingData.sectorCutoff
  rw [if_pos ha]
  split_ifs with hh
  · obtain ⟨i', hi'⟩ := hh.choose_spec
    rw [scaledLogNormRadius_eq_of_inSector hS hN hi' h]
  · exact absurd ⟨κ, i, h⟩ hh

lemma sectorCutoff_eq_one_of_not_inSector {a : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 = .middle) (h : ¬∃ κ, ∃ i, g.InSector i a.2 κ) : g.sectorCutoff a = 1 := by
  unfold GluingData.sectorCutoff
  rw [if_pos ha, dif_neg h]

lemma sectorCutoff_eq_sectorCutoffMin (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {a : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 = .middle) : g.sectorCutoff a = sectorCutoffMin g a.2 := by
  by_cases h : ∃ κ, ∃ i, g.InSector i a.2 κ
  · obtain ⟨κ, i, hi⟩ := h
    rw [sectorCutoff_eq_of_inSector hS hN ha hi]
    have tb := inNormalizedTube_of_inSector hS hi
    have hv : sectorCutoffTerm g i a.2 = min 1 ((g.scaledLogNormRadius κ - 35) / 5) := by
      unfold sectorCutoffTerm; rw [if_pos tb, (scaledLogNormRadius_eq_sectorCellRadius hS hN tb.1 tb.2 hi).1]
    symm; apply sectorCutoffMin_eq_of_forall_le hv
    intro j
    by_cases hj : InNormalizedTube g (sectorVerticalFace j) a.2 ∧ InNormalizedTube g (sectorOtherFace j) a.2
    · unfold sectorCutoffTerm; rw [if_pos hj, (scaledLogNormRadius_eq_sectorCellRadius hS hN hj.1 hj.2 hi).1]
    · unfold sectorCutoffTerm; rw [if_neg hj]; exact min_le_left _ _
  · rw [sectorCutoff_eq_one_of_not_inSector ha h]
    have : ∀ j, sectorCutoffTerm g j a.2 = 1 := fun j => by
      unfold sectorCutoffTerm; rw [if_neg]
      exact fun hj => h ⟨_, j, inSector_of_inNormalizedTube hS hj.1 hj.2⟩
    exact (sectorCutoffMin_eq_of_forall_le (this 0) (fun j => (this j).ge)).symm

lemma sectorCutoff_eq_of_ne_middle {a : LabeledPiece × ComplexTwoSpace} (h : a.1.1 ≠ .middle) : g.sectorCutoff a = min 1 ((35 - g.scaledLogNormRadius a.2) / 5) := by
  unfold GluingData.sectorCutoff; rw [if_neg h]

lemma continuousOn_scaledLogNormRadius : ContinuousOn g.scaledLogNormRadius g.endDomain := by
  intro κ hκ
  apply ContinuousAt.continuousWithinAt
  unfold GluingData.scaledLogNormRadius
  exact (((continuousAt_scaledLogNorm hκ.1).comp continuous_fst.continuousAt).prodMk
    ((continuousAt_scaledLogNorm hκ.2.1).comp continuous_snd.continuousAt)).norm

lemma min_one_sub_div_five_eq_one {x : ℝ} (h : 40 ≤ x) : min 1 ((x - 35) / 5) = 1 :=
  min_eq_left (by rw [le_div_iff₀ (by norm_num)]; linarith)

end SectorGluing
end MonopoleEquations.BubbleGluing
