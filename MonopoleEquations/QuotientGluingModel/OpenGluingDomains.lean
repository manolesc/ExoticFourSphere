import MonopoleEquations.QuotientGluingModel.LogRadiusSetCompactness
import MonopoleEquations.QuotientGluingModel.LogCellCoordBounds
import MonopoleEquations.QuotientGluingModel.TruncatedHeightHypothesis
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations.TubeChartOpenDomains
variable {g : GluingData}

lemma isOpen_genericLocus : IsOpen genericLocus := by
  have h1 : IsOpen {u : ComplexTwoSpace | u.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have h2 : IsOpen {u : ComplexTwoSpace | u.2 ≠ 1} := isOpen_ne_fun continuous_snd continuous_const
  have h3 : IsOpen {u : ComplexTwoSpace | u.1 * u.2 ≠ 1} :=
    isOpen_ne_fun (continuous_fst.mul continuous_snd) continuous_const
  have h4 : IsOpen {u : ComplexTwoSpace | (1 + u.1) * u.2 ≠ 1} :=
    isOpen_ne_fun ((continuous_const.add continuous_fst).mul continuous_snd) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

lemma isOpen_endDomain : IsOpen g.endDomain := by
  have hO : IsOpen {κ : ComplexTwoSpace | κ.1 ≠ 0 ∧ κ.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter (isOpen_ne_fun continuous_snd continuous_const)
  have hc : ContinuousOn g.scaledLogNormRadius {κ : ComplexTwoSpace | κ.1 ≠ 0 ∧ κ.2 ≠ 0} := by
    intro κ hκ
    apply ContinuousAt.continuousWithinAt
    unfold GluingData.scaledLogNormRadius
    exact continuous_norm.continuousAt.comp
      (((continuousAt_scaledLogNorm hκ.1).comp continuousAt_fst).prodMk ((continuousAt_scaledLogNorm hκ.2).comp continuousAt_snd))
  have := hc.isOpen_inter_preimage hO (isOpen_Iio (a := (40 : ℝ)))
  convert this using 1
  ext κ; simp [GluingData.endDomain, and_assoc]

lemma neg_one_lt_truncLogRadius_of_mem_middleDomain (S : g.NormalizedTubeChartProperties) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) (D : TubeFace) : -1 < g.truncLogRadius D 2 u := by
  by_cases ht : u ∈ tube g.params D
  · rw [← S.image_normalizedTubeChart D] at ht; obtain ⟨p, hp, rfl⟩ := ht
    rw [S.truncLogRadius_normalizedTubeChart D 2 p hp]; exact lt_min (hu.2.1 D p hp rfl) (by norm_num)
  · rw [S.truncLogRadius_of_not_mem_tube D 2 u ht]; norm_num

lemma eventually_mem_setOfLogRadiusGe_neg_one (H : ∀ D, ContinuousOn (g.cappedTubeHeight D) genericLocus) (PM : g.PushMonotone) {u : ComplexTwoSpace} (hu : u ∈ genericLocus)
    (h : ∀ D, -1 < g.truncLogRadius D 2 u) : ∀ᶠ v in 𝓝 u, v ∈ g.setOfLogRadiusGe (-1) := by
  have hT : ∀ D, -1 < g.cappedTubeHeight D u := (PM.forall_le_rhoT_iff_mem_setOfLogRadiusGe (-1) le_rfl (by norm_num) u hu).2.2 h
  have hev : ∀ᶠ v in 𝓝 u, ∀ D, -1 < g.cappedTubeHeight D v := Filter.eventually_all.2 fun D =>
    Filter.Tendsto.eventually (p := fun y => -1 < y)
      ((H D).continuousAt (isOpen_genericLocus.mem_nhds hu)) (lt_mem_nhds (hT D))
  filter_upwards [hev, isOpen_genericLocus.mem_nhds hu] with v hv hvM
  exact (PM.forall_le_rhoT_iff_mem_setOfLogRadiusGe (-1) le_rfl (by norm_num) v hvM).1.1 fun D => (hv D).le

lemma mem_middleDomain_of_forall_le_scaledLogNorm (S : g.NormalizedTubeChartProperties) (N : g.FromNormalizedProperties) (Nb : g.TubeNeighborProperties) {v : ComplexTwoSpace} (hv : v ∈ genericLocus)
    (h : ∀ D, ∀ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = v → 40 ≤ g.scaledLogNorm q.1) : v ∈ g.middleDomain := by
  refine ⟨hv, fun D q hq hqv => by linarith [h D q hq hqv], fun i κ hs => ?_⟩
  have hne : (g.sectors i).chartFace ≠ (g.sectors i).adjacentFace := by fin_cases i <;> simp [GluingData.sectors]
  obtain ⟨p, hp, hpv, -⟩ := hs.2
  obtain ⟨p', hp', rfl⟩ := N.exists_fromNormalized_eq _ p hp
  have hv' : g.normalizedTubeChart (g.sectors i).chartFace p' = v := hpv
  have h1 := hs.1
  rw [← S.image_normalizedTubeChart] at h1
  obtain ⟨p'', hp'', hp''v⟩ := h1
  obtain ⟨j, hj, hlr, hk⟩ := Nb.neighbor_of_normalizedTubeChart_eq _ _ hne p' hp' p'' hp'' (hv'.trans hp''v.symm)
  obtain ⟨-, -, heq⟩ := hk i κ (by rw [hv']; exact hs)
  have hρ := h _ p' hp' hv'
  have hρ' := h _ p'' hp'' hp''v
  rw [hlr] at hρ'
  unfold GluingData.scaledLogNormRadius; rw [heq]
  exact thirty_lt_norm_logCellCoords _ j hρ hρ'

lemma isOpen_middleDomain (P : g.CutoffProfileProperties) (N : g.FromNormalizedProperties) (Nb : g.TubeNeighborProperties) (S : g.NormalizedTubeChartProperties) (M : g.MiddleDomainProperties)
    (hC : SmallTubesAreClosed g.params) (H : ∀ D, ContinuousOn (g.cappedTubeHeight D) genericLocus) (PM : g.PushMonotone) : IsOpen g.middleDomain := by
  refine isOpen_iff_mem_nhds.2 fun u hu => ?_
  by_cases hc : ∃ D, ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u ∧ g.scaledLogNorm p.1 < 50
  · obtain ⟨D, p, hp, rfl, hlt⟩ := hc
    have hs : p ∈ g.tubeStrip D 50 := (M.mem_middleDomain_iff_mem_tubeStrip D p hlt).1 ⟨hp, hu⟩
    have hO : IsOpen (g.normalizedTubeChart D '' (g.tubeStrip D 50 ∩ g.normalizedTubeDomain D)) := S.isOpen_image_normalizedTubeChart D _
      ((S.isOpen_tubeStrip D 50).inter (S.isOpen_normalizedTubeDomain D)) inter_subset_right
    refine Filter.mem_of_superset (hO.mem_nhds ⟨p, ⟨hs, hp⟩, rfl⟩) ?_
    rintro v ⟨q, ⟨hq, -⟩, rfl⟩
    exact ((M.mem_middleDomain_iff_mem_tubeStrip D q hq.2.2.2.2.1).2 hq).2
  · push Not at hc
    have hcore := eventually_mem_setOfLogRadiusGe_neg_one H PM hu.1 (neg_one_lt_truncLogRadius_of_mem_middleDomain S hu)
    have hnb : g.setOfLogRadiusGe (-50) ∈ 𝓝 u := Filter.mem_of_superset hcore (setOfLogRadiusGe_subset_of_le (by norm_num))
    have hval : ∀ D, g.truncLogRadius D 50 u = 50 := fun D => by
      by_cases ht : u ∈ tube g.params D
      · rw [← S.image_normalizedTubeChart D] at ht; obtain ⟨p, hp, hpu⟩ := ht
        rw [← hpu, S.truncLogRadius_normalizedTubeChart D 50 p hp]; exact min_eq_right (hc D p hp hpu)
      · exact S.truncLogRadius_of_not_mem_tube D 50 u ht
    have hev : ∀ᶠ v in 𝓝 u, ∀ D, 40 < g.truncLogRadius D 50 v := Filter.eventually_all.2 fun D =>
      Filter.Tendsto.eventually (p := fun y => 40 < y)
        ((continuousOn_truncLogRadius_setOfLogRadiusGe P S M hC N D 50 le_rfl).continuousAt hnb)
        (by rw [hval D]; exact lt_mem_nhds (by norm_num))
    filter_upwards [hev, hcore] with v hv hvP
    apply mem_middleDomain_of_forall_le_scaledLogNorm S N Nb hvP.1
    intro D q hq hqv
    have := hv D
    rw [← hqv, S.truncLogRadius_normalizedTubeChart D 50 q hq] at this
    exact (lt_min_iff.1 this).1.le

end MonopoleEquations.TubeChartOpenDomains
