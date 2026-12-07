import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.TransitionMapLinearization
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.SphereLevelSetFlow

open scoped Manifold Topology ContDiff
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology RegularValuePreimage

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData.GradientAlterationData

variable {S : GradientSlabData I M} {b : ℝ} {p q : M} (A : S.GradientAlterationData p q b)

lemma mem_alteredGradientSlabData_orbitsMeetingLevel {x : M} (hF : S.heightFunction x ∈ Ioo (S.heightFunction p) (S.heightFunction q)) : x ∈ (A.alteredGradientSlabData).orbitsMeetingLevel b := by
  rcases lt_trichotomy (S.heightFunction x) b with h | h | h
  · exact A.isolatedCriticalPair_alteredGradientSlabData.mem_orbitsMeetingLevel_of_lower_lt_of_lt_level hF.1 h
  · exact ⟨0, by rw [(A.alteredGradientSlabData).cutoffFlow_zero]; exact h⟩
  · exact A.isolatedCriticalPair_alteredGradientSlabData.mem_orbitsMeetingLevel_of_level_lt_of_lt_upper h hF.2

theorem alteredCrossingTime_levelProjection_eq_of_sub_margin_lt {x : M} (hx : x ∈ S.orbitsMeetingLevel b) (hxb : b - A.margin < S.heightFunction x) :
    (A.alteredGradientSlabData).crossingTime b x = S.crossingTime b x ∧ (A.alteredGradientSlabData).levelProjection b x = S.levelProjection b x := by
  have hε := A.margin_pos
  have hθ : (A.alteredGradientSlabData).cutoffFlow (S.crossingTime b x) x = S.levelProjection b x := by
    rcases le_or_gt 0 (S.crossingTime b x) with h | h
    · exact A.flow_alteredGradientSlabData_eq_of_gt hxb h
    · have h1 : (A.alteredGradientSlabData).cutoffFlow (-S.crossingTime b x) (S.levelProjection b x) = x := by
        rw [A.flow_alteredGradientSlabData_eq_of_gt (by rw [heightFunction_levelProjection hx]; linarith) (by linarith)]; exact S.flow_neg_crossingTime_levelProjection x
      have h2 := congrArg ((A.alteredGradientSlabData).cutoffFlow (S.crossingTime b x)) h1
      rw [← (A.alteredGradientSlabData).cutoffFlow_add, add_neg_cancel, (A.alteredGradientSlabData).cutoffFlow_zero] at h2
      exact h2.symm
  have hτ : (A.alteredGradientSlabData).crossingTime b x = S.crossingTime b x := A.regularInteriorLevel_alteredGradientSlabData.crossingTime_eq_of_heightFunction_flow_eq (by rw [hθ]; exact heightFunction_levelProjection hx)
  refine ⟨hτ, ?_⟩
  show (A.alteredGradientSlabData).cutoffFlow ((A.alteredGradientSlabData).crossingTime b x) x = _
  rw [hτ, hθ]

theorem alteredLevelProjection_eq_of_sub_margin_lt {x : M} (hx : x ∈ S.orbitsMeetingLevel b) (hxb : b - A.margin < S.heightFunction x) :
    (A.alteredGradientSlabData).levelProjection b x = S.levelProjection b x :=
  (A.alteredCrossingTime_levelProjection_eq_of_sub_margin_lt hx hxb).2

theorem alteredLevelProjection_eq_map_of_lt_cutLevel_add_margin [SigmaCompactSpace M] {x : M} (hx : x ∈ S.orbitsMeetingLevel b) (hxa : S.heightFunction x < A.cutLevel + A.margin) :
    (A.alteredGradientSlabData).levelProjection b x = A.levelIsotopy.map 1 (S.levelProjection b x) := by
  have hε := A.margin_pos
  have hab := A.add_margin_lt_sub_margin
  set w := S.levelProjection b x with hw_def
  have hw : S.heightFunction w = b := heightFunction_levelProjection hx
  set s₀ := b - A.margin / 2 with hs₀
  set s₁ := A.cutLevel + A.margin / 2 with hs₁
  have hs₀I : s₀ ∈ Ioo A.cutLevel b := ⟨by rw [hs₀]; linarith, by rw [hs₀]; linarith⟩
  have hs₁I : s₁ ∈ Ioo A.cutLevel b := ⟨by rw [hs₁]; linarith, by rw [hs₁]; linarith⟩
  have hs₀pq : s₀ ∈ Ioo (S.heightFunction p) (S.heightFunction q) := ⟨A.lower_lt_cutLevel.trans hs₀I.1, hs₀I.2.trans A.level_lt_upper⟩
  have hs₁pq : s₁ ∈ Ioo (S.heightFunction p) (S.heightFunction q) := ⟨A.lower_lt_cutLevel.trans hs₁I.1, hs₁I.2.trans A.level_lt_upper⟩
  set zbar := A.levelIsotopy.map 1 w with hz
  have hzb : S.heightFunction zbar = b := A.levelIsotopy.map_mem_level 1 w hw
  have hw₀ : w ∈ S.orbitsMeetingLevel s₀ := A.mem_orbitsMeetingLevel_of_heightFunction_eq hw hs₀pq.1 hs₀pq.2
  have hw₁ : w ∈ S.orbitsMeetingLevel s₁ := A.mem_orbitsMeetingLevel_of_heightFunction_eq hw hs₁pq.1 hs₁pq.2
  have hz₀ : zbar ∈ S.orbitsMeetingLevel s₀ := A.mem_orbitsMeetingLevel_of_heightFunction_eq hzb hs₀pq.1 hs₀pq.2
  have hwb : w ∈ S.orbitsMeetingLevel b := ⟨0, by rw [S.cutoffFlow_zero]; exact hw⟩
  have hzSat : zbar ∈ S.orbitsMeetingLevel b := ⟨0, by rw [S.cutoffFlow_zero]; exact hzb⟩
  have hy₀ : A.levelwiseIsotopy (S.levelProjection s₀ w) = S.levelProjection s₀ zbar := by
    rw [levelwiseIsotopy, heightFunction_levelProjection hw₀, A.toIsolatedCriticalPair.regularInteriorLevel_level.levelProjection_levelProjection hwb, A.toIsolatedCriticalPair.regularInteriorLevel_level.levelProjection_eq_self hw,
      A.levelCutoff_eq_one_of_ge (by rw [hs₀]; linarith)]
  have hy₁ : A.levelwiseIsotopy (S.levelProjection s₁ w) = S.levelProjection s₁ w := by
    rw [levelwiseIsotopy, heightFunction_levelProjection hw₁, A.toIsolatedCriticalPair.regularInteriorLevel_level.levelProjection_levelProjection hwb, A.toIsolatedCriticalPair.regularInteriorLevel_level.levelProjection_eq_self hw,
      A.levelCutoff_eq_zero_of_le (by rw [hs₁]; linarith), A.levelIsotopy.map_zero w hw]
  have hproj := A.levelProjection_levelwiseIsotopy_levelProjection_eq hw hs₀I hs₁I
  rw [hy₀, hy₁] at hproj
  have hpz : (A.alteredGradientSlabData).levelProjection b (S.levelProjection s₀ zbar) = zbar := by
    have hy₀Sat : S.levelProjection s₀ zbar ∈ S.orbitsMeetingLevel b := by rw [GradientSlabData.levelProjection]; exact (S.flow_mem_orbitsMeetingLevel_iff _).2 hzSat
    rw [A.alteredLevelProjection_eq_of_sub_margin_lt hy₀Sat (by rw [heightFunction_levelProjection hz₀, hs₀]; linarith),
      A.toIsolatedCriticalPair.regularInteriorLevel_level.levelProjection_levelProjection hzSat, A.toIsolatedCriticalPair.regularInteriorLevel_level.levelProjection_eq_self hzb]
  rw [hpz] at hproj
  set y₁ := S.levelProjection s₁ w with hy₁_def
  have hFy₁ : S.heightFunction y₁ = s₁ := heightFunction_levelProjection hw₁
  set r := S.crossingTime s₁ w + S.crossingTime b x with hr
  have hy₁x : y₁ = S.cutoffFlow r x := by
    show S.cutoffFlow (S.crossingTime s₁ w) w = S.cutoffFlow (S.crossingTime s₁ w + S.crossingTime b x) x
    rw [S.cutoffFlow_add, hw_def, GradientSlabData.levelProjection]
  have hy₁x' : y₁ = (A.alteredGradientSlabData).cutoffFlow r x := by
    rcases le_or_gt r 0 with h | h
    · rw [A.flow_alteredGradientSlabData_eq_of_lt hxa h]; exact hy₁x
    · have h1 : (A.alteredGradientSlabData).cutoffFlow (-r) y₁ = x := by
        rw [A.flow_alteredGradientSlabData_eq_of_lt (by rw [hFy₁, hs₁]; linarith) (by linarith), hy₁x, S.flow_neg_flow]
      have h2 := congrArg ((A.alteredGradientSlabData).cutoffFlow r) h1
      rwa [← (A.alteredGradientSlabData).cutoffFlow_add, add_neg_cancel, (A.alteredGradientSlabData).cutoffFlow_zero] at h2
  have hy₁Sat' : y₁ ∈ (A.alteredGradientSlabData).orbitsMeetingLevel b := A.mem_alteredGradientSlabData_orbitsMeetingLevel (by rw [hFy₁]; exact hs₁pq)
  have hxSat' : x ∈ (A.alteredGradientSlabData).orbitsMeetingLevel b := by
    rw [hy₁x'] at hy₁Sat'; exact ((A.alteredGradientSlabData).flow_mem_orbitsMeetingLevel_iff r).1 hy₁Sat'
  rw [← hproj.symm, hy₁x', A.regularInteriorLevel_alteredGradientSlabData.levelProjection_flow hxSat']

end GradientSlabData.GradientAlterationData

end

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ} {p q : M}

namespace GradientSlabData.IsolatedCriticalPair.NormalFormData

variable {T : S.IsolatedCriticalPair p q b} {lam k : ℕ} {Fr : T.NormalFormData lam k}

lemma heightFunction_lowerSliceEmbedding_mem (Fr : T.NormalFormData lam k) {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)}
    (hv : ‖v‖ ≤ Fr.sliceParameter / 3) :
    S.heightFunction (Fr.lowerSliceEmbedding v) ∈ Ioo (S.heightFunction p) (S.heightFunction p + 16 * Fr.sliceParameter ^ 2) ∧ S.heightFunction (Fr.lowerSliceEmbedding v) < Fr.upperWorkingLevel := by
  have hε := Fr.sliceParameter_pos
  have hy : ‖v.1‖ ≤ Fr.sliceParameter / 3 := (norm_fst_le v).trans hv
  have hz : ‖v.2‖ ≤ Fr.sliceParameter / 3 := (norm_snd_le v).trans hv
  have hy0 := norm_nonneg v.1
  have hz0 := norm_nonneg v.2
  have hl := Fr.heightFunction_add_lt_heightFunction_sub
  rw [Fr.heightFunction_lowerSliceEmbedding (hv.trans Fr.sliceParameter_div_three_le_radius), upperWorkingLevel_eq]
  refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

lemma heightFunction_upperSliceEmbedding_mem (Fr : T.NormalFormData lam k) {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)}
    (hv : ‖v‖ ≤ Fr.sliceParameter / 3) :
    S.heightFunction (Fr.upperSliceEmbedding v) ∈ Ioo (S.heightFunction q - 16 * Fr.sliceParameter ^ 2) (S.heightFunction q) ∧ S.heightFunction (Fr.upperSliceEmbedding v) ∈ Ioo Fr.lowerWorkingLevel Fr.upperWorkingLevel := by
  have hε := Fr.sliceParameter_pos
  have hy : ‖v.1‖ ≤ Fr.sliceParameter / 3 := (norm_fst_le v).trans hv
  have hz : ‖v.2‖ ≤ Fr.sliceParameter / 3 := (norm_snd_le v).trans hv
  have hy0 := norm_nonneg v.1
  have hz0 := norm_nonneg v.2
  have hl := Fr.heightFunction_add_lt_heightFunction_sub
  rw [Fr.heightFunction_upperSliceEmbedding (hv.trans Fr.sliceParameter_div_three_le_radius), lowerWorkingLevel_eq, upperWorkingLevel_eq]
  refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩

lemma lowerSliceEmbedding_mem_orbitsMeetingSecondLevel (Fr : T.NormalFormData lam k) {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)}
    (hv : ‖v‖ ≤ Fr.sliceParameter / 3) : Fr.lowerSliceEmbedding v ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel :=
  Fr.isolatedCriticalPair_upperWorkingLevel.mem_orbitsMeetingLevel_of_lower_lt_of_lt_level (Fr.heightFunction_lowerSliceEmbedding_mem hv).1.1 (Fr.heightFunction_lowerSliceEmbedding_mem hv).2

namespace LinearizationData

variable (L : Fr.LinearizationData)

lemma alteredLevelProjection_lowerSliceEmbedding [SigmaCompactSpace M] {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)}
    (hv : ‖v‖ ≤ Fr.sliceParameter / 3) :
    L.alteredGradientSlabData.levelProjection Fr.upperWorkingLevel (Fr.lowerSliceEmbedding v) = L.levelMap 1 (S.levelProjection Fr.upperWorkingLevel (Fr.lowerSliceEmbedding v)) := by
  have := L.gradientAlterationData.alteredLevelProjection_eq_map_of_lt_cutLevel_add_margin (Fr.lowerSliceEmbedding_mem_orbitsMeetingSecondLevel hv) (by rw [L.cutLevel_add_margin]; exact (Fr.heightFunction_lowerSliceEmbedding_mem hv).1.2)
  simpa [LinearizationData.alteredGradientSlabData] using this

lemma alteredCrossingTime_levelProjection_upperSliceEmbedding {w : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ ≤ Fr.sliceParameter / 3) :
    L.alteredGradientSlabData.crossingTime Fr.upperWorkingLevel (Fr.upperSliceEmbedding w) = S.crossingTime Fr.upperWorkingLevel (Fr.upperSliceEmbedding w) ∧ L.alteredGradientSlabData.levelProjection Fr.upperWorkingLevel (Fr.upperSliceEmbedding w) = S.levelProjection Fr.upperWorkingLevel (Fr.upperSliceEmbedding w) :=
  L.gradientAlterationData.alteredCrossingTime_levelProjection_eq_of_sub_margin_lt (Fr.upperSliceEmbedding_mem_orbitsMeetingLevel hw) (by rw [L.upperWorkingLevel_sub_margin]; exact (Fr.heightFunction_upperSliceEmbedding_mem hw).1.1)

lemma eventually_levelProjection_lowerSliceEmbedding_mem_domain : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)),
    S.levelProjection Fr.upperWorkingLevel (Fr.lowerSliceEmbedding v) ∈ L.levelChartDomain ∧ ‖Fr.lowerToUpperTransition v‖ < L.levelChartRadius := by
  have hP : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)), ‖Fr.lowerToUpperTransition v‖ < L.levelChartRadius := by
    have hc : ContinuousAt Fr.lowerToUpperTransition 0 := Fr.contDiffAt_lowerToUpperTransition_zero.continuousAt
    have := hc.preimage_mem_nhds (Metric.ball_mem_nhds (Fr.lowerToUpperTransition 0) L.levelChartRadius_pos)
    filter_upwards [this] with v hv
    simpa [lowerToUpperTransition_zero] using hv
  filter_upwards [Fr.eventually_lowerSlice_mem_upperChart_source, hP] with v ⟨hv, hSat, hsrc, hbox⟩ hPv
  exact ⟨(L.levelProjection_mem_levelChartDomain_iff hSat).2 ⟨⟨hSat, hsrc, hbox⟩, hPv⟩, hPv⟩

def alteredUpperSliceCoord (x : M) : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) :=
  Fr.upperSliceCrossing (Fr.upperChart.chart (L.alteredGradientSlabData.levelProjection Fr.upperWorkingLevel x))

def alteredTransitionMap (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) := L.alteredUpperSliceCoord (Fr.lowerSliceEmbedding v)

lemma alteredTransitionMap_def (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    L.alteredTransitionMap v = Fr.upperSliceCrossing (Fr.upperChart.chart (L.alteredGradientSlabData.levelProjection Fr.upperWorkingLevel (Fr.lowerSliceEmbedding v))) := rfl

def alteredTransitTime (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) : ℝ :=
  L.alteredGradientSlabData.crossingTime Fr.upperWorkingLevel (Fr.lowerSliceEmbedding v) - S.crossingTime Fr.upperWorkingLevel (Fr.upperSliceEmbedding (Fr.lowerToUpperTransitionDerivEquiv v))

lemma alteredTransitTime_def (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    L.alteredTransitTime v = L.alteredGradientSlabData.crossingTime Fr.upperWorkingLevel (Fr.lowerSliceEmbedding v) - S.crossingTime Fr.upperWorkingLevel (Fr.upperSliceEmbedding (Fr.lowerToUpperTransitionDerivEquiv v)) := rfl

theorem eventually_alteredLevelProjection_lowerSliceEmbedding [SigmaCompactSpace M] :
    ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)),
      ‖Fr.lowerToUpperTransitionDerivEquiv v‖ < Fr.sliceParameter / 3 ∧ L.alteredGradientSlabData.levelProjection Fr.upperWorkingLevel (Fr.lowerSliceEmbedding v) = S.levelProjection Fr.upperWorkingLevel (Fr.upperSliceEmbedding (Fr.lowerToUpperTransitionDerivEquiv v)) := by
  have hd : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)),
      ‖Fr.lowerToUpperTransitionDerivEquiv v‖ < Fr.sliceParameter / 3 := by
    have hc : ContinuousAt (fun v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) => Fr.lowerToUpperTransitionDerivEquiv v) 0 :=
      (Fr.lowerToUpperTransitionDerivEquiv : (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
        (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))).continuous.continuousAt
    have := hc.preimage_mem_nhds
      (Metric.ball_mem_nhds (Fr.lowerToUpperTransitionDerivEquiv 0) (by positivity [Fr.sliceParameter_pos] : (0:ℝ) < Fr.sliceParameter / 3))
    filter_upwards [this] with v hv
    simpa using hv
  have hP : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)),
      ‖Fr.lowerToUpperTransition v‖ ≤ L.isotopyRadius / 2 := by
    have hc : ContinuousAt Fr.lowerToUpperTransition 0 := Fr.contDiffAt_lowerToUpperTransition_zero.continuousAt
    have := hc.preimage_mem_nhds (Metric.closedBall_mem_nhds (Fr.lowerToUpperTransition 0) (half_pos L.isotopyRadius_pos))
    filter_upwards [this] with v hv
    simpa [lowerToUpperTransition_zero] using hv
  filter_upwards [L.eventually_levelProjection_lowerSliceEmbedding_mem_domain, Fr.eventually_lowerSlice_mem_upperChart_source, hP, Fr.eventually_derivCompUpperToLower_lowerToUpperTransition, hd]
    with v ⟨hU, hPv⟩ ⟨hv, hSat, _h5, _h6⟩ h2 h3 h4
  have hπ : Fr.upperSliceCoord (S.levelProjection Fr.upperWorkingLevel (Fr.lowerSliceEmbedding v)) = Fr.lowerToUpperTransition v := by
    rw [upperSliceCoord_eq, Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_levelProjection hSat, ← upperSliceCoord_eq, lowerToUpperTransition_def]
  refine ⟨h4, ?_⟩
  rw [L.alteredLevelProjection_lowerSliceEmbedding hv.le, L.levelMap_of_mem hU, hπ, L.linearizingIsotopy.isotopy_one_eq_of_mem_closedBall (mem_closedBall_zero_iff.2 h2), h3, upperLevelChartInv_def]

theorem eventually_alteredFlow_lowerSliceEmbedding_eq [SigmaCompactSpace M] :
    ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)),
      L.alteredGradientSlabData.cutoffFlow (L.alteredTransitTime v) (Fr.lowerSliceEmbedding v) = Fr.upperSliceEmbedding (Fr.lowerToUpperTransitionDerivEquiv v) := by
  filter_upwards [L.eventually_alteredLevelProjection_lowerSliceEmbedding] with v ⟨hd, h⟩
  obtain ⟨hτ, hproj⟩ := L.alteredCrossingTime_levelProjection_upperSliceEmbedding hd.le
  rw [← hproj] at h
  change L.alteredGradientSlabData.cutoffFlow (L.alteredGradientSlabData.crossingTime Fr.upperWorkingLevel (Fr.lowerSliceEmbedding v)) (Fr.lowerSliceEmbedding v) =
    L.alteredGradientSlabData.cutoffFlow (L.alteredGradientSlabData.crossingTime Fr.upperWorkingLevel (Fr.upperSliceEmbedding (Fr.lowerToUpperTransitionDerivEquiv v))) (Fr.upperSliceEmbedding (Fr.lowerToUpperTransitionDerivEquiv v)) at h
  rw [alteredTransitTime_def, ← hτ, sub_eq_neg_add, L.alteredGradientSlabData.cutoffFlow_add, h, L.alteredGradientSlabData.flow_neg_flow]

theorem alteredTransitTime_zero_pos [SigmaCompactSpace M] : 0 < L.alteredTransitTime 0 := by
  have h := L.eventually_alteredFlow_lowerSliceEmbedding_eq.self_of_nhds
  rw [map_zero, upperSliceEmbedding_zero, lowerSliceEmbedding_zero] at h
  by_contra hle
  have hmono := L.alteredGradientSlabData.monotone_heightFunction_flow Fr.lowerSliceAxisPoint (not_lt.1 hle)
  simp only [L.alteredGradientSlabData.cutoffFlow_zero, h, alteredGradientSlabData_heightFunction] at hmono
  have h1 : S.heightFunction Fr.upperSliceAxisPoint = S.heightFunction q - 4 * Fr.sliceParameter ^ 2 := by
    have := Fr.heightFunction_upperSliceEmbedding (v := 0) (by rw [norm_zero]; exact Fr.radius_pos.le)
    simpa [upperSliceEmbedding_zero] using this
  have h2 : S.heightFunction Fr.lowerSliceAxisPoint = S.heightFunction p + 4 * Fr.sliceParameter ^ 2 := by
    have := Fr.heightFunction_lowerSliceEmbedding (v := 0) (by rw [norm_zero]; exact Fr.radius_pos.le)
    simpa [lowerSliceEmbedding_zero] using this
  have := Fr.heightFunction_add_lt_heightFunction_sub
  have := Fr.sliceParameter_sq_pos
  linarith

end LinearizationData

end GradientSlabData.IsolatedCriticalPair.NormalFormData

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
