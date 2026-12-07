import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
import FourManifoldQuotient.TubeShearCutoffs.BasicCutoffProperties
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations.TubeChartOpenDomains
variable {g : GluingData}

lemma continuousAt_scaledLogNorm {z : ℂ} (hz : z ≠ 0) : ContinuousAt g.scaledLogNorm z := by
  unfold GluingData.scaledLogNorm logNorm
  exact ((Real.continuousAt_log (norm_ne_zero_iff.2 hz)).comp
    continuous_norm.continuousAt).div_const _

lemma eventually_exists_normalizedTubeChart_eq (S : g.NormalizedTubeChartProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) {P : ComplexTwoSpace → Prop}
    (hP : ∀ᶠ q in 𝓝 p, P q) : ∀ᶠ v in 𝓝 (g.normalizedTubeChart D p), ∃ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = v ∧ P q := by
  obtain ⟨W, hWP, hWo, hpW⟩ := _root_.eventually_nhds_iff.1 hP
  have hO : IsOpen (g.normalizedTubeChart D '' (W ∩ g.normalizedTubeDomain D)) :=
    S.isOpen_image_normalizedTubeChart D _ (hWo.inter (S.isOpen_normalizedTubeDomain D)) inter_subset_right
  filter_upwards [hO.mem_nhds ⟨p, ⟨hpW, hp⟩, rfl⟩] with v ⟨q, ⟨hqW, hq⟩, hqv⟩
  exact ⟨q, hq, hqv, hWP q hqW⟩

lemma exp_neg_depth_div_lt_tubeRadius (P : g.CutoffProfileProperties) : Real.exp (-g.depth / 100) < tubeRadius g.params :=
  lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith [P.depth_ge])) P.tubeRadius_bounds.2.2.2

lemma eventually_lt_scaledLogNorm_of_not_mem_tube (P : g.CutoffProfileProperties) (M : g.MiddleDomainProperties) (hC : SmallTubesAreClosed g.params) (D : TubeFace)
    {u : ComplexTwoSpace} (hu : u ∈ genericLocus) (hout : u ∉ tube g.params D) :
    ∀ᶠ v in 𝓝 u, v ∈ g.setOfLogRadiusGe (-50) → ∀ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = v → 50 < g.scaledLogNorm q.1 := by
  have hnot : u ∉ tubeChart g.params D '' {p | p ∈ tubeDomain g.params D ∧ relativeNormalSize g.params D p ≤ Real.exp (-g.depth / 100)} := by
    rintro ⟨p, ⟨hp, _⟩, hpu⟩; exact hout ⟨p, hp, hpu⟩
  have hS := hC D _ (exp_neg_depth_div_lt_tubeRadius P) u hu hnot
  filter_upwards [hS] with v hv hvP q hq hqv
  by_contra hle0
  have hle := not_lt.1 hle0
  have hr : relativeNormalSize g.params D (g.fromNormalized D q) < Real.exp (-g.depth / 100) := by
    by_contra hr0
    exact absurd (M.lt_scaledLogNorm_of_le_relativeNormalSize D q hq (hqv ▸ hvP) (not_lt.1 hr0)) (not_lt.2 hle)
  exact hv ⟨g.fromNormalized D q, ⟨hq.2.2, hr.le⟩, hqv⟩

lemma continuousOn_truncLogRadius_setOfLogRadiusGe (P : g.CutoffProfileProperties) (S : g.NormalizedTubeChartProperties) (M : g.MiddleDomainProperties) (hC : SmallTubesAreClosed g.params) (N : g.FromNormalizedProperties)
    (D : TubeFace) (m : ℝ) (hm : m ≤ 50) : ContinuousOn (g.truncLogRadius D m) (g.setOfLogRadiusGe (-50)) := by
  intro u hu
  by_cases ht : u ∈ tube g.params D
  · rw [← S.image_normalizedTubeChart D] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hc : ContinuousAt (fun q : ComplexTwoSpace => min (g.scaledLogNorm q.1) m) p :=
      ((continuousAt_scaledLogNorm (N.fst_ne_zero_of_mem_normalizedTubeDomain D p hp)).comp continuousAt_fst).min continuousAt_const
    have hP : ∀ᶠ q in 𝓝 p, dist (min (g.scaledLogNorm q.1) m) (min (g.scaledLogNorm p.1) m) < ε :=
      (Metric.tendsto_nhds.1 hc) ε hε
    filter_upwards [eventually_exists_normalizedTubeChart_eq S hp hP] with v ⟨q, hq, hqv, hqP⟩
    subst hqv
    rw [S.truncLogRadius_normalizedTubeChart D m q hq, S.truncLogRadius_normalizedTubeChart D m p hp]; exact hqP
  · have hval : g.truncLogRadius D m u = m := S.truncLogRadius_of_not_mem_tube D m u ht
    rw [ContinuousWithinAt, hval, Metric.tendsto_nhds]
    intro ε hε
    have hf := eventually_lt_scaledLogNorm_of_not_mem_tube P M hC D hu.1 ht
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hf] with v hv hvP
    have : g.truncLogRadius D m v = m := by
      by_cases hvt : v ∈ tube g.params D
      · rw [← S.image_normalizedTubeChart D] at hvt; obtain ⟨q, hq, rfl⟩ := hvt
        rw [S.truncLogRadius_normalizedTubeChart D m q hq]; exact min_eq_right (by linarith [hv hvP q hq rfl])
      · exact S.truncLogRadius_of_not_mem_tube D m v hvt
    rw [this, dist_self]; exact hε

end MonopoleEquations.TubeChartOpenDomains
