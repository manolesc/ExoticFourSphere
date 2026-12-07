import MonopoleEquations.QuotientGluingModel.SmallnessConstantBounds
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations.TubeChartOpenDomains
variable {g : GluingData}

def decayedSmallnessConstant (g : GluingData) : ℝ := Real.exp (-50 * g.heightUnit) * smallnessConstant g

lemma smallnessConstant_pos : 0 < smallnessConstant g := by unfold smallnessConstant; positivity

lemma decayedSmallnessConstant_pos : 0 < decayedSmallnessConstant g := by unfold decayedSmallnessConstant; have := smallnessConstant_pos (g := g); positivity

lemma decayedSmallnessConstant_lt_tubeRadius (P : g.CutoffProfileProperties) : decayedSmallnessConstant g < tubeRadius g.params := by
  have h1 : Real.exp (-50 * g.heightUnit) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [heightUnit_pos P])
  have h2 : decayedSmallnessConstant g ≤ smallnessConstant g := by
    unfold decayedSmallnessConstant; have := smallnessConstant_pos (g := g); nlinarith
  have h3 : smallnessConstant g ≤ Real.exp (-3 * g.depth) / 4 := by
    unfold smallnessConstant; have := exp_neg_mul_heightUnit_le_one P; have := (Real.exp_pos (-3 * g.depth)).le; nlinarith
  have h4 : Real.exp (-3 * g.depth) ≤ Real.exp (-g.depth / 1000) := Real.exp_le_exp.2 (by linarith [P.depth_ge])
  have h5 := (Real.exp_pos (-3 * g.depth))
  linarith [P.tubeRadius_bounds.2.2.2]

lemma exp_neg_mul_heightUnit_le_norm (P : g.CutoffProfileProperties) {z : ℂ} (hz : z ≠ 0) (h : -50 ≤ g.scaledLogNorm z) : Real.exp (-50 * g.heightUnit) ≤ ‖z‖ := by
  have ha := norm_pos_iff.2 hz
  unfold GluingData.scaledLogNorm logNorm at h; rw [le_div_iff₀ (heightUnit_pos P)] at h
  rw [← Real.exp_log ha]; exact Real.exp_le_exp.2 (by linarith)

lemma setOfLogRadiusGe_subset_of_le {s t : ℝ} (h : s ≤ t) : g.setOfLogRadiusGe t ⊆ g.setOfLogRadiusGe s :=
  fun _ hu => ⟨hu.1, fun D p hp hpu => h.trans (hu.2 D p hp hpu)⟩

lemma setOfLogRadiusGe_subset_relativeNormalSize_ge (P : g.CutoffProfileProperties) (N : g.FromNormalizedProperties) (Nb : g.TubeNeighborProperties) (B : BasicCutoffProperties) (hc0 : 0 < g.params.cutoffRadius)
    (hc4 : g.params.cutoffRadius < 1 / 1000) {t : ℝ} (ht : -50 ≤ t) :
    g.setOfLogRadiusGe t ⊆ {u ∈ genericLocus | ∀ D : TubeFace, ∀ p ∈ tubeDomain g.params D, tubeChart g.params D p = u → decayedSmallnessConstant g ≤ relativeNormalSize g.params D p} := by
  intro u hu
  have hu50 := setOfLogRadiusGe_subset_of_le ht hu
  refine ⟨hu.1, fun D p hp hpu => ?_⟩
  obtain ⟨p', hp', rfl⟩ := N.exists_fromNormalized_eq D p hp
  have hpu' : g.normalizedTubeChart D p' = u := hpu
  have h1 := norm_mul_smallnessConstant_le_relativeNormalSize P Nb B hc0 hc4 D hp' (hpu' ▸ hu50)
  have h2 := exp_neg_mul_heightUnit_le_norm P (N.fst_ne_zero_of_mem_normalizedTubeDomain D p' hp') (hu50.2 D p' hp' hpu')
  exact (mul_le_mul_of_nonneg_right h2 smallnessConstant_pos.le).trans h1

lemma isClosed_setOfLogRadiusGe (P : g.CutoffProfileProperties) (N : g.FromNormalizedProperties) (Nb : g.TubeNeighborProperties) (S : g.NormalizedTubeChartProperties) (B : BasicCutoffProperties)
    (hc0 : 0 < g.params.cutoffRadius) (hc4 : g.params.cutoffRadius < 1 / 1000) (hK : ComplementOfTubesIsCompact g.params) {t : ℝ} (ht : -50 ≤ t) :
    IsClosed (g.setOfLogRadiusGe t) := by
  have hKc := hK (decayedSmallnessConstant g) decayedSmallnessConstant_pos (decayedSmallnessConstant_lt_tubeRadius P)
  refine isClosed_of_closure_subset fun u hu => ?_
  have huK := hKc.isClosed.closure_subset_iff.2 (setOfLogRadiusGe_subset_relativeNormalSize_ge P N Nb B hc0 hc4 ht) hu
  by_contra hnot
  have hex : ∃ D, ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u ∧ g.scaledLogNorm p.1 < t := by
    by_contra h
    push Not at h
    exact hnot ⟨huK.1, fun D p hp hpu => h D p hp hpu⟩
  obtain ⟨D, p, hp, rfl, hlt⟩ := hex
  have hev : ∀ᶠ q in 𝓝 p, g.scaledLogNorm q.1 < t :=
    Filter.Tendsto.eventually ((continuousAt_scaledLogNorm (N.fst_ne_zero_of_mem_normalizedTubeDomain D p hp)).comp continuousAt_fst) (eventually_lt_nhds hlt)
  obtain ⟨v, hvP, q, hq, hqv, hqt⟩ :=
    ((mem_closure_iff_frequently.1 hu).and_eventually (eventually_exists_normalizedTubeChart_eq S hp hev)).exists
  exact absurd (hvP.2 D q hq hqv) (not_le.2 hqt)

lemma isCompact_setOfLogRadiusGe (P : g.CutoffProfileProperties) (N : g.FromNormalizedProperties) (Nb : g.TubeNeighborProperties) (S : g.NormalizedTubeChartProperties) (B : BasicCutoffProperties)
    (hc0 : 0 < g.params.cutoffRadius) (hc4 : g.params.cutoffRadius < 1 / 1000) (hK : ComplementOfTubesIsCompact g.params) {t : ℝ} (ht : -50 ≤ t) :
    IsCompact (g.setOfLogRadiusGe t) :=
  (hK (decayedSmallnessConstant g) decayedSmallnessConstant_pos (decayedSmallnessConstant_lt_tubeRadius P)).of_isClosed_subset (isClosed_setOfLogRadiusGe P N Nb S B hc0 hc4 hK ht)
    (setOfLogRadiusGe_subset_relativeNormalSize_ge P N Nb B hc0 hc4 ht)

end MonopoleEquations.TubeChartOpenDomains
