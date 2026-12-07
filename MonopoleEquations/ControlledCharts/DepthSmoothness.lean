import MonopoleEquations.ControlledCharts.NeighborFaceDepth
open scoped Manifold ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.TubeDepthCorners

lemma ne_zero_and_snd_ne_one_of_mem_tubeDomain {k : Parameters} {D : TubeFace} {q : ComplexTwoSpace} (hq : q ∈ tubeDomain k D) : q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.2 ≠ 1 := by
  cases D <;> exact ⟨hq.1, hq.2.2.1, hq.2.2.2⟩

section
variable {c : ConstantChoice} (G : TubeChartFacts c)
include G

lemma contDiffAt_tubeLogWeight (D : TubeFace) {a : ℝ} (ha : 1 ≤ a) {q : ComplexTwoSpace} (hq : q ∈ tubeDomain c.parameters D) :
    ContDiffAt ℝ ∞ (tubeLogWeight a D) q := by
  obtain ⟨h1, h2, h3⟩ := ne_zero_and_snd_ne_one_of_mem_tubeDomain hq
  have hl : ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => logNorm p.1) q := by
    unfold logNorm
    exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 h1)).comp q
      ((contDiffAt_norm ℝ h1).comp q contDiffAt_fst)
  have hg : ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => rampedDepthCorrection a D p.2) q :=
    (G.isSmoothNear_rampedDepthCorrection D a ha q.2 h2 h3).self_of_nhds.comp q contDiffAt_snd
  exact contDiffAt_const.mul (hl.neg.add hg)

lemma contDiffAt_tubeDepth (D : TubeFace) {q : ComplexTwoSpace} (hq : q ∈ tubeDomain c.parameters D) : ContDiffAt ℝ ∞ (c.tubeDepth D) q := by
  have h03 := G.constantBounds.three_le_depthThreshold; have h01 := G.constantBounds.two_mul_depthThreshold_add_two_le
  have r0 := contDiffAt_tubeLogWeight G D (a := depthThreshold c.parameters) (by linarith) hq
  have r1 := contDiffAt_tubeLogWeight G D (a := c.initialDepth) (by linarith) hq
  exact (Real.smoothTransition.contDiff.contDiffAt.comp q (r0.sub contDiffAt_const)).mul r1

lemma exists_contDiffAt_localInverse_tubeChart (D : TubeFace) {q : ComplexTwoSpace} (hq : q ∈ tubeDomain c.parameters D) : ∃ g : ComplexTwoSpace → ComplexTwoSpace,
    ContDiffAt ℝ ∞ g (tubeChart c.parameters D q) ∧ g (tubeChart c.parameters D q) = q ∧
    ∀ᶠ v in 𝓝 (tubeChart c.parameters D q), g v ∈ tubeDomain c.parameters D ∧ tubeChart c.parameters D (g v) = v := by
  have hf : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ (tubeChart c.parameters D) q := (G.tubeAtlas_parameters.tubesAreOpenCharts D).2.2.2 q hq
  have hc : ContinuousAt hf.localInverse (tubeChart c.parameters D q) := hf.localInverse_contMDiffAt.continuousAt
  have hgp : hf.localInverse (tubeChart c.parameters D q) = q := hf.localInverse_left_inv hf.localInverse_mem_target
  refine ⟨hf.localInverse, contMDiffAt_iff_contDiffAt.1 hf.localInverse_contMDiffAt, hgp, ?_⟩
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source,
    hc.eventually_mem ((G.tubeAtlas_parameters.tubesAreOpenCharts D).1.mem_nhds (by rw [hgp]; exact hq))] with v h1 h2
  exact ⟨h2, hf.localInverse_right_inv h1⟩

lemma contDiffAt_depth_tubeChart (D : TubeFace) {q : ComplexTwoSpace} (hq : q ∈ tubeDomain c.parameters D) : ContDiffAt ℝ ∞ (c.depth D) (tubeChart c.parameters D q) := by
  obtain ⟨g, hg, hgq, hev⟩ := exists_contDiffAt_localInverse_tubeChart G D hq
  have h1 : ContDiffAt ℝ ∞ (c.tubeDepth D) (g (tubeChart c.parameters D q)) := by rw [hgq]; exact contDiffAt_tubeDepth G D hq
  refine (h1.comp _ hg).congr_of_eventuallyEq ?_
  filter_upwards [hev] with v hv
  show c.depth D v = c.tubeDepth D (g v)
  conv_lhs => rw [← hv.2]
  exact G.extendByZero_tubeChart D _ _ hv.1

lemma depth_eq_zero_or_exists_tubeChart_eq (D : TubeFace) (u : ComplexTwoSpace) : c.depth D u = 0 ∨
    ∃ q ∈ tubeDomain c.parameters D, tubeChart c.parameters D q = u ∧ c.depth D u = c.tubeDepth D q := by
  unfold ConstantChoice.depth BubbleGluing.extendByZero
  split_ifs with h
  · exact Or.inr ⟨_, h.choose_spec.1, h.choose_spec.2, rfl⟩
  · exact Or.inl rfl

lemma depth_eq_zero_of_not_mem_tubeChart_image (D : TubeFace) {v : ComplexTwoSpace}
    (hv : v ∉ tubeChart c.parameters D '' {p | p ∈ tubeDomain c.parameters D ∧ relativeNormalSize c.parameters D p ≤ tubeRadius c.parameters / 2}) : c.depth D v = 0 := by
  rcases depth_eq_zero_or_exists_tubeChart_eq G D v with h | ⟨q, hq, hqv, h⟩
  · exact h
  · rw [h]
    rcases le_or_gt (tubeLogWeight (depthThreshold c.parameters) D q) c.initialDepth with hr | hr
    · exact tubeDepth_eq_zero_of_le hr
    · obtain ⟨h1, h2, h3⟩ := ne_zero_and_snd_ne_one_of_mem_tubeDomain hq
      exact absurd ⟨q, ⟨hq, (G.mem_tubeDomain_of_le_tubeLogWeight D q h1 h2 h3 (by linarith)).2⟩, hqv⟩ hv

lemma isSmoothNear_depth (D : TubeFace) {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : IsSmoothNear (c.depth D) u := by
  by_cases h : ∃ q ∈ tubeDomain c.parameters D, tubeChart c.parameters D q = u
  · obtain ⟨q, hq, rfl⟩ := h
    obtain ⟨g, -, -, hev⟩ := exists_contDiffAt_localInverse_tubeChart G D hq
    filter_upwards [hev] with v hv
    rw [← hv.2]; exact contDiffAt_depth_tubeChart G D hv.1
  · have hcl := G.tubeAtlas_parameters.smallTubesAreClosed D (tubeRadius c.parameters / 2) (by linarith [G.constantBounds.tubeRadius_pos])
    have hnot : u ∉ tubeChart c.parameters D '' {p | p ∈ tubeDomain c.parameters D ∧ relativeNormalSize c.parameters D p ≤ tubeRadius c.parameters / 2} :=
      fun ⟨q, hq, hqu⟩ => h ⟨q, hq.1, hqu⟩
    filter_upwards [(hcl u hu hnot).eventually_nhds] with y hy
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hy] with v hv
    exact depth_eq_zero_of_not_mem_tubeChart_image G D hv

lemma depth_nonneg (D : TubeFace) (u : ComplexTwoSpace) : 0 ≤ c.depth D u := by
  rcases depth_eq_zero_or_exists_tubeChart_eq G D u with h | ⟨q, -, -, h⟩
  · rw [h]
  · rw [h]; exact tubeDepth_nonneg G D q

lemma exists_mem_tubeDomain_of_depth_ne_zero (D : TubeFace) (u : ComplexTwoSpace) (hne : c.depth D u ≠ 0) :
    ∃ p ∈ tubeDomain c.parameters D, tubeChart c.parameters D p = u ∧ c.initialDepth < tubeLogWeight (depthThreshold c.parameters) D p := by
  rcases depth_eq_zero_or_exists_tubeChart_eq G D u with h | ⟨q, hq, hqu, h⟩
  · exact absurd h hne
  · refine ⟨q, hq, hqu, ?_⟩
    by_contra hle
    exact hne (by rw [h]; exact tubeDepth_eq_zero_of_le (not_lt.1 hle))

lemma exists_mem_deepLocus_of_depth_ge (D : TubeFace) (u : ComplexTwoSpace) (hb : 2 * c.initialDepth + 3 ≤ c.depth D u) : ∃ p ∈ c.deepLocus D, tubeChart c.parameters D p = u := by
  have h03 := G.constantBounds.three_le_depthThreshold; have h01 := G.constantBounds.two_mul_depthThreshold_add_two_le
  rcases depth_eq_zero_or_exists_tubeChart_eq G D u with h | ⟨q, hq, hqu, h⟩
  · rw [h] at hb; linarith
  · obtain ⟨h1, h2, h3⟩ := ne_zero_and_snd_ne_one_of_mem_tubeDomain hq
    refine ⟨q, ⟨h1, h2, h3, ?_⟩, hqu⟩
    by_contra hle
    have hle' := not_lt.1 hle
    have hg := tubeLogWeight_sub_le_add_one_or_neg D q (s0' := depthThreshold c.parameters) (s1 := c.initialDepth) (by linarith)
    have hm := tubeDepth_le_max_zero G D q
    rw [h] at hb
    rcases hg with hg | hg
    · have : max 0 (tubeLogWeight c.initialDepth D q) ≤ 2 * c.initialDepth + 2 := max_le (by linarith) (by linarith)
      linarith
    · linarith
end
