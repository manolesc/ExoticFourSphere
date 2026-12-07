import MonopoleEquations.ControlledCharts.TubeGluingFrameInvertibility
open scoped ContDiff Topology Real RealInnerProductSpace Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeGluingMaps
open MonopoleEquations.BubbleGluing

theorem continuousAt_of_isSmoothLocalDiffeomorphAt {f : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt f p) : ContinuousAt f p := by
  obtain ⟨Φ, hp, hEq⟩ := h
  have hc : ContinuousOn Φ Φ.source := Φ.contMDiffOn_toFun.continuousOn
  have h1 : ContinuousAt Φ p := hc.continuousAt (Φ.open_source.mem_nhds hp)
  refine h1.congr ?_
  filter_upwards [Φ.open_source.mem_nhds hp] with y hy
  exact (hEq hy).symm

theorem mem_tubeStrip_fifty_of_mem_tubeStrip_one (g : GluingData) (D : TubeFace) {q : ComplexTwoSpace} (h : q ∈ g.tubeStrip D 1) : q ∈ g.tubeStrip D 50 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by linarith [h.2.2.2.2.1], h.2.2.2.2.2⟩

theorem mem_domain_and_middleDomain_of_mem_tubeStrip (g : GluingData) (hMA : g.MiddleDomainProperties) (D : TubeFace) {q : ComplexTwoSpace} (h : q ∈ g.tubeStrip D 1) :
    q ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D q ∈ g.middleDomain :=
  (hMA.mem_middleDomain_iff_mem_tubeStrip D q (by linarith [h.2.2.2.2.1])).mpr (mem_tubeStrip_fifty_of_mem_tubeStrip_one g D h)

theorem mem_tubeStrip_one_of_scaledLogNorm_lt_one (g : GluingData) (hMA : g.MiddleDomainProperties) (D : TubeFace) {q : ComplexTwoSpace} (h1 : q ∈ g.normalizedTubeDomain D) (h2 : g.normalizedTubeChart D q ∈ g.middleDomain)
    (h3 : g.scaledLogNorm q.1 < 1) : q ∈ g.tubeStrip D 1 := by
  have h := (hMA.mem_middleDomain_iff_mem_tubeStrip D q (by linarith)).mp ⟨h1, h2⟩
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h3, h.2.2.2.2.2⟩

theorem eventually_exists_mem_tubeStrip_chart_eq (c : ConstantChoice) (g : GluingData) (hk : g.params = c.parameters) (hN : g.FromNormalizedProperties) (hSA : g.NormalizedTubeChartProperties) (hMA : g.MiddleDomainProperties)
    {D D' : TubeFace} {mWn Hw gi : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1)
    (hmaps : ∀ q ∈ g.tubeStrip D 1, g.fromNormalized D' (mWn q) = Hw (g.fromNormalized D q))
    (hgl : ∀ᶠ y in 𝓝 (g.fromNormalized D p), gi (tubeChart c.parameters D y) = y) :
    ∀ᶠ u in 𝓝 (g.normalizedTubeChart D p), ∃ q ∈ g.tubeStrip D 1, g.normalizedTubeChart D q = u ∧
      (tubeChart c.parameters D' ∘ Hw ∘ gi) u = g.normalizedTubeChart D' (mWn q) := by
  have hc : ContinuousAt (g.fromNormalized D) p := continuousAt_of_isSmoothLocalDiffeomorphAt (hN.isSmoothLocalDiffeomorphAt_fromNormalized D p hp.1 hp.2.1 hp.2.2.1)
  set N : Set ComplexTwoSpace := {q | q ∈ g.tubeStrip D 1 ∧ gi (tubeChart c.parameters D (g.fromNormalized D q)) = g.fromNormalized D q} with hNdef
  have hNn : N ∈ 𝓝 p := by
    have h1 : g.tubeStrip D 1 ∈ 𝓝 p := (hSA.isOpen_tubeStrip D 1).mem_nhds hp
    have h2 : ∀ᶠ q in 𝓝 p, gi (tubeChart c.parameters D (g.fromNormalized D q)) = g.fromNormalized D q := hc.tendsto.eventually hgl
    filter_upwards [h1, h2] with q hq1 hq2
    exact ⟨hq1, hq2⟩
  have hWo : IsOpen (interior N) := isOpen_interior
  have hWsub : interior N ⊆ g.normalizedTubeDomain D := fun q hq => (mem_domain_and_middleDomain_of_mem_tubeStrip g hMA D (interior_subset hq).1).1
  have hpW : p ∈ interior N := mem_interior_iff_mem_nhds.mpr hNn
  have himg : IsOpen (g.normalizedTubeChart D '' interior N) := hSA.isOpen_image_normalizedTubeChart D _ hWo hWsub
  filter_upwards [himg.mem_nhds (mem_image_of_mem _ hpW)] with u hu
  obtain ⟨q, hqW, rfl⟩ := hu
  have hq := interior_subset hqW
  refine ⟨q, hq.1, rfl, ?_⟩
  simp only [Function.comp, GluingData.normalizedTubeChart, hk] at hq ⊢
  rw [hq.2, hmaps q hq.1]

end MonopoleEquations.TubeGluingMaps
