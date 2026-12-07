import MonopoleEquations.QuotientGluingModel.ChartLocalDiffeomorphisms
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorChartSurjectivity

theorem expNegDepth_ne_zero_and_expNegTwoThirdsDepth_ne_zero (g : GluingData) : (g.expNegDepth : ℂ) ≠ 0 ∧ (g.expNegTwoThirdsDepth : ℂ) ≠ 0 :=
  ⟨by exact_mod_cast (Real.exp_pos _).ne', by exact_mod_cast (Real.exp_pos _).ne'⟩

theorem isSmoothLocalDiffeomorphAt_sectors_chart_of_mem_endDomain [Fact FourManifoldQuotient.LocalDiffeomorphCriteria] (g : GluingData) (i : Fin 6) (p : ComplexTwoSpace) (h : (g.sectors i).chart p ∈ g.endDomain) :
    IsSmoothLocalDiffeomorphAt (g.sectors i).chart p := by
  obtain ⟨hq, hQ⟩ := expNegDepth_ne_zero_and_expNegTwoThirdsDepth_ne_zero g
  obtain ⟨h1, h2, -⟩ := h
  fin_cases i
  · exact isSmoothLocalDiffeomorphAt_div_localCoordAtOne g.expNegTwoThirdsDepth hQ p (fun e => h2 (by show localCoordAtOne p.2 / (g.expNegTwoThirdsDepth : ℂ) = 0; rw [e, zero_div]))
  · exact isSmoothLocalDiffeomorphAt_monomialChart_transitionAtZero g.expNegDepth g.expNegTwoThirdsDepth hq hQ p h1 h2
  · exact isSmoothLocalDiffeomorphAt_conjChart_transitionAtZero g.expNegDepth g.expNegTwoThirdsDepth hq hQ p h1 h2
  · exact isSmoothLocalDiffeomorphAt_div_localCoordAtOne g.expNegTwoThirdsDepth hQ p (fun e => h2 (by show localCoordAtOne p.2 / (g.expNegTwoThirdsDepth : ℂ) = 0; rw [e, zero_div]))
  · exact isSmoothLocalDiffeomorphAt_conjMonomialChart_transitionAtZero g.expNegDepth g.expNegTwoThirdsDepth hq hQ p h1 h2
  · exact isSmoothLocalDiffeomorphAt_chart_transitionAtInfinity g.expNegDepth g.expNegTwoThirdsDepth hq hQ p h1 h2

theorem isOpen_tube [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] (g : GluingData) (hadm : g.IsAdmissible) (D : TubeFace) : IsOpen (tube g.params D) := by
  have S := (Fact.out : MonopoleEquations.BubbleGluing.TubeStripPropertiesHold) g hadm
  rw [← S.image_normalizedTubeChart]; exact S.isOpen_image_normalizedTubeChart D _ (S.isOpen_normalizedTubeDomain D) subset_rfl

theorem exists_isSmoothLocalDiffeomorphAt_sectorGluing [Fact FourManifoldQuotient.LocalDiffeomorphCriteria] [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.TopologicalPropertiesHold] (g : GluingData) (hadm : g.IsAdmissible)
    (a b : LabeledPiece × ComplexTwoSpace) (h : g.SectorGluing a b) :
    ∃ φ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt φ a.2 ∧ φ a.2 = b.2 ∧ ∀ᶠ u in 𝓝 a.2, g.SectorGluing (a.1, u) (b.1, φ u) := by
  obtain ⟨ia, u⟩ := a
  obtain ⟨ib, κ⟩ := b
  obtain ⟨i, ha1, hb1, hfl, hMt, hKd, hT', p, hp, hpu, hκ⟩ := h
  simp only at hpu hκ hMt hKd hT' ⊢
  subst hpu hκ
  have Tp := (Fact.out : MonopoleEquations.BubbleGluing.TopologicalPropertiesHold) g hadm
  have oM : IsOpen g.middleDomain := Tp.isOpen_pieceDomain (.middle, false)
  have oK : IsOpen g.endDomain := Tp.isOpen_pieceDomain (.firstEnd, false)
  obtain ⟨hdo, -, -, hloc⟩ := hadm.1.tubesAreOpenCharts (g.sectors i).chartFace
  have hf := hloc p hp
  have hc := isSmoothLocalDiffeomorphAt_sectors_chart_of_mem_endDomain g i p hKd
  have h2 : hf.localInverse (tubeChart g.params (g.sectors i).chartFace p) = p :=
    hf.localInverse_left_inv hf.localInverse_mem_target
  have hφ : IsSmoothLocalDiffeomorphAt ((g.sectors i).chart ∘ hf.localInverse) (tubeChart g.params (g.sectors i).chartFace p) := by
    have h1 := hf.localInverse_isLocalDiffeomorphAt
    rw [← h2] at hc
    exact h1.comp (hg := hc)
  refine ⟨(g.sectors i).chart ∘ hf.localInverse, hφ, by simp [h2], ?_⟩
  have cψ : ContinuousAt hf.localInverse (tubeChart g.params (g.sectors i).chartFace p) :=
    hf.localInverse_contMDiffAt.continuousAt
  have cφ : ContinuousAt ((g.sectors i).chart ∘ hf.localInverse) (tubeChart g.params (g.sectors i).chartFace p) :=
    hφ.contMDiffAt.continuousAt
  have e1 : ∀ᶠ v in 𝓝 (tubeChart g.params (g.sectors i).chartFace p), v ∈ g.middleDomain :=
    oM.mem_nhds hMt
  have e2 : ∀ᶠ v in 𝓝 (tubeChart g.params (g.sectors i).chartFace p), ((g.sectors i).chart ∘ hf.localInverse) v ∈ g.endDomain :=
    cφ.preimage_mem_nhds (oK.mem_nhds (by simpa [h2] using hKd))
  have e3 : ∀ᶠ v in 𝓝 (tubeChart g.params (g.sectors i).chartFace p), v ∈ tube g.params (g.sectors i).adjacentFace :=
    (isOpen_tube g hadm _).mem_nhds hT'
  have e4 : ∀ᶠ v in 𝓝 (tubeChart g.params (g.sectors i).chartFace p), hf.localInverse v ∈ tubeDomain g.params (g.sectors i).chartFace :=
    cψ.preimage_mem_nhds (hdo.mem_nhds (by rw [h2]; exact hp))
  have e5 := hf.localInverse_eventuallyEq_right
  filter_upwards [e1, e2, e3, e4, e5] with v hv₁ hv₂ hv₃ hv₄ hv₅
  exact ⟨i, ha1, hb1, hfl, hv₁, hv₂, hv₃, hf.localInverse v, hv₄, hv₅, rfl⟩

theorem exists_isSmoothLocalDiffeomorphAt_sectorGluing_symm [Fact FourManifoldQuotient.LocalDiffeomorphCriteria] [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.TopologicalPropertiesHold] (g : GluingData) (hadm : g.IsAdmissible)
    (a b : LabeledPiece × ComplexTwoSpace) (h : g.SectorGluing b a) :
    ∃ φ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt φ a.2 ∧ φ a.2 = b.2 ∧ ∀ᶠ u in 𝓝 a.2, g.SectorGluing (b.1, φ u) (a.1, u) := by
  obtain ⟨ia, κ⟩ := a
  obtain ⟨ib, u⟩ := b
  obtain ⟨i, ha1, hb1, hfl, hMt, hKd, hT', p, hp, hpu, hκ⟩ := h
  simp only at hpu hκ hMt hKd hT' ⊢
  subst hpu hκ
  have Tp := (Fact.out : MonopoleEquations.BubbleGluing.TopologicalPropertiesHold) g hadm
  have oM : IsOpen g.middleDomain := Tp.isOpen_pieceDomain (.middle, false)
  have oK : IsOpen g.endDomain := Tp.isOpen_pieceDomain (.firstEnd, false)
  obtain ⟨hdo, -, -, hloc⟩ := hadm.1.tubesAreOpenCharts (g.sectors i).chartFace
  have hf := hloc p hp
  have hc := isSmoothLocalDiffeomorphAt_sectors_chart_of_mem_endDomain g i p hKd
  have h2 : hc.localInverse ((g.sectors i).chart p) = p :=
    hc.localInverse_left_inv hc.localInverse_mem_target
  have hφ : IsSmoothLocalDiffeomorphAt (tubeChart g.params (g.sectors i).chartFace ∘ hc.localInverse) ((g.sectors i).chart p) := by
    have h1 := hc.localInverse_isLocalDiffeomorphAt
    rw [← h2] at hf
    exact h1.comp (hg := hf)
  refine ⟨tubeChart g.params (g.sectors i).chartFace ∘ hc.localInverse, hφ, by simp [h2], ?_⟩
  have cψ : ContinuousAt hc.localInverse ((g.sectors i).chart p) :=
    hc.localInverse_contMDiffAt.continuousAt
  have cφ : ContinuousAt (tubeChart g.params (g.sectors i).chartFace ∘ hc.localInverse) ((g.sectors i).chart p) :=
    hφ.contMDiffAt.continuousAt
  have e1 : ∀ᶠ v in 𝓝 ((g.sectors i).chart p), (tubeChart g.params (g.sectors i).chartFace ∘ hc.localInverse) v ∈ g.middleDomain :=
    cφ.preimage_mem_nhds (oM.mem_nhds (by simpa [h2] using hMt))
  have e2 : ∀ᶠ v in 𝓝 ((g.sectors i).chart p), v ∈ g.endDomain :=
    oK.mem_nhds hKd
  have e3 : ∀ᶠ v in 𝓝 ((g.sectors i).chart p),
      (tubeChart g.params (g.sectors i).chartFace ∘ hc.localInverse) v ∈ tube g.params (g.sectors i).adjacentFace :=
    cφ.preimage_mem_nhds ((isOpen_tube g hadm _).mem_nhds (by simpa [h2] using hT'))
  have e4 : ∀ᶠ v in 𝓝 ((g.sectors i).chart p), hc.localInverse v ∈ tubeDomain g.params (g.sectors i).chartFace :=
    cψ.preimage_mem_nhds (hdo.mem_nhds (by rw [h2]; exact hp))
  have e5 := hc.localInverse_eventuallyEq_right
  filter_upwards [e1, e2, e3, e4, e5] with v hv₁ hv₂ hv₃ hv₄ hv₅
  exact ⟨i, ha1, hb1, hfl, hv₁, hv₂, hv₃, hc.localInverse v, hv₄, rfl, hv₅.symm⟩

end MonopoleEquations.SectorChartSurjectivity
