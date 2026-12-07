import MonopoleEquations.GaugeRepresentations.SliceMapLinearization
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open SliceMap

theorem localSliceCoordinates_of_unitaryChartSmoothLocalInverse [Fact UnitaryChartSmoothLocalInverse] : ExistsLocalSliceChart := by
  intro r s V _ _ _ P v₀ hP hinj
  obtain ⟨hcs, hc0, -, hcd, -⟩ := (Fact.out : UnitaryChartSmoothLocalInverse) r s
  have hd : HasFDerivAt (sliceMap P v₀) (sliceLinearizationEquiv P v₀ hinj : InfinitesimalGaugeAlgebra r s × orbitNormalSpace P v₀ →L[ℝ] V) 0 := by
    rw [coe_sliceLinearizationEquiv]; exact hasFDerivAt_sliceMap P v₀ hP hc0 hcd
  obtain ⟨ε, g, hε, hgs, hg0, hfg, hinjOn⟩ := exists_contDiffOn_rightInverse_injOn_ball (contDiff_sliceMap P v₀ hP hcs) hd
  rw [sliceMap_zero P v₀ hP hc0] at hgs hg0 hfg
  refine ⟨ε, fun v => (g v).1, fun v => ((g v).2 : V), hε, contDiff_fst.comp_contDiffOn hgs,
    ((orbitNormalSpace P v₀).subtypeL.contDiff.comp contDiff_snd).comp_contDiffOn hgs, by simp [hg0],
    by simp [hg0], ?_, ?_⟩
  · intro v hv
    exact ⟨(mem_orbitNormalSpace_iff P v₀ _).1 (g v).2.2, hfg v hv⟩
  · intro η η' ψ ψ' hη hη' hψ hψ' hψn hψn' h
    have m1 : ((η, ⟨ψ, (mem_orbitNormalSpace_iff P v₀ ψ).2 hψ⟩) : InfinitesimalGaugeAlgebra r s × orbitNormalSpace P v₀) ∈ Metric.ball 0 ε := by
      rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt hη hψn
    have m2 : ((η', ⟨ψ', (mem_orbitNormalSpace_iff P v₀ ψ').2 hψ'⟩) : InfinitesimalGaugeAlgebra r s × orbitNormalSpace P v₀) ∈ Metric.ball 0 ε := by
      rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt hη' hψn'
    have e := hinjOn m1 m2 h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
    exact e

instance instFactLocalSliceCoordinates [Fact UnitaryChartSmoothLocalInverse] : Fact ExistsLocalSliceChart := ⟨localSliceCoordinates_of_unitaryChartSmoothLocalInverse⟩

end MonopoleEquations
