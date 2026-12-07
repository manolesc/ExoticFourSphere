import MonopoleEquations.CollarDepthCharts.PiecewiseDepthHeightBounds

open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient Complex MonopoleEquations.PiecewiseDepth

noncomputable section

namespace MonopoleEquations.BubbleGluing

theorem baseHeightSpec_holds [Fact DepthFunctionProperties] [Fact ParameterBoundsHold] : BaseHeightSpec := by
  have hD := (Fact.out : DepthFunctionProperties)
  have hPP := (Fact.out : ParameterBoundsHold)
  unfold BaseHeightSpec EventuallyForAllGluings
  filter_upwards [hD] with c hc
  refine ⟨2 * |c.initialDepth| + 2000, by linarith [abs_nonneg c.initialDepth], ?_⟩
  filter_upwards [eventually_ge_atTop (max (1000 * c.parameters.neckLength) (2 * |c.initialDepth| + 2))] with L hL
  intro g hk hgL be hbe
  have hadm : g.IsAdmissible := ⟨hk ▸ hc.1, by rw [hk, hgL]; exact le_of_max_le_left hL⟩
  have hP := hPP g hadm
  have hs0 : 0 < depthThreshold c.parameters := by
    obtain ⟨-, hc0, hc1⟩ := hP.tubeRadius_bounds
    rw [hk] at hc0 hc1
    have h10 : 1 < 10 / c.parameters.cutoffRadius := by rw [lt_div_iff₀ hc0]; linarith
    have := Real.log_pos h10
    unfold depthThreshold; linarith
  have hs1 : 2 ≤ c.initialDepth := by linarith [hc.2.1]
  have habs : |c.initialDepth| = c.initialDepth := abs_of_nonneg (by linarith)
  rw [habs] at hL ⊢
  have H : DepthConditions c g := ⟨hP, hs1, by rw [hgL]; exact le_of_max_le_right hL⟩
  refine ⟨fun j z hz => piecewiseDepth_eq_of_mem_sheetRegion H hz, fun j k z hz => piecewiseDepth_eq_of_mem_latticeDiskRegion H hz,
    fun z hz => (contDiffAt_piecewiseDepth H hbe hz).contDiffWithinAt, fun z hz => ?_⟩
  rcases hbe.mem_sheetRegion_or_mem_latticeDiskRegion z hz with ⟨j, hj⟩ | ⟨j, k, hjk⟩
  · exact ⟨piecewiseDepth_add_torusLattice H hbe hz, heightExcess_bounds_of_mem_sheetRegion H hbe hj⟩
  · exact ⟨piecewiseDepth_add_torusLattice H hbe hz, heightExcess_bounds_of_mem_latticeRegion H hbe hjk⟩

instance instFactBaseHeightSpec [Fact DepthFunctionProperties] [Fact ParameterBoundsHold] : Fact BaseHeightSpec :=
  ⟨baseHeightSpec_holds⟩

end MonopoleEquations.BubbleGluing
