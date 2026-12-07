import MonopoleEquations.CuspNeckDensities.LogPoleBumpTraceSecondDeriv
import MonopoleEquations.CuspNeckDensities.LatticeBumpSumLogGrowth
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.LatticeLogPoleBumps

theorem latticeBumpSumProperties_holds [Fact TraceSecondDerivRules] : LatticeBumpSumProperties := by
  have hL : TraceSecondDerivRules := Fact.out
  intro ψ R hψ hR
  refine ⟨isOpen_latticeBumpSumDomain, contDiffOn_latticeBumpSum hψ hR, fun z hz => ⟨isSmoothNear_logPoleBump_of_ne_zero hψ R hz, (traceSecondDeriv_logPoleBump_nonneg_and_pos hL hψ R hz).1,
    (traceSecondDeriv_logPoleBump_nonneg_and_pos hL hψ R hz).2, logPoleBump_eq_zero_of_le_norm hψ hR⟩, fun e₁ e₂ p hb => ⟨fun z m => latticeBumpSum_add_latticePoint e₁ e₂ p z m,
    fun z => latticeBumpSum_neg e₁ e₂ p z, fun z => latticeBumpSum_conj e₁ e₂ p z,
    fun e₁' e₂' hr h' => latticeBumpSum_eq_of_range_latticePoint_eq p hb h' hr, fun z hz => ⟨latticeBumpSum_nonneg hψ e₁ e₂ p z,
      (traceSecondDeriv_latticeBumpSum_nonneg_and_ge_term hL hψ hR hz).1, (traceSecondDeriv_latticeBumpSum_nonneg_and_ge_term hL hψ hR hz).2, latticeBumpSum_eq_zero_of_le_norm hψ hR⟩,
    fun W s t hW z hz => latticeBumpSum_eq_finset_sum_of_le_norm hψ hR s t (fun m hm => ((hW z hz).2 m).1 hm)
      (fun m hm => ((hW z hz).2 m).2 hm)⟩⟩

instance instFactLatticeBumpSumPropertiesOfTraceSecondDerivRules [Fact TraceSecondDerivRules] : Fact LatticeBumpSumProperties := ⟨latticeBumpSumProperties_holds⟩

theorem latticeBumpSumLogGrowthBound_satisfied : LatticeBumpSumLogGrowthBound := latticeBumpSumLogGrowthBound_holds

instance instFactLatticeBumpSumLogGrowthBound : Fact LatticeBumpSumLogGrowthBound := ⟨latticeBumpSumLogGrowthBound_satisfied⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
