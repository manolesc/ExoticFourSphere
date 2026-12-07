import MonopoleEquations.RadialAndCylinderGauges.ImaginaryUnitGaugeShift
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations GaugeEquivalentConfigurations

theorem coverIntertwinerDescends_of_properties [Fact CylinderCoverProperties] [Fact WeightedVariationCharacterization] [Fact GaugeStabilizerRigidity] [Fact FreeActionNearOrbit] [Fact BasePointOrbitFree]
    [Fact ActionKernelProperties] [Fact GaugeActionCoordFormulas] [Fact CylinderChartProperties] [Fact FrameChangeActionProperties] : CoverIntertwinerDescends := by
  intro τ hτ y y' c c' G hc hc' hG hGc
  obtain ⟨γ0, hγ0, hlim⟩ := exists_actionKernel_mul_tendsto_one hτ hc hc' hG hGc
  have hper := mul_imaginaryUnitGauge_eq_mul_add_piMulI hτ hc hc' hG hGc hγ0 hlim
  obtain ⟨-, hcover, -, hP4, hP5, -⟩ := (Fact.out : CylinderCoverProperties)
  obtain ⟨-, -, h3, -⟩ := (Fact.out : ActionKernelProperties)
  have hG1 : IsSmoothUnitaryGauge Set.univ (fun w => γ0 * G w) := isSmoothUnitaryGauge_mul (isSmoothUnitaryGauge_const hγ0.1 _) hG
  obtain ⟨hgOm, hgZ, hglog⟩ := hP4 _ hG1 hper
  refine ⟨γ0, hγ0, fun z => γ0 * G (Complex.log z), hgOm, hgZ, fun w => hglog w, ?_, ?_⟩
  · intro z hz
    have hcs := (((Fact.out : WeightedVariationCharacterization) τ hτ).2.2 y c hc).1
    have e := hP5 τ hτ _ c hgOm hcs
    have e2 : (fun w => γ0 * G (Complex.log (Complex.exp w))) = fun w => γ0 * G w :=
      funext fun w => hglog w
    have e3 : toCylinderFrame (planarGaugeAction (warpedMetric τ) (fun z => γ0 * G (Complex.log z)) c) = toCylinderFrame c' :=
      e.trans ((congrArg (fun k => planarGaugeAction (cylinderMetric τ) k (toCylinderFrame c)) e2).trans
        ((funext fun w => (h3 γ0 hγ0).2.2.2.2.2.2.2.2 (cylinderMetric τ) G (toCylinderFrame c) w).trans hGc.symm))
    rw [← (hcover c').1 z hz, ← e3, (hcover _).1 z hz]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨S, hS⟩ := hlim (ε / 2) (by linarith)
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap, eventually_atTop]
    refine ⟨Real.exp S + 1, fun b hb z hz => ?_⟩
    rw [dist_eq_norm]
    have hzS : S < (Complex.log z).re := by
      rw [Complex.log_re, hz]
      exact (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos S])).2 (by linarith)
    exact lt_of_le_of_lt (hS _ hzS) (by linarith)

instance instFactCoverIntertwinerDescends
    [Fact CylinderCoverProperties] [Fact WeightedVariationCharacterization] [Fact GaugeStabilizerRigidity] [Fact FreeActionNearOrbit] [Fact BasePointOrbitFree]
    [Fact ActionKernelProperties] [Fact GaugeActionCoordFormulas] [Fact CylinderChartProperties] [Fact FrameChangeActionProperties] : Fact CoverIntertwinerDescends := ⟨coverIntertwinerDescends_of_properties⟩

end MonopoleEquations
