import MonopoleEquations.RoundFourSphere.ParallelTransportGaugeTransform
open Set
noncomputable section
namespace MonopoleEquations

open ParallelTransportEquation in
theorem parallelTransportProperties : OrderedExponentialProperties := by
  intro r s b hb
  obtain ⟨T0, hT0⟩ := exists_isParallelTransportSolution hb
  refine ⟨⟨T0, hT0⟩, fun T hT => ⟨parallelTransport_eq_of_isParallelTransportSolution hT, mem_unitary_of_isParallelTransportSolution hT, fun T' hT' => eqOn_of_isParallelTransportSolution hT hT',
    fun φ φ' hφ _ hd => parallelTransport_eq_of_isParallelTransportSolution (isParallelTransportSolution_comp hT φ φ' hφ hd)⟩, fun b' hbb' => ?_, fun b' hb' => ?_, ?_,
    fun g g' hg _ => ?_⟩
  · have : IsParallelTransportSolution b = IsParallelTransportSolution b' := by
      funext T; apply propext; unfold IsParallelTransportSolution
      constructor <;> rintro ⟨h0, h1⟩ <;> refine ⟨h0, fun σ hσ => ?_⟩
      · rw [← hbb' hσ]; exact h1 σ hσ
      · rw [hbb' hσ]; exact h1 σ hσ
    unfold parallelTransport; rw [this]
  · obtain ⟨S, hS⟩ := exists_isParallelTransportSolution hb'
    rw [parallelTransport_eq_of_isParallelTransportSolution hT0, parallelTransport_eq_of_isParallelTransportSolution hS]; exact norm_sub_le_integral_norm_sub hb hb' hT0 hS
  · exact parallelTransport_eq_of_isParallelTransportSolution (T := fun _ => 1) ⟨rfl, fun σ _ => by
      simpa using hasDerivWithinAt_const σ (Icc (0 : ℝ) 1) (1 : GaugeAmbientAlgebra r s)⟩
  · rw [parallelTransport_eq_of_isParallelTransportSolution hT0]; exact parallelTransport_eq_of_isParallelTransportSolution (isParallelTransportSolution_gaugeTransform hT0 g g' hg)

instance instFactTraceProperties : Fact OrderedExponentialProperties := ⟨parallelTransportProperties⟩

end MonopoleEquations
