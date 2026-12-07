import MonopoleEquations.CuspNeckDensities.CompactRegionDiscChartInjective
open scoped ContDiff Topology Real ComplexConjugate Interval
open Metric Set Filter Complex FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CompactRegionDiscCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
attribute [local irreducible] LengthIndependentData.complexCoordinate LengthIndependentData.density LengthIndependentData.phaseForm LengthIndependentData.cuspDepthOfData

variable (P : LengthIndependentData)

theorem mem_potentialDomain_of_mem_compactParameterSet (hS : P.StandardHypotheses) (h : IsSmoothCoordinateInverse P) {r b : ℝ}
    (hr : ∀ q ∈ admissibleParameters P b, ∀ ξ ∈ closedBall (0:ℂ) 1, IsGoodDiscRadius P r q ξ) (x : ParameterPoint) (hx : x ∈ compactParameterSet P b) :
    ((x.1.1.1, x.1.2, P.baseBound), discChart P r x.1.1 x.2) ∈ potentialDomain P := by
  obtain ⟨hG, hT⟩ := discChart_mem_densityDomain_of_mem_compactParameterSet P hS hr x hx
  refine ⟨by linarith, ?_, hG⟩
  have htl : 0 < scaleOfModulus P.constants P.baseModulus := by
    have := hS.isAdmissible.one_le_lengthOffset; have := ten_lt_baseModulus P hS; unfold scaleOfModulus; positivity
  show |x.1.1.1| < 2 * scaleOfModulus P.constants P.baseModulus
  rw [abs_of_nonneg hT.1]; linarith [hT.2]

theorem isSmoothNear_densityOfParameters_of_mem_compactParameterSet (hS : P.StandardHypotheses) (h : IsSmoothCoordinateInverse P) {r b : ℝ}
    (hr : ∀ q ∈ admissibleParameters P b, ∀ ξ ∈ closedBall (0:ℂ) 1, IsGoodDiscRadius P r q ξ) (x : ParameterPoint) (hx : x ∈ compactParameterSet P b) :
    IsSmoothNear (densityOfParameters P) ((x.1.1.1, x.1.2), P.complexCoordinate x.1.2 P.baseBound (discChart P r x.1.1 x.2)) := by
  have hdom : IsOpen {p : (ℝ × ℝ) × ℂ | ((p.1.1, p.1.2, P.baseBound), complexCoordinateInv P p.1.2 p.2) ∈ potentialDomain P} :=
    (isOpen_potentialDomain P hS).preimage ((by fun_prop : Continuous fun p : (ℝ × ℝ) × ℂ => (p.1.1, p.1.2, P.baseBound)).prodMk
      (contDiff_complexCoordinateInv_comp P h (by fun_prop) (by fun_prop)).continuous)
  have hin : ((x.1.1.1, x.1.2), P.complexCoordinate x.1.2 P.baseBound (discChart P r x.1.1 x.2)) ∈
      {p : (ℝ × ℝ) × ℂ | ((p.1.1, p.1.2, P.baseBound), complexCoordinateInv P p.1.2 p.2) ∈ potentialDomain P} := by
    show ((x.1.1.1, x.1.2, P.baseBound), complexCoordinateInv P x.1.2 (P.complexCoordinate x.1.2 P.baseBound (discChart P r x.1.1 x.2))) ∈ potentialDomain P
    rw [h.complexCoordinateInv_complexCoordinate]; exact mem_potentialDomain_of_mem_compactParameterSet P hS h hr x hx
  filter_upwards [hdom.mem_nhds hin] with p hp
  exact (contDiffOn_densityOfParameters P hS h).contDiffAt (hdom.mem_nhds hp)

theorem isSmoothNear_comp_complexAffine_snd {F : (ℝ × ℝ) × ℂ → ℝ} (y : ℝ × ℝ) (a c : ℂ) {z : ℂ} (hF : IsSmoothNear F (y, a + c * z)) :
    IsSmoothNear (fun w : ℂ => F (y, a + c * w)) z := by
  have hc : Continuous fun w : ℂ => (y, a + c * w) := by fun_prop
  filter_upwards [hc.continuousAt.tendsto.eventually hF] with w hw
  exact hw.comp w (by fun_prop)

end CompactRegionDiscCharts
end MonopoleEquations
