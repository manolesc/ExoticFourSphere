import MonopoleEquations.ControlledCharts.ElementaryQuotientInequalities
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledChartPotentialBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions]
  [Fact ProfileFunctionProperties]

theorem isSmoothNear_basePotential_zero (c : ConstantChoice) (hc : AdmissibleConstants c) (d : TubeFace) (w : ℂ) (h0 : w ≠ 0) (h1 : w ≠ 1) :
    IsSmoothNear (fun w => c.basePotential 0 d w) w := by
  have := hc.basePotential_of_mul_neighbourDepth_lt_one 0 d w le_rfl h0 h1 (fun j => by simp)
  exact isSmoothNear_comp (f := fun w : ℂ => ((0 : ℝ), w)) (g := fun z : ℝ × ℂ => c.basePotential z.1 d z.2)
    (isSmoothNear_of_contDiff (contDiff_const.prodMk contDiff_id) w) this

theorem exists_bounds_and_pos_second_deriv_trace_basePotential (c : ConstantChoice) (hc : AdmissibleConstants c) (K1 : Set ℂ) (hK1 : IsCompact K1) (hK1U : ∀ w ∈ K1, w ≠ 0 ∧ w ≠ 1) :
    ∃ Gmax Bmax c0 : ℝ, 0 ≤ Gmax ∧ 0 ≤ Bmax ∧ 0 < c0 ∧ (∀ d, ∀ w ∈ K1, |rampedDepthCorrection c.initialDepth d w| ≤ Gmax) ∧
      (∀ d j, ∀ w ∈ K1, c.neighbourDepth d j w ≤ Bmax) ∧
      ∀ d, ∀ w ∈ K1, c0 ≤ Laplacian.laplacian (fun w => c.basePotential 0 d w) w := by
  obtain ⟨Gmax, hG0, hG⟩ := exists_abs_le_of_isCompact_of_continuousAt K1 hK1 (fun d w => rampedDepthCorrection c.initialDepth d w) fun d w hw =>
    (hc.isSmoothNear_rampedDepthCorrection d c.initialDepth hc.one_le_initialDepth w (hK1U w hw).1 (hK1U w hw).2).1.self_of_nhds.continuousAt
  obtain ⟨Bmax, hB0, hB⟩ := exists_abs_le_of_isCompact_of_continuousAt (κ := TubeFace × Fin 3) K1 hK1 (fun dj w => c.neighbourDepth dj.1 dj.2 w)
    fun dj w hw => ((hc.isSmoothNear_rampedDepthCorrection dj.1 c.initialDepth hc.one_le_initialDepth w (hK1U w hw).1 (hK1U w hw).2).2 dj.2).self_of_nhds.continuousAt
  set U : Set ℂ := {0}ᶜ ∩ {1}ᶜ with hUdef
  have hU : IsOpen U := isOpen_compl_singleton.inter isOpen_compl_singleton
  have hmem : ∀ w, w ∈ U ↔ w ≠ 0 ∧ w ≠ 1 := fun w => by simp [hUdef]
  have hlap : ∀ d, ∃ c0 : ℝ, 0 < c0 ∧ ∀ w ∈ K1, c0 ≤ Laplacian.laplacian (fun w => c.basePotential 0 d w) w := fun d =>
    exists_pos_le_secondDerivTrace_of_isCompact K1 U hK1 hU (fun w hw => (hmem w).2 (hK1U w hw)) (fun w => c.basePotential 0 d w)
      (fun w hw => isSmoothNear_basePotential_zero c hc d w ((hmem w).1 hw).1 ((hmem w).1 hw).2)
      (fun w hw => hc.sum_second_deriv_basePotential_zero_pos d w (hK1U w hw).1 (hK1U w hw).2)
  choose c0f hc0p hc0 using hlap
  haveI : Nonempty TubeFace := ⟨.vertical⟩
  refine ⟨Gmax, Bmax, Finset.univ.inf' Finset.univ_nonempty c0f, hG0, hB0,
    (Finset.lt_inf'_iff _).2 fun d _ => hc0p d, fun d w hw => hG d w hw,
    fun d j w hw => (le_abs_self _).trans (hB (d, j) w hw),
    fun d w hw => (Finset.inf'_le _ (Finset.mem_univ d)).trans (hc0 d w hw)⟩

end
end MonopoleEquations.ScaledChartPotentialBounds
