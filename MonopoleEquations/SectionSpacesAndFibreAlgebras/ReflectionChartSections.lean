import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ReflectionDegreeFlip

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem exists_smoothSections_apply_eq [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [FiniteDimensional ℝ W]
    (hC : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a)
    (v : W) : ∃ s : κ.smoothSections, s.1 a x = v := by
  have hA : TransitionCocycle.SmoothSectionCalculus G κ κ := hC G κ κ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_chartTarget a) x hx
  let f : ContDiffBump x := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hKU : Metric.closedBall x (ε / 2) ⊆ 𝒜.chartTarget a := fun y hy =>
    hball (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith))
  obtain ⟨s, hs, hsa, -⟩ := hA.exists_isSmoothSection_extend_zero hκ a (u := fun y => f y • v) (K := Metric.closedBall x (ε / 2))
    ((f.contDiff.smul contDiff_const).contDiffOn) (isCompact_closedBall x _) hKU (fun y _ hy => by
      have h0 : f y = 0 := f.zero_of_le_dist (by
        have := Metric.mem_closedBall.not.1 hy
        show ε / 2 ≤ dist y x
        linarith)
      simp [h0])
  refine ⟨⟨𝒜.indicatorTarget s, hA.isSmoothSection_indicatorTarget hs, fun b y hy => by simp [FiniteAtlas.indicatorTarget, hy]⟩, ?_⟩
  show 𝒜.indicatorTarget s a x = v
  have h1 : f x = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  simp [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx, hsa hx, h1]

end

theorem toCompletedLevel_ne_zero {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) {s : S} (h : s ≠ 0) :
    σ.toCompletedLevel k s ≠ 0 := by
  intro h0
  apply h
  have h1 : ((↑) : σ.Level k → UniformSpace.Completion (σ.Level k)) (show σ.Level k from s) =
      ((↑) : σ.Level k → UniformSpace.Completion (σ.Level k)) 0 := by
    rw [UniformSpace.Completion.coe_zero]; exact h0
  exact UniformSpace.Completion.coe_injective (σ.Level k) h1

end ReflectionDegreeFlip
end MonopoleEquations
