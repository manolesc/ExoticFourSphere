import MonopoleEquations.ControlledCharts.ControlledChartEstimates
import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivBasic
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Filter
noncomputable section
namespace MonopoleEquations.BubbleGluing.NeckCharts

theorem continuousAt_complexSecondDeriv {u : ℝ → RealFourSpace → ℝ} {z : ℝ × RealFourSpace} (h : IsSmoothNear (fun z : ℝ × RealFourSpace => u z.1 z.2) z) :
    ContinuousAt (fun z : ℝ × RealFourSpace => complexSecondDeriv (u z.1) z.2) z := by
  have step : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → RealFourSpace → F},
      IsSmoothNear (fun z : ℝ × RealFourSpace => f z.1 z.2) z → IsSmoothNear (fun z : ℝ × RealFourSpace => fderiv ℝ (f z.1) z.2) z := by
    intro F _ _ f hf
    refine hf.mono fun y hy => ?_
    refine ContDiffAt.fderiv (n := ∞) (f := fun (z : ℝ × RealFourSpace) x => f z.1 x) (g := Prod.snd) ?_ contDiffAt_snd
      (le_of_eq rfl)
    exact ContDiffAt.comp (g := fun z : ℝ × RealFourSpace => f z.1 z.2) (f := fun w : (ℝ × RealFourSpace) × RealFourSpace => (w.1.1, w.2)) _ hy
      (by fun_prop)
  simp only [SecondDerivComplexStructure.complexSecondDeriv_eq]
  exact SecondDerivComplexStructure.complexLinearPartCLM.continuous.continuousAt.comp
    (step (f := fun t => fderiv ℝ (u t)) (step h)).self_of_nhds.continuousAt

theorem exists_bound_coframe_volumeDensity_potentialFrame [Fact InverseSqrtProperties] {u : ℝ → RealFourSpace → ℝ} {K : Set RealFourSpace} (hK : IsCompact K)
    (hs : ∀ x ∈ K, IsSmoothNear (fun z : ℝ × RealFourSpace => u z.1 z.2) (0, x)) (hp : ∀ x ∈ K, complexSecondDeriv (u 0) x ∈ posDefOperators) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, complexSecondDeriv (u t) x ∈ posDefOperators →
      ‖(potentialFrame (u t)).coframe x‖ ≤ C ∧ 1 ≤ C * (potentialFrame (u t)).volumeDensity x := by
  have IA := (Fact.out : InverseSqrtProperties)
  let h : ℝ × RealFourSpace → ℝ := fun z => ‖inverseSqrt (complexSecondDeriv (u z.1) z.2) * complexSecondDeriv (u z.1) z.2‖ + |(inverseSqrt (complexSecondDeriv (u z.1) z.2)).det|
  have hc : ∀ x ∈ K, ContinuousAt h (0, x) := fun x hx => by
    have c1 := continuousAt_complexSecondDeriv (hs x hx)
    have c2 : ContinuousAt (fun z : ℝ × RealFourSpace => inverseSqrt (complexSecondDeriv (u z.1) z.2)) (0, x) :=
      ContinuousAt.comp (f := fun z : ℝ × RealFourSpace => complexSecondDeriv (u z.1) z.2)
        (IA.invSqrt_spec.1.continuousOn.continuousAt (IA.isOpen_posSymmPart.mem_nhds (hp x hx).2)) c1
    exact (c2.mul c1).norm.add (ContinuousLinearMap.continuous_det.continuousAt.comp c2).abs
  obtain ⟨B, hB⟩ := hK.bddAbove_image (f := fun x => h (0, x)) fun x hx =>
    (ContinuousAt.comp (f := fun x : RealFourSpace => ((0 : ℝ), x)) (hc x hx) (by fun_prop)).continuousWithinAt
  refine ⟨max 1 (B + 1), le_max_left _ _, ?_⟩
  refine (hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun t x => h (t, x) < B + 1)
    fun x hx => (hc x hx).eventually_lt continuousAt_const (by linarith [hB ⟨x, hx, rfl⟩])).mono
    fun t ht x hx pos => ?_
  have k := (ht x hx).le.trans (le_max_right 1 _)
  obtain ⟨-, d0, -, inv, -⟩ := IA.isInvertible_invSqrt_of_mem _ pos
  simp only [h] at k
  refine ⟨?_, ?_⟩
  · rw [Frame.coframe, potentialFrame, inv]; linarith [abs_nonneg (inverseSqrt (complexSecondDeriv (u t) x)).det]
  · rw [Frame.volumeDensity, potentialFrame, ← div_eq_mul_inv, le_div_iff₀ (abs_pos.mpr d0.ne')]
    linarith [norm_nonneg (inverseSqrt (complexSecondDeriv (u t) x) * complexSecondDeriv (u t) x)]

def _root_.MonopoleEquations.LocalOrientationReversingLoop.mono {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {I : Type} {F : LocalFrameSystem X I} {Ω : Set X}
    {s : ℝ} {ζ : X → ℝ} {K₀ K : Set RealFourSpace} {C l C' l' : ℝ} (Λ : LocalOrientationReversingLoop F Ω s ζ K₀ K C l) (h : C ≤ C')
    (h' : C / l ≤ C' / l') : LocalOrientationReversingLoop F Ω s ζ K₀ K C' l' :=
  have m : ∀ {a b : ℝ} (μ : MeasureTheory.Measure RealFourSpace), a ≤ b → ENNReal.ofReal a • μ ≤ ENNReal.ofReal b • μ :=
    fun μ hab => MeasureTheory.Measure.le_iff'.mpr fun T => by
      simp only [MeasureTheory.Measure.smul_apply, smul_eq_mul]; gcongr
  { Λ with
    central_bounds := fun z hz => ⟨(Λ.central_bounds z hz).1, (Λ.central_bounds z hz).2.1.trans h, (Λ.central_bounds z hz).2.2.trans
      (mul_le_mul_of_nonneg_right h (by unfold Frame.volumeDensity; positivity))⟩
    lineFamily_mem_and_cutoff_eq_one := fun t ht y => ⟨(Λ.lineFamily_mem_and_cutoff_eq_one t ht y).1, (Λ.lineFamily_mem_and_cutoff_eq_one t ht y).2.1, (Λ.lineFamily_mem_and_cutoff_eq_one t ht y).2.2.trans h⟩
    map_lineFamily_le := Λ.map_lineFamily_le.trans (m _ h')
    map_startSlab_le := Λ.map_startSlab_le.trans (m _ h)
    map_endSlab_le := Λ.map_endSlab_le.trans (m _ h) }
end MonopoleEquations.BubbleGluing.NeckCharts
