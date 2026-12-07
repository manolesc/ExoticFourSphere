import MonopoleEquations.RoundFourSphere.ParallelTransportIntegralEquation
import MonopoleEquations.BubblingCompactness.UnitIntervalCurrying
open scoped ContDiff Topology
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ParallelTransportSmoothness
open ParallelTransportIntegralEquation

theorem parallelTransport_eq_eval_linearIntegralEqSolution [Fact OrderedExponentialProperties] {r s : ℕ} (β : C(unitInterval, InfinitesimalGaugeAlgebra r s)) :
    (parallelTransport fun σ => β (projIcc 0 1 zero_le_one σ)) =
      ContinuousMap.evalCLM ℝ (1 : unitInterval) (linearIntegralEqSolution (negToGaugeAlgebraCLM β)) := by
  have hc : ContinuousOn (fun σ => β (projIcc 0 1 zero_le_one σ)) (Icc 0 1) :=
    (β.continuous.comp continuous_projIcc).continuousOn
  have h := ((Fact.out : OrderedExponentialProperties) r s _ hc).2.1 (parallelTransportSolution β) (isParallelTransportSolution_parallelTransportSolution β)
  rw [h.1, parallelTransportSolution, extendToReal_of_mem_Icc _ ⟨zero_le_one, le_rfl⟩]
  rfl

theorem contDiff_parallelTransport [Fact OrderedExponentialProperties] (r s : ℕ) :
    ContDiff ℝ ∞ fun β : C(unitInterval, InfinitesimalGaugeAlgebra r s) => parallelTransport fun σ => β (projIcc 0 1 zero_le_one σ) := by
  have : (fun β : C(unitInterval, InfinitesimalGaugeAlgebra r s) => parallelTransport fun σ => β (projIcc 0 1 zero_le_one σ)) =
      fun β => ContinuousMap.evalCLM ℝ (1 : unitInterval) (linearIntegralEqSolution (negToGaugeAlgebraCLM β)) :=
    funext fun β => parallelTransport_eq_eval_linearIntegralEqSolution β
  rw [this]
  exact (ContinuousMap.evalCLM ℝ (1 : unitInterval)).contDiff.comp
    (contDiff_linearIntegralEqSolution.comp negToGaugeAlgebraCLM.contDiff)

theorem contDiffOn_parallelTransport_of_contDiffOn [Fact OrderedExponentialProperties] {r s : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} {O : Set (ℝ × E)} {b : ℝ × E → InfinitesimalGaugeAlgebra r s}
    (hU : IsOpen U) (hO : IsOpen O) (hIO : Icc (0 : ℝ) 1 ×ˢ U ⊆ O) (hb : ContDiffOn ℝ ∞ b O) :
    ContDiffOn ℝ ∞ (fun x => parallelTransport fun σ => b (σ, x)) U := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  intro x0 hx0
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({x0} : Set E)) := isCompact_Icc.prod isCompact_singleton
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hO
    (fun z hz => hIO ⟨hz.1, by rw [mem_singleton_iff.mp hz.2]; exact hx0⟩)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU x0 hx0
  set ε := min δ ρ with hε
  have hε0 : 0 < ε := lt_min hδ hρ
  set V := ball x0 ε with hV
  have hVU : V ⊆ U := fun x hx => hρU (ball_subset_ball (min_le_right _ _) hx)
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1 / 2 + δ / 2, by norm_num, by linarith⟩
  have htube : ∀ σ x, σ ∈ tsupport χ → x ∈ V → (σ, x) ∈ O := by
    intro σ x hσ hx
    rw [χ.tsupport_eq, mem_closedBall, Real.dist_eq, abs_le] at hσ
    have hr : χ.rOut = 1 / 2 + δ / 2 := rfl
    rw [hr] at hσ
    have hx' : dist x x0 < δ := (mem_ball.mp hx).trans_le (min_le_left _ _)
    apply hsub
    rw [mem_thickening_iff]
    refine ⟨(max 0 (min σ 1), x0), ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    dsimp only
    refine ⟨⟨?_, ?_⟩, hx'⟩
    · rcases le_total σ 1 with h1 | h1
      · rw [min_eq_left h1]; rcases le_total 0 σ with h0 | h0
        · rw [max_eq_right h0]; linarith
        · rw [max_eq_left h0]; linarith
      · rw [min_eq_right h1, max_eq_right zero_le_one]; linarith
    · rcases le_total σ 1 with h1 | h1
      · rw [min_eq_left h1]; rcases le_total 0 σ with h0 | h0
        · rw [max_eq_right h0]; linarith
        · rw [max_eq_left h0]; linarith
      · rw [min_eq_right h1, max_eq_right zero_le_one]; linarith
  classical
  let f : ℝ × E → InfinitesimalGaugeAlgebra r s := fun z => if z ∈ O then χ z.1 • b z else 0
  have hf : ContDiffOn ℝ ∞ f (univ ×ˢ V) := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hz1 : z.1 ∈ tsupport χ
    · have hzO : z ∈ O := htube z.1 z.2 hz1 hz.2
      have hev : f =ᶠ[𝓝 z] fun w => χ w.1 • b w := by
        filter_upwards [hO.mem_nhds hzO] with w hw
        simp only [f, if_pos hw]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact ((contDiff_infty.mpr fun n => χ.contDiff).comp contDiff_fst).contDiffAt.smul (hb.contDiffAt (hO.mem_nhds hzO))
    · have hop : IsOpen {w : ℝ × E | w.1 ∉ tsupport χ} :=
        (isClosed_tsupport _).isOpen_compl.preimage continuous_fst
      have hev : f =ᶠ[𝓝 z] fun _ => (0 : InfinitesimalGaugeAlgebra r s) := by
        filter_upwards [hop.mem_nhds hz1] with w hw
        have h0 : χ w.1 = 0 := image_eq_zero_of_notMem_tsupport hw
        simp only [f, h0, zero_smul, ite_self]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hL : ContDiffOn ℝ ∞ (curryOnUnitInterval f) V := contDiffOn_curryOnUnitInterval isOpen_ball hf
  have heq : ∀ x ∈ V, (parallelTransport fun σ => b (σ, x)) =
      parallelTransport fun σ => curryOnUnitInterval f x (projIcc 0 1 zero_le_one σ) := by
    intro x hx
    have hxU := hVU hx
    have hc : ContinuousOn (fun σ => b (σ, x)) (Icc 0 1) :=
      hb.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun σ hσ => hIO ⟨hσ, hxU⟩)
    refine ((Fact.out : OrderedExponentialProperties) r s _ hc).2.2.1 _ fun σ hσ => ?_
    simp only
    rw [curryOnUnitInterval_apply hf.continuousOn hx, projIcc_of_mem _ hσ]
    have hσO : (σ, x) ∈ O := hIO ⟨hσ, hxU⟩
    have h1 : χ σ = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hσ.1, hσ.2])
    simp only [f, if_pos hσO, h1, one_smul]
  have hV' : ContDiffOn ℝ ∞ (fun x => parallelTransport fun σ => b (σ, x)) V :=
    ((contDiff_parallelTransport r s).comp_contDiffOn hL).congr heq
  exact (hV'.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hε0))).contDiffWithinAt

end ParallelTransportSmoothness

theorem parallelTransportContDiff [Fact OrderedExponentialProperties] : ParallelTransportContDiff := fun r s =>
  ⟨ParallelTransportSmoothness.contDiff_parallelTransport r s, fun _ _ _ _ _ _ _ hU hO hIO hb => ParallelTransportSmoothness.contDiffOn_parallelTransport_of_contDiffOn hU hO hIO hb⟩

instance instFactParallelTransportContDiff [Fact OrderedExponentialProperties] : Fact ParallelTransportContDiff := ⟨parallelTransportContDiff⟩

end MonopoleEquations
