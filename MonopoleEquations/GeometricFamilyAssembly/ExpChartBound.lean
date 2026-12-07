import MonopoleEquations.GeometricFamilyAssembly.CutoffQualitativeConditions
import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
open scoped ContDiff Topology Manifold
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CutoffQualitativeConditions
open BubbleGluing

theorem iteratedFDerivBoundedOn_congr_of_isOpen {u v : RealFourSpace → ℝ} {S : Set RealFourSpace} (hS : IsOpen S) (h : EqOn u v S) {k : ℕ} {K : ℝ}
    (hv : IteratedFDerivBoundedOn v S k K) : IteratedFDerivBoundedOn u S k K := by
  intro x hx j hj
  have hev : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hS.mem_nhds hx) h
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hv x hx j hj

theorem covariantDeriv_zero_congr_of_eventuallyEq {e : Frame} {u v : RealFourSpace → ℝ} {x : RealFourSpace} (h : u =ᶠ[𝓝 x] v) :
    covariantDeriv e (0 : Connection ℝ) u x = covariantDeriv e (0 : Connection ℝ) v x := by
  unfold covariantDeriv covariantDerivAlong Frame.directionalDeriv
  congr 1; funext i; rw [h.fderiv_eq, h.eq_of_nhds]

theorem multiplicityLe_of_eq_imp_eq {Y Z : Type} {ψ : RealFourSpace → Y} {χ : RealFourSpace → Z} {D : Set RealFourSpace} {m : ℕ}
    (h : ∀ a ∈ D, ∀ b ∈ D, ψ a = ψ b → χ a = χ b) (hm : MultiplicityLe χ D m) : MultiplicityLe ψ D m := by
  intro q
  rcases (D ∩ ψ ⁻¹' {q}).eq_empty_or_nonempty with he | ⟨a, haD, haq⟩
  · rw [he]; simp
  · refine le_trans (Set.encard_le_encard ?_) (hm (χ a))
    rintro b ⟨hbD, hbq⟩
    refine ⟨hbD, ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at haq hbq ⊢
    exact h b hbD a haD (hbq.trans haq.symm)

theorem expChartBound_of_curvatureConditionIsLocal [Fact SameImageCriteria] [Fact CurvatureConditionIsLocal] : ExpChartBound := by
  intro c C₁ C₀ C R η 𝔞 hUM F f τ ζ ρ hF _hC hfn s R' x hx hQ
  obtain ⟨φ, e', h0, hsm, hmap, hse, hlin, hfb, hfunb, hrhob, hdz, hkv, hcv, hmult⟩ := hQ
  have hpt := ((Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hUM).2.2.1
  have hKV := @Fact.out CurvatureConditionIsLocal _
  have hB : IsOpen (ball (0 : RealFourSpace) 1) := isOpen_ball
  have hv : ∀ y ∈ ball (0 : RealFourSpace) 1, ρ (𝔞.expChartPoint (φ y)) = 1 ∧ f s (𝔞.expChartPoint (φ y)) = 𝔞.collarGeometry.potential s (φ y) ∧
      τ s (𝔞.expChartPoint (φ y)) = 𝔞.collarGeometry.levelFunction s (φ y) ∧ ζ s (𝔞.expChartPoint (φ y)) = 𝔞.collarGeometry.cutoff s (φ y) := by
    intro y hy
    have h := hfn.comp_chartMap_eq .expChart (φ y) (hmap hy)
    exact ⟨h.1, (h.2 s).1, (h.2 s).2.1, (h.2 s).2.2⟩
  have hx0 := hfn.comp_chartMap_eq .expChart x hx
  have hp : (𝔞.expChartPoint ∘ φ) 0 = 𝔞.chartMap .expChart x := by
    show 𝔞.expChartPoint (φ 0) = 𝔞.expChartPoint x
    rw [h0]
  have hball0 : ball (0 : RealFourSpace) 1 ∈ 𝓝 0 := hB.mem_nhds (mem_ball_self one_pos)
  have hτ0 : τ s (𝔞.chartMap .expChart x) = 𝔞.collarGeometry.levelFunction s x := (hx0.2 s).2.1
  refine ⟨𝔞.expChartPoint ∘ φ, e', ⟨hse, ?_⟩, hp, hfb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hU, hπ, he⟩ := hF
    refine ⟨.expChart, φ u, by rw [hU]; exact hmap hu, φ, rfl, ?_, ?_, ?_⟩
    · exact Filter.eventually_of_mem (hB.mem_nhds hu) fun y hy => hsm.contDiffAt (hB.mem_nhds hy)
    · rw [hπ]; rfl
    · intro s'
      have hl := hlin u hu
      rw [he]
      exact ⟨hl.1, hl.2.1, fun _ => hl.2.2 trivial⟩
  · exact iteratedFDerivBoundedOn_congr_of_isOpen hB (fun y hy => (hv y hy).2.1) hfunb
  · exact iteratedFDerivBoundedOn_congr_of_isOpen hB (fun y hy => (hv y hy).1) hrhob
  · have : ζ s ∘ (𝔞.expChartPoint ∘ φ) =ᶠ[𝓝 0] 𝔞.collarGeometry.cutoff s ∘ φ :=
      Filter.eventuallyEq_of_mem hball0 fun y hy => (hv y hy).2.2.2
    rw [this.fderiv_eq]; exact hdz
  · intro hsupp
    have hf : f s ∘ (𝔞.expChartPoint ∘ φ) =ᶠ[𝓝 0] 𝔞.collarGeometry.potential s ∘ φ :=
      Filter.eventuallyEq_of_mem hball0 fun y hy => (hv y hy).2.1
    refine (hKV 0 Filter.EventuallyEq.rfl hf).2 (hkv ?_)
    by_contra hn
    rw [Filter.not_frequently] at hn
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hsupp
    refine (eventually_exists_chartMap_eq_of_eventually hF .expChart hx (Q := fun y => ¬ 𝔞.collarGeometry.cutoff s y ≠ 0) hn).mono ?_
    rintro q ⟨y, hy, hy0, rfl⟩
    rw [((hfn.comp_chartMap_eq .expChart y hy).2 s).2.2]
    exact not_not.1 hy0
  · intro h1 h2
    have : τ s ∘ (𝔞.expChartPoint ∘ φ) =ᶠ[𝓝 0] 𝔞.collarGeometry.levelFunction s ∘ φ :=
      Filter.eventuallyEq_of_mem hball0 fun y hy => (hv y hy).2.2.1
    rw [covariantDeriv_zero_congr_of_eventuallyEq this]
    rw [hτ0] at h1 h2
    exact hcv h1 h2
  · intro h2
    rw [hτ0] at h2
    obtain ⟨⟨m, hm, hmW⟩, hosc⟩ := hmult h2
    refine ⟨⟨m, multiplicityLe_of_eq_imp_eq ?_ hm, hmW⟩, fun y hy => ?_⟩
    · intro a ha b hb hab
      have hA := hpt (φ a) (Or.inl (hmap ha))
      have hBb := hpt (φ b) (Or.inl (hmap hb))
      exact Quot.sound ((hA.2.2 (φ b) hBb.1).2 hBb.2.1 hab)
    · show |min (τ s (𝔞.expChartPoint (φ y))) R' - min (τ s (𝔞.chartMap .expChart x)) R'| ≤ 1 / 2
      rw [(hv y hy).2.2.1, hτ0]; exact hosc y hy

end CutoffQualitativeConditions

theorem expChartBound [Fact BubbleGluing.SameImageCriteria] [Fact CurvatureConditionIsLocal] : BubbleGluing.ExpChartBound := CutoffQualitativeConditions.expChartBound_of_curvatureConditionIsLocal
instance instFactExpChartBound [Fact BubbleGluing.SameImageCriteria] [Fact CurvatureConditionIsLocal] : Fact BubbleGluing.ExpChartBound :=
  ⟨expChartBound⟩

end MonopoleEquations
