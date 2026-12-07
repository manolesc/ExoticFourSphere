import MonopoleEquations.BubbleTreeModels.BubbleTreeConvergence
import MonopoleEquations.BubblingCompactness.FrameGeometryIntegral
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AntiSelfDualEnergyConvergence

theorem sum_factorInner_self_eq_norm_sq {r s : ℕ} (ξ : InfinitesimalGaugeAlgebra r s) : ∑ f, factorInner f ξ ξ = ‖ξ‖ ^ 2 := by
  unfold factorInner
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [sq]

theorem antiSelfDualEnergyDensity_eq_sum_factor {r s : ℕ} (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    antiSelfDualEnergyDensity e A x = ∑ f, factorNormSq f (antiSelfDualFieldStrength e A x) := by
  unfold antiSelfDualEnergyDensity factorNormSq
  rw [Finset.sum_comm, PiLp.norm_sq_eq_of_L2]
  exact (Finset.sum_congr rfl fun a _ => sum_factorInner_self_eq_norm_sq _).symm

theorem antiSelfDualEnergyDensity_nonneg {r s : ℕ} (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : 0 ≤ antiSelfDualEnergyDensity e A x := by
  unfold antiSelfDualEnergyDensity; positivity

theorem exists_eventually_norm_le_of_smoothConv {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι} {U : Set RealFourSpace}
    {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally l U f g) {x : RealFourSpace} (hx : x ∈ U) :
    ∃ C, ∀ᶠ q in 𝓝 x ×ˢ l, ‖f q.2 q.1‖ ≤ C := by
  obtain ⟨ρ, hρ, hc⟩ := h.tendsto_iteratedFDeriv x hx 0
  have hg : ContinuousAt g x := h.contDiffOn.continuousOn.continuousAt (h.isOpen.mem_nhds hx)
  have h1 : ∀ᶠ y in 𝓝 x, ‖g y‖ < ‖g x‖ + 1 :=
    hg.norm.eventually (gt_mem_nhds (lt_add_one ‖g x‖))
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ ball x ρ := ball_mem_nhds x hρ
  refine ⟨‖g x‖ + 2, ?_⟩
  filter_upwards [(h1.and h2).prod_mk (hc 1 one_pos)] with q hq
  obtain ⟨⟨hq1, hq2⟩, -, hq3⟩ := hq
  have e := hq3 0 le_rfl q.1 hq2
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at e
  have := norm_sub_norm_le (f q.2 q.1) (g q.1)
  linarith

theorem chartDomain_compl_empty_eq {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) :
    𝒜.chartTargetOver (↑(∅ : Finset X))ᶜ a = 𝒜.chartTarget a := by
  simp [FiniteAtlas.chartTargetOver]

theorem isSmoothOn_mono {e : Frame} {U U' : Set RealFourSpace} (h : e.IsSmoothOn U) (hU' : IsOpen U') (hs : U' ⊆ U) :
    e.IsSmoothOn U' := ⟨hU', h.contDiffOn.mono hs, fun y hy => h.isInvertible y (hs hy)⟩

theorem tendsto_integral_rescaledEnergy_zero {r s : ℕ} {ι : Type} {l : Filter ι} (e : ι → Frame) (A : ι → GaugePotential r s) (y : ι → RealFourSpace)
    (μ : ι → ℝ) (y₀ : RealFourSpace) (C C' : ℝ) (hE : ∀ᶠ q in 𝓝 y₀ ×ˢ l, antiSelfDualEnergyDensity (e q.2) (A q.2) q.1 ≤ C)
    (hF : ∀ᶠ n in l, ‖e n (y n)‖ ≤ C') (hy : Tendsto y l (𝓝 y₀)) (hμ0 : ∀ n, 0 < μ n)
    (hμ : Tendsto μ l (𝓝 0)) (hact : leftRightMulCLM 1 1 = 1) (φ : RealFourSpace → ℝ) (hφc : Continuous φ)
    (hφs : HasCompactSupport φ) :
    Tendsto (fun n => ∫ u, φ u * (μ n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (y n) (μ n) (1, 1) u))) l
      (𝓝 0) := by
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := Filter.eventually_prod_iff.1 hE
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpa
  obtain ⟨R, hR⟩ := hφs.isCompact.isBounded.subset_closedBall (0 : RealFourSpace)
  have hKpos : 0 < |C'| * |R| + 1 := by positivity
  have hy' : ∀ᶠ n in l, y n ∈ ball y₀ (ε / 2) := hy (ball_mem_nhds _ (half_pos hε))
  have hμ' : ∀ᶠ n in l, μ n < ε / 2 / (|C'| * |R| + 1) := hμ (Iio_mem_nhds (by positivity))
  have hint : Integrable (fun u => |φ u|) := (hφc.integrable_of_hasCompactSupport hφs).abs
  refine squeeze_zero_norm' (a := fun n => μ n ^ 4 * |C| * ∫ u, |φ u|) ?_ ?_
  · filter_upwards [hpb, hF, hy', hμ'] with n hn hFn hyn hμn
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall fun u => ?_)
    by_cases hu : φ u = 0
    · simp [hu]
    · have hu' : ‖u‖ ≤ R := mem_closedBall_zero_iff.1 (hR (subset_tsupport _ hu))
      have hmem : rescalingMap (e n) (y n) (μ n) (1, 1) u ∈ ball y₀ ε := by
        have hr : rescalingMap (e n) (y n) (μ n) (1, 1) u = y n + μ n • e n (y n) u := by
          simp only [rescalingMap, star_one, hact]; rfl
        rw [hr, mem_ball, dist_eq_norm]
        rw [mem_ball, dist_eq_norm] at hyn
        have h1 : ‖μ n • e n (y n) u‖ ≤ μ n * (|C'| * |R|) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hμ0 n)]
          refine mul_le_mul_of_nonneg_left ?_ (hμ0 n).le
          calc ‖e n (y n) u‖ ≤ ‖e n (y n)‖ * ‖u‖ := (e n (y n)).le_opNorm u
            _ ≤ |C'| * |R| := mul_le_mul (hFn.trans (le_abs_self _)) (hu'.trans (le_abs_self _))
                (norm_nonneg _) (abs_nonneg _)
        have h2 : μ n * (|C'| * |R| + 1) < ε / 2 := (lt_div_iff₀ hKpos).1 hμn
        have h3 : ‖y n + μ n • e n (y n) u - y₀‖ ≤ ‖y n - y₀‖ + ‖μ n • e n (y n) u‖ := by
          rw [show y n + μ n • e n (y n) u - y₀ = (y n - y₀) + μ n • e n (y n) u by abel]
          exact norm_add_le _ _
        nlinarith [(hμ0 n).le]
      have hEn := hP (hball _ hmem) hn
      have h0 := antiSelfDualEnergyDensity_nonneg (e n) (A n) (rescalingMap (e n) (y n) (μ n) (1, 1) u)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
        0 ≤ μ n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (y n) (μ n) (1, 1) u))]
      calc |φ u| * (μ n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (y n) (μ n) (1, 1) u))
          ≤ |φ u| * (μ n ^ 4 * |C|) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hEn.trans (le_abs_self C)) (by positivity)) (abs_nonneg _)
        _ = μ n ^ 4 * |C| * |φ u| := by ring
  · have h := ((hμ.pow 4).mul_const |C|).mul_const (∫ u, |φ u|)
    simpa using h

end AntiSelfDualEnergyConvergence
end MonopoleEquations
