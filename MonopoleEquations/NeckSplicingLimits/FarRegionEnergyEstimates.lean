import MonopoleEquations.NeckSplicingLimits.BubbleTreeConvergenceData
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FarRegionEnergyEstimates

theorem tendsto_add_atTop_of_le_mul {ι : Type} {l : Filter ι} (a d d' : ι → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hd : ∀ᶠ n in l, d n ≤ K * d' n) (ha : ∀ n, 0 ≤ a n) (hd' : ∀ n, 0 ≤ d' n)
    (h : Tendsto (fun n => a n + d n) l atTop) : Tendsto (fun n => a n + d' n) l atTop := by
  have h2 : Tendsto (fun n => (a n + d n) / (K + 1)) l atTop := h.atTop_div_const (by linarith)
  refine tendsto_atTop_mono' l ?_ h2
  filter_upwards [hd] with n hn
  rw [div_le_iff₀ (by linarith)]
  nlinarith [ha n, hd' n]

theorem norm_cotangentTensor_eq_of_norm_apply_eq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (F G : CotangentTensor (CotangentTensor W))
    (h : ∀ i j, ‖F i j‖ = ‖G i j‖) : ‖F‖ = ‖G‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_eq_of_L2 (F i), PiLp.norm_eq_of_L2 (G i)]
  simp only [h]

theorem eventually_norm_transition_sub_le_mul {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X) (hA : 𝒜.IsAdmissible)
    {ι : Type} {l : Filter ι} (a b : Fin 𝒜.numCharts) (y₀ p : RealFourSpace) (hy₀ : y₀ ∈ 𝒜.overlap a b) (hp : p ∈ 𝒜.overlap b a)
    (hpy : 𝒜.transition b a p = y₀) (y zz : ι → RealFourSpace) (hy : Tendsto y l (𝓝 y₀)) (hz : Tendsto zz l (𝓝 p)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in l, ‖𝒜.transition a b (y n) - zz n‖ ≤ K * ‖y n - 𝒜.transition b a (zz n)‖ := by
  have h1 : ContDiffAt ℝ 1 (𝒜.transition a b) y₀ :=
    ((hA.contDiffOn_transition a b).contDiffAt ((hA.isOpen_overlap a b).mem_nhds hy₀)).of_le (by simp)
  obtain ⟨K, t, ht, hL⟩ := h1.exists_lipschitzOnWith
  have h2 : ContinuousAt (𝒜.transition b a) p :=
    (hA.contDiffOn_transition b a).continuousOn.continuousAt ((hA.isOpen_overlap b a).mem_nhds hp)
  have h3 : Tendsto (fun n => 𝒜.transition b a (zz n)) l (𝓝 y₀) := hpy ▸ h2.tendsto.comp hz
  refine ⟨K, K.2, ?_⟩
  filter_upwards [hy ht, h3 ht, hz ((hA.isOpen_overlap b a).mem_nhds hp)] with n hn1 hn2 hn3
  have hinv : 𝒜.transition a b (𝒜.transition b a (zz n)) = zz n := by
    rw [hA.transition_transition b a b _ hn3, hA.transition_self b _ (hA.overlap_subset b a hn3)]
  calc ‖𝒜.transition a b (y n) - zz n‖ = dist (𝒜.transition a b (y n)) (𝒜.transition a b (𝒜.transition b a (zz n))) := by
        rw [hinv, dist_eq_norm]
    _ ≤ K * dist (y n) (𝒜.transition b a (zz n)) := hL.dist_le_mul _ hn1 _ hn2
    _ = _ := by rw [dist_eq_norm]

theorem antiSelfDualEnergyDensity_le_gaugeTransform [Fact CurvatureGaugeCovariant] {r s : ℕ} (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s) (g : RealFourSpace → GaugeAmbientAlgebra r s)
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U) :
    ∀ x ∈ U, antiSelfDualEnergyDensity e A x ≤ (‖antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)‖ * ‖fieldStrength e (gaugeTransform e g A) x‖) ^ 2 := by
  have G := (Fact.out : CurvatureGaugeCovariant) r s e U A g he hA hg
  intro x hx
  have hn : ‖fieldStrength e (gaugeTransform e g A) x‖ = ‖fieldStrength e A x‖ :=
    norm_cotangentTensor_eq_of_norm_apply_eq _ _ fun i j => by rw [G.2.1 x hx i j, G.2.2.2.2.2.1 x hx]
  rw [hn]
  unfold antiSelfDualEnergyDensity antiSelfDualFieldStrength
  exact pow_le_pow_left₀ (norm_nonneg _) ((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).le_opNorm _) 2

theorem tendsto_integral_mul_pow_four_nhds_zero {ι : Type} {l : Filter ι} (F : ι → RealFourSpace → ℝ) (μ : ι → ℝ) (hμ0 : Tendsto μ l (𝓝 0))
    (C : ℝ) (φ : RealFourSpace → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hF : ∀ R : ℝ, ∀ᶠ n in l, ∀ u ∈ ball (0 : RealFourSpace) R, 0 ≤ F n u ∧ F n u ≤ C) :
    Tendsto (fun n => ∫ u, φ u * (μ n ^ 4 * F n u)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_ball 0
  have hint : Integrable (fun u => ‖φ u‖) := (hφ.integrable_of_hasCompactSupport hφc).norm
  have hb : ∀ᶠ n in l, ‖∫ u, φ u * (μ n ^ 4 * F n u)‖ ≤ μ n ^ 4 * |C| * ∫ u, ‖φ u‖ := by
    filter_upwards [hF R] with n hn
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ tsupport φ
    · obtain ⟨h0, h1⟩ := hn u (hR hu)
      rw [norm_mul, Real.norm_eq_abs (μ n ^ 4 * F n u), abs_of_nonneg (mul_nonneg (by positivity) h0)]
      calc ‖φ u‖ * (μ n ^ 4 * F n u) ≤ ‖φ u‖ * (μ n ^ 4 * |C|) := by
            gcongr; exact h1.trans (le_abs_self C)
        _ = _ := by ring
    · rw [image_eq_zero_of_notMem_tsupport hu]; simp
  refine squeeze_zero_norm' hb ?_
  have : Tendsto (fun n => μ n ^ 4 * |C| * ∫ u, ‖φ u‖) l (𝓝 (0 ^ 4 * |C| * ∫ u, ‖φ u‖)) :=
    ((hμ0.pow 4).mul_const _).mul_const _
  simpa using this

end FarRegionEnergyEstimates
end MonopoleEquations
