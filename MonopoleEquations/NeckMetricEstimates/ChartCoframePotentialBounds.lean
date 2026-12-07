import MonopoleEquations.NeckMetricEstimates.ScaledComplexSecondDerivMatrix
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledCoframeBounds
open HolomorphicMapRealForm BubbleGluing

theorem one_le_depth {K : BubblingData} (hN : K.NumericalHypotheses) : 1 ≤ K.gluing.depth := by
  by_contra hL
  have h1 : √K.gluing.depth ≤ 1 := Real.sqrt_le_one.mpr (le_of_lt (not_le.1 hL))
  have h2 := hN.2.2.2.2
  have h3 : K.kappa * √K.gluing.depth ≤ K.kappa * 1 := mul_le_mul_of_nonneg_left h1 hN.2.1.le
  have h4 := hN.2.2.1
  linarith

theorem chartHypotheses_of_admissibleChart {κ A CB r : ℝ} (hCB : 1 ≤ CB) (hr : r ∈ Ioo (0 : ℝ) 1) (I : AdmissibleChart κ A CB r) : ChartHypotheses I.1 CB r := by
  have hL := one_le_depth I.2.numericalHypotheses_and_params_eq.1
  have h1 : (1 : ℝ) ≤ I.1.bubblingData.gluing.depth ^ (1 / 20 : ℝ) := Real.one_le_rpow hL (by norm_num)
  exact ⟨I.2.numericalHypotheses_and_params_eq.2.2.2, hr.1, hr.2.le, by linarith [I.2.height_ge_and_shiftedHeight_le.1], hCB, I.2.baseChart, I.2.time_mem_window⟩

end ScaledCoframeBounds

open ScaledCoframeBounds BubbleGluing

theorem chartCoframePotentialBounds_of_chartMapScalarBounds [Fact ChartMapScalarBounds] [Fact ProfileJetBounds] [Fact CoframeComplexSecondDerivCalculus] : ChartCoframePotentialBounds := by
  intro κ A CB hCB
  filter_upwards [(Fact.out : ChartMapScalarBounds) κ A CB hCB, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hQ hr
  have hJ : ∀ I : AdmissibleChart κ A CB r, ChartHypotheses I.1 CB r := chartHypotheses_of_admissibleChart hCB hr
  have hZ : ∀ I : AdmissibleChart κ A CB r, ScaledCoframeHypotheses I.1 := fun I =>
    ⟨I.2.numericalHypotheses_and_params_eq.1, Fact.out, fun ξ hξ => ((hQ.1 I).2.2.2.2 ξ hξ).2.2.2.1 I.1.initialParameter I.2.time_mem_window,
      fun ξ hξ => (((hQ.1 I).2.2.2.2 ξ hξ).2.2.2.2 3).1, fun a ξ hξ => (((hQ.1 I).2.2.2.2 ξ hξ).2.2.2.2 a).2.2,
      (hQ.1 I).2.2.2.1, fun z hz => (I.2.depth_bounds_and_isOpen.1 z hz).2.1⟩
  have hP : ∀ I : AdmissibleChart κ A CB r, LocalChartRegularOnBall I.1 := fun I => ⟨(hQ.1 I).2.1, fun ξ hξ => ((hQ.1 I).2.2.2.2 ξ hξ).2.1⟩
  have hth := hasUniformDerivBounds_scaledCoframe (J := fun I : AdmissibleChart κ A CB r => I.1) hCB hJ
  have heta := hasUniformDerivBounds_scaledWidthShiftedCoframe (J := fun I : AdmissibleChart κ A CB r => I.1) hCB hJ hZ hQ.2.2.2.1 (hQ.2.1 3) hr.1
  have hu := hasUniformDerivBounds_scaledPotential (J := fun I : AdmissibleChart κ A CB r => I.1) hCB hJ hQ.2.2.2.2
  obtain ⟨_, C1, hC1, hb1⟩ := hth
  obtain ⟨_, C2, hC2, hb2⟩ := heta
  set C := max CB (max C1 C2) with hCdef
  have n1 : ∀ I : AdmissibleChart κ A CB r, ∀ w ∈ I.1.domain, ‖I.1.scaledCoframe w‖ ≤ C := fun I w hw => by
    have := hb1 I w hw 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at this
    simp only [Pi.one_apply, mul_one] at this
    exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
  have n2 : ∀ I : AdmissibleChart κ A CB r, ∀ w ∈ I.1.domain, ‖I.1.scaledWidthShiftedCoframe w‖ ≤ C := fun I w hw => by
    have := hb2 I w hw 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at this
    simp only [Pi.one_apply, mul_one] at this
    exact le_trans this (le_trans (le_max_right _ _) (le_max_right _ _))
  have hCB' : CB ≤ C := le_max_left _ _
  have hC0 : 0 < 1 + C + C * C := by
    have : 0 ≤ C := le_trans (le_trans zero_le_one hCB) hCB'
    positivity
  have low : ∀ I : AdmissibleChart κ A CB r, ∀ z ∈ I.1.domain, ∀ v, (1 + C + C * C)⁻¹ * ‖v‖ ≤ ‖I.1.scaledCoframe z v‖ ∧
      (1 + C + C * C)⁻¹ * ‖v‖ ≤ ‖I.1.scaledWidthShiftedCoframe z v‖ := fun I z hz v =>
    ⟨inv_mul_norm_le_norm_scaledCoframe_apply (hJ I) C hCB' (n1 I) hz v, inv_mul_norm_le_norm_scaledWidthShiftedCoframe (hJ I) (hZ I) C hCB' (n2 I) hz v⟩
  refine ⟨HasUniformDerivBounds.mono 1 13 _ (hasUniformDerivBounds_scaledCoframe hCB hJ) (by norm_num) (fun _ => subset_rfl) ⟨1, zero_le_one, fun _ _ => by simp⟩,
    hasUniformDerivBounds_scaledWidthShiftedCoframe hCB hJ hZ hQ.2.2.2.1 (hQ.2.1 3) hr.1, hu, ⟨_, inv_pos.2 hC0, low⟩, fun I => ⟨fun ξ hξ => scaledCoframe_initialParameter (hJ I) hξ, ?_⟩⟩
  rintro ⟨σ, ξ⟩ hz
  have hcont : ContinuousAt I.1.scaledCoframe (σ, ξ) := ((hasUniformDerivBounds_scaledCoframe hCB hJ).1 I _ hz).self_of_nhds.continuousAt
  have hinv := eventually_isInvertible_of_norm_le hcont (inv_pos.2 hC0) (fun v => (low I _ hz v).1)
  have hGS : ∀ᶠ w in 𝓝 (σ, ξ), w ∈ smoothSet I.1 := (isOpen_smoothSet I.1).mem_nhds (domain_subset_smoothSet (hJ I) hz)
  refine ⟨(hinv.and hGS).mono fun w hw => ?_, chartPrimitive I.1 σ, isCoordinatePrimitive_scaledCoframe (hJ I) (domain_subset_smoothSet (hJ I) hz) hinv.self_of_nhds⟩
  obtain ⟨σ', ξ'⟩ := w
  exact scaledComplexSecondDerivMatrix_eq_coframeComplexSecondDeriv (hJ I) (hZ I) (hP I) hw.2 hw.1

instance instFactChartCoframePotentialBounds [Fact ChartMapScalarBounds] [Fact ProfileJetBounds] [Fact CoframeComplexSecondDerivCalculus] :
    Fact ChartCoframePotentialBounds := ⟨chartCoframePotentialBounds_of_chartMapScalarBounds⟩

end MonopoleEquations
