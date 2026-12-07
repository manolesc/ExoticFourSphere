import MonopoleEquations.CollarDepthCharts.HoldsForAdmissibleData
import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
open scoped ContDiff Topology Real ComplexConjugate Manifold ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace AdmissibleChartBounds

theorem iteratedFDerivBoundedOn_mono {u : RealFourSpace → ℝ} {S : Set RealFourSpace} {k : ℕ} {K K' : ℝ} (h : IteratedFDerivBoundedOn u S k K) (hK : K ≤ K') :
    IteratedFDerivBoundedOn u S k K' := fun x hx j hj => (h x hx j hj).trans hK

theorem frameBoundedOn_mono {e : Frame} {S : Set RealFourSpace} {k : ℕ} {K K' : ℝ} (h : FrameBoundedOn e S k K) (hK : K ≤ K') :
    FrameBoundedOn e S k K' := fun x hx => ⟨(h x hx).1.trans hK, fun j hj => ((h x hx).2 j hj).trans hK⟩

theorem iteratedFDerivBoundedOn_congr {u v : RealFourSpace → ℝ} {S : Set RealFourSpace} {k : ℕ} {K : ℝ} (hS : IsOpen S) (heq : EqOn u v S)
    (h : IteratedFDerivBoundedOn u S k K) : IteratedFDerivBoundedOn v S k K := by
  intro x hx j hj
  have h1 : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hS.mem_nhds hx) heq
  rw [← (h1.iteratedFDeriv ℝ j).eq_of_nhds]
  exact h x hx j hj

theorem iteratedFDerivBoundedOn_one_comp {φ : RealFourSpace → RealFourSpace} {S : Set RealFourSpace} {k : ℕ} {K : ℝ} (hK : 1 ≤ K) :
    IteratedFDerivBoundedOn ((1 : RealFourSpace → ℝ) ∘ φ) S k K := by
  intro x _ j _
  have : ((1 : RealFourSpace → ℝ) ∘ φ) = fun _ => (1 : ℝ) := rfl
  rw [this]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero]; simpa using hK
  · rw [iteratedFDeriv_const_of_ne hj.ne']; simp; linarith

theorem norm_le_of_frameBoundedOn {e : Frame} {S : Set RealFourSpace} {k : ℕ} {K : ℝ} (h : FrameBoundedOn e S k K) {x : RealFourSpace}
    (hx : x ∈ S) : ‖e x‖ ≤ K := by
  have := (h x hx).2 0 (Nat.zero_le _)
  rwa [norm_iteratedFDeriv_zero] at this

theorem norm_covariantDeriv_zero_le (e : Frame) (u : RealFourSpace → ℝ) (x : RealFourSpace) :
    ‖covariantDeriv e (0 : Connection ℝ) u x‖ ≤ 2 * (‖fderiv ℝ u x‖ * ‖e x‖) := by
  set b := ‖fderiv ℝ u x‖ * ‖e x‖ with hbdef
  have hb : 0 ≤ b := by positivity
  have hi : ∀ i, ‖covariantDeriv e (0 : Connection ℝ) u x i‖ ≤ b := by
    intro i
    have : covariantDeriv e (0 : Connection ℝ) u x i = fderiv ℝ u x (e x (EuclideanSpace.single i 1)) := by
      simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, Frame.basisVector]
    rw [this]
    calc ‖fderiv ℝ u x (e x (EuclideanSpace.single i 1))‖
        ≤ ‖fderiv ℝ u x‖ * ‖e x (EuclideanSpace.single i 1)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ u x‖ * (‖e x‖ * ‖(EuclideanSpace.single i (1 : ℝ) : RealFourSpace)‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = b := by simp [hbdef]
  rw [PiLp.norm_eq_of_L2]
  calc √(∑ i, ‖covariantDeriv e (0 : Connection ℝ) u x i‖ ^ 2) ≤ √(∑ _i : Fin 4, b ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) 2)
    _ = 2 * b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          show ((4 : ℕ) : ℝ) * b ^ 2 = (2 * b) ^ 2 by push_cast; ring]
        exact Real.sqrt_sq (by positivity)

theorem abs_min_sub_min_le_half_of_norm_fderiv_le {g : RealFourSpace → ℝ} {b R : ℝ} (hd : ∀ ξ ∈ ball (0 : RealFourSpace) 1, DifferentiableAt ℝ g ξ)
    (hb : ∀ ξ ∈ ball (0 : RealFourSpace) 1, ‖fderiv ℝ g ξ‖ ≤ b) (hb1 : b ≤ 1 / 2) :
    ∀ ξ ∈ ball (0 : RealFourSpace) 1, |min (g ξ) R - min (g 0) R| ≤ 1 / 2 := by
  intro ξ hξ
  have h0 : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 := mem_ball_self one_pos
  have hm := (convex_ball (0 : RealFourSpace) 1).norm_image_sub_le_of_norm_fderiv_le hd hb h0 hξ
  have hξ1 : ‖ξ - 0‖ ≤ 1 := by rw [sub_zero]; exact (mem_ball_zero_iff.mp hξ).le
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 h0)
  have h3 : |g ξ - g 0| ≤ 1 / 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖g ξ - g 0‖ ≤ b * ‖ξ - 0‖ := hm
      _ ≤ b * 1 := by gcongr
      _ ≤ 1 / 2 := by linarith
  calc |min (g ξ) R - min (g 0) R| ≤ max |g ξ - g 0| |R - R| := abs_min_sub_min_le_max _ _ _ _
    _ ≤ 1 / 2 := by rw [sub_self, abs_zero]; exact max_le h3 (by norm_num)

theorem realFourSpaceToComplexPair_geometricChart_snd (a : DeformationData) (s : ℝ) (x : RealFourSpace) : (realFourSpaceToComplexPair (a.pathGeometricChart s x)).2 = secondComplexCoordinate x := by
  simp [DeformationData.pathGeometricChart, geometricChart, secondComplexCoordinate, realFourSpaceToComplexPair]

theorem admissibleChartsCondition_of_bounds (a : DeformationData) {C₁ CG C' : ℝ} (ok : a.IsAdmissible C₁) (hKV : CurvatureConditionIsLocal) (hB : ChartsLiftToDomain a) (hP : ChartExistenceAndWeightBound a)
    (hT : TimeCutoffProperties a) (hG : CutoffGradientBounds a CG) (h1 : CG ≤ C') (h2 : a.constant ≤ C') : AdmissibleChartsCondition a C' := by
  intro s hs x hx hτ R'
  have hC : 1 ≤ a.constant := ok.constant_bounds.2.2.1
  have hPx := hP s hs x hx
  obtain ⟨kv, hQG, hkv⟩ := hPx.1 hτ
  obtain ⟨φ, e', hq⟩ := (hasQuasiChart_iff_exists_isBoundedGeometryChart _ _ _ _ _ _ _).1 hQG
  obtain ⟨φ', h0, hsm, hmap, hΘ, hlin, hmult⟩ := hB s x hx kv φ e' hq
  obtain ⟨hζ, hτd⟩ := hG s x hx kv φ e' φ' hq h0 hsm hmap hΘ
  obtain ⟨hq0, -, -, he', -, hFr, hFun, hKVq, ⟨n, m, hmul, hnm, hMBd⟩, -, -⟩ := hq
  have hball0 : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 := mem_ball_self one_pos
  have heq : EqOn (a.constantData.logVolumeRatioOfSchedule (DeformationData.widthParameter s) (a.schedule s) ∘ φ) (a.pulledBackLogVolumeRatio s ∘ φ') (ball 0 1) := by
    intro ξ hξ
    simp only [Function.comp_apply, DeformationData.pulledBackLogVolumeRatio, hΘ ξ hξ]
  have hUA : IsOpen a.domainAwayFromTube := (ok.domain_estimate a.collar ok.isAdaptedExtendedCollar).1
  have hτs : ContDiffOn ℝ ∞ (a.timeFunction s) a.domainAwayFromTube := by
    have := hT.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨mem_univ s, hy⟩)
    exact this
  have hdiff : ∀ ξ ∈ ball (0 : RealFourSpace) 1, DifferentiableAt ℝ (a.timeFunction s ∘ φ') ξ := by
    intro ξ hξ
    exact ((hτs.contDiffAt (hUA.mem_nhds (hmap hξ))).differentiableAt (by simp)).comp ξ
      ((hsm.contDiffAt (isOpen_ball.mem_nhds hξ)).differentiableAt (by simp))
  have hCi : (4 * a.constant)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  refine ⟨φ', e', h0, hsm, hmap, he', hlin, frameBoundedOn_mono hFr h2,
    iteratedFDerivBoundedOn_congr isOpen_ball heq (iteratedFDerivBoundedOn_mono hFun h2), iteratedFDerivBoundedOn_one_comp (hC.trans h2), hζ.trans h1, ?_, ?_, ?_⟩
  · intro hfr
    obtain ⟨hk, hze⟩ := hkv hfr
    have hK0 := hKVq hk hze
    exact (hKV 0 EventuallyEq.rfl (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hball0) heq)).1 hK0
  · intro _ _
    have he0 : ‖e' 0‖ ≤ a.constant := norm_le_of_frameBoundedOn hFr hball0
    calc ‖covariantDeriv e' (0 : Connection ℝ) (a.timeFunction s ∘ φ') 0‖ ≤ 2 * (‖fderiv ℝ (a.timeFunction s ∘ φ') 0‖ * ‖e' 0‖) := norm_covariantDeriv_zero_le _ _ _
      _ ≤ 2 * ((4 * a.constant)⁻¹ * a.constant) := by
          gcongr
          · exact hτd 0 hball0
      _ ≤ 1 := by
          have hC0 : a.constant ≠ 0 := by positivity
          field_simp; norm_num
  · intro hτ2
    refine ⟨⟨2 * n, hmult n hmul, ?_⟩, ?_⟩
    · rw [realFourSpaceToComplexPair_geometricChart_snd] at hMBd
      exact hPx.2 hτ2 n m hnm hMBd
    · intro ξ hξ
      have := abs_min_sub_min_le_half_of_norm_fderiv_le (R := R') hdiff hτd hCi ξ hξ
      simpa [Function.comp_apply, h0] using this

end AdmissibleChartBounds

theorem uniformQuotientBound_of_properties [Fact ChartsLiftToDomainHold] [Fact CutoffGradientBoundsHold] [Fact ChartExistenceAndWeightBoundHold] [Fact TimeCutoffPropertiesHold] [Fact CurvatureConditionIsLocal] : UniformQuotientBound := by
  intro c κ CB Ks C C₁
  obtain ⟨CG, hCG, hG⟩ := (Fact.out : CutoffGradientBoundsHold) c κ CB Ks C C₁
  obtain ⟨A, _, hO⟩ := ((Fact.out : ChartsLiftToDomainHold).and_const ((Fact.out : ChartExistenceAndWeightBoundHold).and_const (Fact.out : TimeCutoffPropertiesHold))) c κ CB Ks C C₁
  refine ⟨max CG C, le_max_of_le_left hCG, fun R C₀ η θ => ?_⟩
  filter_upwards [hG R C₀ η θ, hO R C₀ η θ] with R₁ g1 g2
  filter_upwards [g1, g2] with L k1 k2 a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  obtain ⟨hBk, hPk, hTk⟩ := k2 a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  exact AdmissibleChartBounds.admissibleChartsCondition_of_bounds a ok (Fact.out (p := CurvatureConditionIsLocal)) hBk hPk hTk (k1 a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok)
    (le_max_left _ _) (e5 ▸ le_max_right _ _)

instance instFactQuasiChartPropertiesHold [Fact ChartsLiftToDomainHold] [Fact CutoffGradientBoundsHold] [Fact ChartExistenceAndWeightBoundHold]
    [Fact TimeCutoffPropertiesHold] [Fact CurvatureConditionIsLocal] : Fact UniformQuotientBound := ⟨uniformQuotientBound_of_properties⟩

end MonopoleEquations.BubbleGluing
