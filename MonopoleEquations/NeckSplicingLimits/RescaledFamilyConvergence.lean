import MonopoleEquations.NeckSplicingLimits.RescaledJetDensity
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpFamily

theorem eventually_le_of_tendsto_zero {ι : Type} {l : Filter ι} {f : ι → ℝ} (h : Tendsto f l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, f n ≤ ε :=
  (h.eventually (gt_mem_nhds hε)).mono fun _ h => h.le

theorem flat_isSmoothOn_univ : Frame.flat.IsSmoothOn univ :=
  ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

end BlowUpFamily
open BlowUpFamily

theorem rescaledFamily_holds [Fact LocalConfigurationBlowUpScaling] [Fact BlowUpFrameTendstoFlat] [Fact JetInequalitiesRestrictLocalLimit] [Fact CoordinatePotentialComparison] : RescaledFamilyBounds := by
  intro r s V _ _ _ P τ hP ι l C K e A j x₀ R₀ e' hL z lam pq hS
  intro D j'
  have hBlow : LocalConfigurationBlowUpScaling := Fact.out
  have hBF : BlowUpFrameTendstoFlat := Fact.out
  have hjet : JetInequalitiesRestrictLocalLimit := Fact.out
  have hV : CoordinatePotentialComparison := Fact.out
  obtain ⟨Cv, hCv, hVle⟩ := hV.1 r s (K 0)
  have hx₀ : x₀ ∈ ball x₀ R₀ := mem_ball_self hL.radius_pos_and_le_one.1
  have hAev : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (A n) (ball x₀ R₀) := hL.eventually_controlled.mono fun n h => h.contDiffOn
  obtain ⟨-, -, hconv, hmaps, -⟩ :=
    hV.2 r s V P τ hP ι l (ball x₀ R₀) e e' A z lam pq x₀ hL.smoothOn_limitFrame hx₀ hL.tendstoSmoothLocally_frames hAev hS
  have hz : ∀ᶠ n in (l : Filter ι), z n ∈ ball x₀ R₀ := hS.tendsto_center.eventually (isOpen_ball.mem_nhds hx₀)
  have hlam1 : ∀ᶠ n in (l : Filter ι), lam n ≤ 1 := eventually_le_of_tendsto_zero hS.tendsto_scale_zero one_pos
  have hvolev : ∀ᶠ n in (l : Filter ι), (e n).volumeDensity (z n) ≤ Cv := by
    filter_upwards [hL.eventually_controlled, hz] with n hc hzn
    exact ((hVle (e n) (ball x₀ R₀) (A n) (hc.jetDensityInequalities 0).frame_isSmoothOn (hc.frameBoundedOn 0) hc.contDiffOn).2 (z n) hzn).2.2.2.1
  have hinvev : ∀ᶠ n in (l : Filter ι), (e n (z n)).IsInvertible :=
    (hmaps R₀ hL.radius_pos_and_le_one.1 0).mono fun n h => h.1
  have hKe : ∀ᶠ n in (l : Filter ι), ‖e n (z n)‖ ≤ K 0 := by
    filter_upwards [hL.eventually_controlled, hz] with n hc hzn
    have := ((hc.frameBoundedOn 0) (z n) hzn).2 0 le_rfl
    rwa [norm_iteratedFDeriv_zero] at this
  have hsub : ∀ R : ℝ, ∀ᶠ n in (l : Filter ι),
      ball (0 : RealFourSpace) R ⊆ rescalingMap (e n) (z n) (lam n) pq ⁻¹' ball x₀ R₀ := fun R =>
    (hmaps R₀ hL.radius_pos_and_le_one.1 R).mono fun n h => fun y hy => h.2 hy
  have hb1 : ∀ x : RealFourSpace, ball x 1 ⊆ ball (0 : RealFourSpace) (‖x‖ + 1) := fun x =>
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  refine ⟨?_, ⟨flat_isSmoothOn_univ, hconv, fun x _ => ⟨1, one_pos, fun N => ⟨K N, ?_⟩, Cv * K 0, ?_⟩⟩,
    Cv * K 0, ?_⟩
  · intro x _
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hL.eventually_controlled, hinvev, hsub (‖x‖ + 1)] with n hc hinv hs
    have hok := blowUpConfiguration_isSmooth (V := V) hBlow P τ hP hc hinv (hS.scale_pos n) hS.norm_rotation_eq_one
    have hb : ball x 1 ⊆ (D n).domain := (hb1 x).trans hs
    exact ⟨⟨isOpen_ball, hok.frame_isSmoothOn.contDiffOn.mono hb, fun y hy => hok.frame_isSmoothOn.isInvertible y (hb hy)⟩, hok.potential_contDiffOn.mono hb,
      hok.spinor_contDiffOn.mono hb⟩
  · filter_upwards [hL.eventually_controlled, hinvev, hsub (‖x‖ + 1), hlam1] with n hc hinv hs hl1
    have h6 := jetDensityInequalities_rescaledFrame hBF hc hinv (hS.scale_pos n) hS.norm_rotation_eq_one N
    have hK : 0 ≤ K N := (hc.jetDensityInequalities N).scale_nonneg
    exact (hjet C N (lam n * K N) _ _ _).1 h6 (ball x 1) ((hb1 x).trans hs) isOpen_ball N le_rfl (K N)
      (mul_le_of_le_one_left hK hl1)
  · filter_upwards [hL.eventually_controlled, hinvev, hsub (‖x‖ + 1), hvolev] with n hc hinv hs hvol
    exact integral_rescaled_jetDensity_le (V := V) hBlow P τ hP hc isOpen_ball hinv (hS.scale_pos n) hS.norm_rotation_eq_one hvol hCv.le (ball x 1)
      ((hb1 x).trans hs) measurableSet_ball
  · intro R ε hε
    set M : ℝ := |K 0| * |R| + 1 with hMdef
    have hM : 0 < M := by positivity
    have t1 : Tendsto (fun n => dist (z n) x₀ + 2 * (lam n * M)) (l : Filter ι) (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.1 hS.tendsto_center).add ((hS.tendsto_scale_zero.mul_const M).const_mul 2)
      simpa using this
    have t2 : Tendsto (fun n => Cv * (K 0 * (lam n * M))) (l : Filter ι) (𝓝 0) := by
      have := ((hS.tendsto_scale_zero.mul_const M).const_mul (K 0)).const_mul Cv
      simpa using this
    have t3 : Tendsto (fun n => lam n ^ 2 * K 0) (l : Filter ι) (𝓝 0) := by
      have := (hS.tendsto_scale_zero.pow 2).mul_const (K 0)
      simpa using this
    filter_upwards [hL.eventually_controlled, hinvev, hsub R, hz, hvolev, hKe, eventually_frameBoundedOn_of_tendstoSmoothLocally_flat hconv R,
      t1.eventually (gt_mem_nhds hL.radius_pos_and_le_one.1), eventually_le_of_tendsto_zero t2 hε, eventually_le_of_tendsto_zero t3 hε] with
      n hc hinv hs hzn hvol hke hfr h1 h2 h3
    have hok := blowUpConfiguration_isSmooth (V := V) hBlow P τ hP hc hinv (hS.scale_pos n) hS.norm_rotation_eq_one
    have hen := integral_rescaled_jetDensity_le (V := V) hBlow P τ hP hc isOpen_ball hinv (hS.scale_pos n) hS.norm_rotation_eq_one hvol hCv.le
      (ball 0 R) hs measurableSet_ball
    have hpt := blowUpConfiguration_pointwise_scaling (V := V) hBlow P τ hP hc hinv (hS.scale_pos n) hS.norm_rotation_eq_one
    have hρ : 0 < lam n * M := mul_pos (hS.scale_pos n) hM
    have hball : ball (z n) (2 * (lam n * M)) ⊆ ball x₀ R₀ := ball_subset_ball' (by linarith)
    have hsubρ : ball (0 : RealFourSpace) R ⊆ rescalingMap (e n) (z n) (lam n) pq ⁻¹' ball (z n) (lam n * M) := by
      intro y hy
      rw [mem_ball_zero_iff] at hy
      simp only [mem_preimage, mem_ball, dist_eq_norm]
      have hlt : ‖e n (z n)‖ * ‖y‖ < M := by
        have : ‖e n (z n)‖ * ‖y‖ ≤ |K 0| * |R| :=
          mul_le_mul (hke.trans (le_abs_self _)) (hy.le.trans (le_abs_self _)) (norm_nonneg _)
            (abs_nonneg _)
        linarith
      calc ‖rescalingMap (e n) (z n) (lam n) pq y - z n‖ ≤ lam n * (‖e n (z n)‖ * ‖y‖) :=
            norm_rescalingMap_sub_le (e n) (z n) hS.norm_rotation_eq_one (hS.scale_pos n).le y
        _ < lam n * M := mul_lt_mul_of_pos_left hlt (hS.scale_pos n)
    have hsm := integral_rescaled_density_sub_fieldStrengthNormSq_le (V := V) hBlow P τ hP hc hinv (hS.scale_pos n) hS.norm_rotation_eq_one hvol hCv.le (lam n * M) hρ
      hball R hsubρ
    refine ⟨hen.1, hen.2, hsm.trans h2, (continuousOn_fieldStrengthNormSq hok.frame_isSmoothOn hok.potential_contDiffOn).mono hs, hfr, fun y hy => ?_⟩
    obtain ⟨hk, hF, hfP, hM', -⟩ := hpt y (hs hy)
    exact ⟨hfP.trans h3, hk, hF, hM'⟩

instance instFactRescaledFamilyConvergence
    [Fact LocalConfigurationBlowUpScaling] [Fact BlowUpFrameTendstoFlat] [Fact JetInequalitiesRestrictLocalLimit] [Fact CoordinatePotentialComparison] : Fact RescaledFamilyBounds := ⟨rescaledFamily_holds⟩

end MonopoleEquations
