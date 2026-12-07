import MonopoleEquations.NeckSplicingLimits.IntegralAtomDecompositionEstimate
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BumpLocalizedIntegral

theorem volumeDensity_nonneg (e : Frame) (x : RealFourSpace) : 0 ≤ e.volumeDensity x := by
  unfold Frame.volumeDensity; positivity

theorem exists_mem_Icc_tendsto_of_eventually_mem_Icc {ι : Type} (l : Ultrafilter ι) (m : ι → ℝ) {Bd : ℝ}
    (h : ∀ᶠ n in (l : Filter ι), m n ∈ Icc 0 Bd) : ∃ L ∈ Icc 0 Bd, Tendsto m l (𝓝 L) := by
  obtain ⟨L, hL, hle⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map m) (by
    rw [Ultrafilter.coe_map, le_principal_iff]; exact h)
  exact ⟨L, hL, by rwa [Ultrafilter.coe_map] at hle⟩

theorem exists_massConcentratesAt_of_nonneg_of_integral_le {ι : Type} (l : Ultrafilter ι) (u : ι → RealFourSpace → ℝ) (y : RealFourSpace) {r0 Bd : ℝ}
    (hr0 : 0 < r0) (hint : ∀ᶠ n in (l : Filter ι), IntegrableOn (u n) (ball y r0))
    (hnn : ∀ᶠ n in (l : Filter ι), ∀ x ∈ ball y r0, 0 ≤ u n x)
    (hbd : ∀ᶠ n in (l : Filter ι), ∫ x in ball y r0, u n x ≤ Bd) :
    ∃ c, 0 ≤ c ∧ MassConcentratesAt (l : Filter ι) u (fun _ => y) (fun _ => 1) c := by
  have hm : ∀ δ ∈ Ioc 0 r0, ∃ L, Tendsto (fun n => ∫ x in ball y δ, u n x) l (𝓝 L) ∧ 0 ≤ L := by
    intro δ hδ
    have hsub : ball y δ ⊆ ball y r0 := ball_subset_ball hδ.2
    have hev : ∀ᶠ n in (l : Filter ι), (∫ x in ball y δ, u n x) ∈ Icc 0 Bd := by
      filter_upwards [hint, hnn, hbd] with n h1 h2 h3
      refine ⟨setIntegral_nonneg measurableSet_ball fun x hx => h2 x (hsub hx), ?_⟩
      exact (setIntegral_mono_set h1 ((ae_restrict_iff' measurableSet_ball).2
        (Eventually.of_forall fun x hx => h2 x hx)) hsub.eventuallyLE).trans h3
    obtain ⟨L, hL, ht⟩ := exists_mem_Icc_tendsto_of_eventually_mem_Icc l _ hev
    exact ⟨L, ht, hL.1⟩
  choose! L hL hL0 using hm
  have hmono : ∀ δ ∈ Ioc 0 r0, ∀ δ' ∈ Ioc 0 r0, δ ≤ δ' → L δ ≤ L δ' := by
    intro δ hδ δ' hδ' hle
    refine le_of_tendsto_of_tendsto (hL δ hδ) (hL δ' hδ') ?_
    filter_upwards [hint, hnn] with n h1 h2
    exact setIntegral_mono_set (h1.mono_set (ball_subset_ball hδ'.2)) ((ae_restrict_iff' measurableSet_ball).2
      (Eventually.of_forall fun x hx => h2 x (ball_subset_ball hδ'.2 hx))) (ball_subset_ball hle).eventuallyLE
  have hne : (L '' Ioc 0 r0).Nonempty := ⟨_, mem_image_of_mem L ⟨hr0, le_rfl⟩⟩
  have hbb : BddBelow (L '' Ioc 0 r0) := ⟨0, by rintro _ ⟨δ, hδ, rfl⟩; exact hL0 δ hδ⟩
  refine ⟨sInf (L '' Ioc 0 r0), le_csInf hne (by rintro _ ⟨δ, hδ, rfl⟩; exact hL0 δ hδ), ?_⟩
  intro η hη
  obtain ⟨_, ⟨δ₁, hδ₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
    (show sInf (L '' Ioc 0 r0) < sInf (L '' Ioc 0 r0) + η / 2 by linarith)
  refine ⟨δ₁, hδ₁.1, fun δ hδ => ?_⟩
  have hδr : δ ∈ Ioc 0 r0 := ⟨hδ.1, hδ.2.trans hδ₁.2⟩
  have hc1 : sInf (L '' Ioc 0 r0) ≤ L δ := csInf_le hbb (mem_image_of_mem L hδr)
  have hc2 : L δ ≤ L δ₁ := hmono δ hδr δ₁ hδ₁ hδ.2
  filter_upwards [(Metric.tendsto_nhds.1 (hL δ hδr)) (η / 2) (by linarith)] with n hn
  rw [Real.dist_eq, abs_lt] at hn
  simp only [mul_one]
  rw [abs_le]; constructor <;> linarith [hn.1, hn.2]

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace RealFourSpace X] [MeasurableSpace X]
  {𝒜 : FiniteAtlas X}

theorem setIntegral_ball_le_integral_of_nonneg (hA : 𝒜.IsAdmissible) {G : OrthonormalFrameMetric 𝒜} (hG : G.IntegralProperties) (a : Fin 𝒜.numCharts) {y : RealFourSpace} {r : ℝ}
    (hr : 0 < r) (hB : closedBall y (2 * r) ⊆ 𝒜.chartTarget a) {F : 𝒜.LocalFamily ℝ} (hF : 𝒜.IsContinuous F)
    (hnn : ∀ b, ∀ x ∈ 𝒜.chartTarget b, 0 ≤ F b x) :
    ∫ x in ball y r, F a x * (G.frame a).volumeDensity x ≤ G.integral F := by
  have h2r : 0 < 2 * r := by linarith
  have hcont : ContinuousOn (fun x => piecewiseLinearBump y (2 * r) x * (F a x * (G.frame a).volumeDensity x)) (closedBall y (2 * r)) := by
    refine ((continuous_piecewiseLinearBump y _).continuousOn.mul ((hF.2 a).mul ?_)).mono hB
    exact (ContinuousLinearMap.continuous_det.comp_continuousOn (G.frame_isSmoothOn a).contDiffOn.continuousOn).abs.inv₀ fun x hx =>
      abs_ne_zero.mpr (det_ne_zero_of_isInvertible ((G.frame_isSmoothOn a).isInvertible x hx))
  have hnn' : ∀ x ∈ closedBall y (2 * r), 0 ≤ piecewiseLinearBump y (2 * r) x * (F a x * (G.frame a).volumeDensity x) :=
    fun x hx => mul_nonneg (piecewiseLinearBump_nonneg _ _ _) (mul_nonneg (hnn a x (hB hx)) (volumeDensity_nonneg _ _))
  calc ∫ x in ball y r, F a x * (G.frame a).volumeDensity x
      = ∫ x in ball y r, piecewiseLinearBump y (2 * r) x * (F a x * (G.frame a).volumeDensity x) := by
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        rw [piecewiseLinearBump_eq_one h2r (by rw [mem_ball] at hx; linarith), one_mul]
    _ ≤ ∫ x in closedBall y (2 * r), piecewiseLinearBump y (2 * r) x * (F a x * (G.frame a).volumeDensity x) :=
        setIntegral_mono_set (hcont.integrableOn_compact (isCompact_closedBall _ _))
          ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall hnn'))
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).eventuallyLE
    _ = ∫ x in 𝒜.chartTarget a, piecewiseLinearBump y (2 * r) x * (F a x * (G.frame a).volumeDensity x) :=
        (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hA.isOpen_chartTarget a).measurableSet hB
          (fun x hx => by rw [piecewiseLinearBump_eq_zero_of_notMem_closedBall h2r hx.2, zero_mul])).symm
    _ = G.integral (fun b x => 𝒜.localize (chartBump (𝒜.chart a) y (2 * r)) b x * F b x) := (integral_localize_chartBump_mul hA hG a h2r hB hF).symm
    _ ≤ G.integral F := hG.integral_mono (isContinuous_localize_mul hA (continuous_chartBump _ h2r hB) hF) hF fun b x hx =>
        mul_le_of_le_one_left (hnn b x hx) (chartBump_le_one _ _ _ _)

end BumpLocalizedIntegral
end MonopoleEquations
