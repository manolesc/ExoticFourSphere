import MonopoleEquations.NeckSplicingLimits.ChiralOperatorAdjoint
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleRescaledLimit

theorem lintegral_chart_le_integral {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] {𝒜 : FiniteAtlas X} (hA : 𝒜.IsAdmissible) (G : OrthonormalFrameMetric 𝒜) (hG : G.IntegralProperties) {F : 𝒜.LocalFamily ℝ}
    (hF : 𝒜.IsContinuous F) (hF0 : ∀ b x, 0 ≤ F b x) (a : Fin 𝒜.numCharts) {K : Set RealFourSpace} (hK : IsCompact K)
    (hKU : K ⊆ 𝒜.chartTarget a) :
    ∫⁻ x in K, ENNReal.ofReal (F a x * (G.frame a).volumeDensity x) ≤ ENNReal.ofReal (G.integral F) := by
  set S := (𝒜.chart a).symm '' K with hSdef
  have hS : IsCompact S := hK.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono hKU)
  have hmeasS : MeasurableSet S := hS.isClosed.measurableSet
  have hSsrc : S ⊆ (𝒜.chart a).source := by
    rintro _ ⟨x, hx, rfl⟩; exact (𝒜.chart a).map_target (hKU hx)
  have himg : 𝒜.chart a '' S = K := by
    rw [hSdef, Set.image_image]
    conv_rhs => rw [← Set.image_id K]
    exact Set.image_congr fun x hx => (𝒜.chart a).right_inv (hKU hx)
  have hmeas : Measurable fun p => ENNReal.ofReal (𝒜.globalize F p) :=
    ENNReal.measurable_ofReal.comp (hA.continuous_globalize hF).measurable
  have h1 := hG.lintegral_eq_lintegral_chart a hmeas hmeasS hSsrc
  rw [himg] at h1
  have h0 : ∀ p, 0 ≤ 𝒜.globalize F p := fun p => hF0 _ _
  calc ∫⁻ x in K, ENNReal.ofReal (F a x * (G.frame a).volumeDensity x)
      = ∫⁻ x in K, ENNReal.ofReal (𝒜.globalize F ((𝒜.chart a).symm x)) * ENNReal.ofReal ((G.frame a).volumeDensity x) := by
        refine setLIntegral_congr_fun hK.measurableSet ?_
        intro x hx
        simp only []
        rw [hA.globalize_chart_symm hF.1 a x (hKU hx), ENNReal.ofReal_mul (hF0 a x)]
    _ = ∫⁻ p in S, ENNReal.ofReal (𝒜.globalize F p) ∂G.frameVolumeMeasure := h1.symm
    _ ≤ ∫⁻ p, ENNReal.ofReal (𝒜.globalize F p) ∂G.frameVolumeMeasure := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ p, 𝒜.globalize F p ∂G.frameVolumeMeasure) :=
        (ofReal_integral_eq_lintegral_ofReal (hG.integrable_globalize hF) (ae_of_all _ h0)).symm
    _ = ENNReal.ofReal (G.integral F) := rfl

theorem det_smul (c : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) : (c • L).det = c ^ 4 * L.det := by
  show LinearMap.det ((c • L : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) = c ^ 4 * LinearMap.det (L : RealFourSpace →ₗ[ℝ] RealFourSpace)
  rw [ContinuousLinearMap.coe_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]

theorem lintegral_image_affine_eq (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) (hL : L.IsInvertible) (hlam : 0 < lam)
    {Q : Set RealFourSpace} (hQ : MeasurableSet Q) (G : RealFourSpace → ENNReal) :
    ∫⁻ x in (fun y => z + lam • L y) '' Q, G x =
      ∫⁻ y in Q, ENNReal.ofReal (lam ^ 4 * |L.det|) * G (z + lam • L y) := by
  have hd : ∀ y ∈ Q, HasFDerivWithinAt (fun y => z + lam • L y) (lam • L) Q y := fun y _ =>
    ((L.hasFDerivAt.const_smul lam).const_add z).hasFDerivWithinAt
  have hinj : Set.InjOn (fun y => z + lam • L y) Q := by
    obtain ⟨M, rfl⟩ := hL
    intro y _ y' _ h
    have h2 : lam • (M : RealFourSpace →L[ℝ] RealFourSpace) y = lam • (M : RealFourSpace →L[ℝ] RealFourSpace) y' := add_left_cancel h
    have h3 := smul_right_injective RealFourSpace hlam.ne' h2
    exact M.injective h3
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hQ hd hinj G]
  refine setLIntegral_congr_fun hQ ?_
  intro y _
  rw [det_smul, abs_mul, abs_pow, abs_of_pos hlam]

theorem eventually_one_le_mul_volumeDensity {ι : Type} {l : Filter ι} (e : ι → Frame) {Q : Set RealFourSpace}
    (hu : TendstoUniformlyOn e Frame.flat l Q) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in l, ∀ y ∈ Q, 1 ≤ (1 + η) * (e n).volumeDensity y := by
  have hc : ContinuousAt (fun F : RealFourSpace →L[ℝ] RealFourSpace => F.det) (ContinuousLinearMap.id ℝ RealFourSpace) :=
    ContinuousLinearMap.continuous_det.continuousAt
  have hid : (ContinuousLinearMap.id ℝ RealFourSpace).det = 1 := by
    show LinearMap.det (LinearMap.id : RealFourSpace →ₗ[ℝ] RealFourSpace) = 1
    exact LinearMap.det_id
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hc (min η (1 / 2)) (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ hδ] with n hn y hy
  have h1 := hδ' (by rw [dist_comm]; exact hn y hy)
  rw [hid, Real.dist_eq] at h1
  have hlt1 : |(e n y).det - 1| < η := lt_of_lt_of_le h1 (min_le_left _ _)
  have hlt2 : |(e n y).det - 1| < 1 / 2 := lt_of_lt_of_le h1 (min_le_right _ _)
  have hpos : 0 < (e n y).det := by linarith [(abs_lt.1 hlt2).1]
  have hle : |(e n y).det| ≤ 1 + η := by rw [abs_of_pos hpos]; linarith [(abs_lt.1 hlt1).2]
  show 1 ≤ (1 + η) * |(e n y).det|⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (abs_pos.2 hpos.ne')]
  linarith

end BubbleRescaledLimit
end MonopoleEquations
