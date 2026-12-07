import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CovariantSectionLimits
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_groupAction_of_mem_unitary (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (u w : V) :
    ⟪P.groupAction g u, P.groupAction g w⟫ = ⟪u, w⟫ := by
  rw [hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, Unitary.star_mul_self_of_mem hg,
    hP.groupAction_one, ContinuousLinearMap.one_apply]

theorem abs_inner_le_half_mul_add {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {t : ℝ} (ht : 0 < t)
    (u v : W) : |⟪u, v⟫| ≤ t / 2 * ⟪u, u⟫ + 1 / (2 * t) * ⟪v, v⟫ := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h1 := abs_real_inner_le_norm u v
  have h2 : t / 2 * ‖u‖ ^ 2 + 1 / (2 * t) * ‖v‖ ^ 2 - ‖u‖ * ‖v‖ = (t * ‖u‖ - ‖v‖) ^ 2 / (2 * t) := by
    field_simp
    ring
  have h3 : 0 ≤ (t * ‖u‖ - ‖v‖) ^ 2 / (2 * t) := by positivity
  linarith

theorem volumeDensity_nonneg (e : Frame) (x : RealFourSpace) : 0 ≤ e.volumeDensity x := inv_nonneg.2 (abs_nonneg _)

theorem det_ne_zero_of_isInvertible {M : RealFourSpace →L[ℝ] RealFourSpace} (h : M.IsInvertible) : M.det ≠ 0 := by
  obtain ⟨A, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

theorem continuousOn_volumeDensity {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContinuousOn e.volumeDensity U := by
  have h1 : ContinuousOn (fun x => (e x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn he.contDiffOn.continuousOn
  exact (h1.abs).inv₀ fun x hx => abs_ne_zero.2 (det_ne_zero_of_isInvertible (he.isInvertible x hx))

section
variable {ι E W W' W'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [NormedSpace ℝ W''] [FiniteDimensional ℝ W'']
  {l : Ultrafilter ι} {U : Set E}

theorem tendstoSmoothLocally_congr_of_eventuallyEqOn [Fact TendstoSmoothLocallyClosureProperties] {f g : ι → E → W} {f' g' : E → W} (h : TendstoSmoothLocally (l : Filter ι) U f f')
    (he : EqOn g' f' U) (hl : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), EqOn (g n) (f n) (ball x ρ)) :
    TendstoSmoothLocally (l : Filter ι) U g g' :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι E W ℝ ℝ l U).1 f g f' g' h he hl

theorem tendstoSmoothLocally_bilinear_apply [Fact TendstoSmoothLocallyClosureProperties] {f : ι → E → W} {f' : E → W} {g : ι → E → W'} {g' : E → W'}
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (hg : TendstoSmoothLocally (l : Filter ι) U g g') (β : W →L[ℝ] W' →L[ℝ] W'') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => β (f n x) (g n x)) fun x => β (f' x) (g' x) :=
  (((Fact.out : TendstoSmoothLocallyClosureProperties) ι E W W' W'' l U).2.2.2.1 f f' g g' hf hg).2 β

theorem tendstoUniformlyOn_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] {f : ι → E → W} {f' : E → W} (h : TendstoSmoothLocally (l : Filter ι) U f f') {K : Set E}
    (hK : K ⊆ U) (hKc : IsCompact K) : TendstoUniformlyOn f f' l K :=
  ((((Fact.out : TendstoSmoothLocallyProperties) ι E W U f f').1 l h).2.2.2.1 K hK hKc).1
end

theorem massConcentratesAt_mul_of_abs_le_half_mul_add {ι : Type} {l : Filter ι} {y : RealFourSpace} {δ₁ : ℝ} (hδ₁ : 0 < δ₁) {f F G w : ι → RealFourSpace → ℝ}
    (hF : MassConcentratesAt l (fun n x => F n x * w n x) (fun _ => y) (fun _ => 1) 0)
    (hpt : ∀ᶠ n in l, ∀ x ∈ closedBall y δ₁, (∀ t > 0, |f n x| ≤ t / 2 * F n x + 1 / (2 * t) * G n x) ∧
      0 ≤ w n x)
    (hcont : ∀ᶠ n in l, ContinuousOn (f n) (closedBall y δ₁) ∧ ContinuousOn (F n) (closedBall y δ₁) ∧
      ContinuousOn (G n) (closedBall y δ₁) ∧ ContinuousOn (w n) (closedBall y δ₁))
    (hG : ∀ᶠ n in l, ∀ δ ∈ Ioc 0 δ₁, ∫ x in ball y δ, G n x * w n x ≤ 1) :
    MassConcentratesAt l (fun n x => f n x * w n x) (fun _ => y) (fun _ => 1) 0 := by
  intro η hη
  obtain ⟨δ₀, hδ₀, hc⟩ := hF (η ^ 2) (by positivity)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun δ hδ => ?_⟩
  have hδa : δ ∈ Ioc 0 δ₀ := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hδb : δ ∈ Ioc 0 δ₁ := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  filter_upwards [hc δ hδa, hpt, hcont, hG] with n h1 h2 h3 h4
  simp only [mul_one, sub_zero] at h1 ⊢
  have hsub : ball y δ ⊆ closedBall y δ₁ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hδb.2)
  have hint : ∀ {φ : RealFourSpace → ℝ}, ContinuousOn φ (closedBall y δ₁) → IntegrableOn φ (ball y δ) :=
    fun hφ => (hφ.integrableOn_compact (isCompact_closedBall y δ₁)).mono_set hsub
  set t := 1 / η with ht_def
  have ht : 0 < t := by positivity
  have hfw : IntegrableOn (fun x => f n x * w n x) (ball y δ) := hint (h3.1.mul h3.2.2.2)
  have hFw : IntegrableOn (fun x => F n x * w n x) (ball y δ) := hint (h3.2.1.mul h3.2.2.2)
  have hGw : IntegrableOn (fun x => G n x * w n x) (ball y δ) := hint (h3.2.2.1.mul h3.2.2.2)
  have hb : ∀ x ∈ ball y δ, ‖f n x * w n x‖ ≤
      t / 2 * (F n x * w n x) + 1 / (2 * t) * (G n x * w n x) := by
    intro x hx
    obtain ⟨hp, hw⟩ := h2 x (hsub hx)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    have := mul_le_mul_of_nonneg_right (hp t ht) hw
    linarith
  have hF1 : ∫ x in ball y δ, F n x * w n x ≤ η ^ 2 := (abs_le.1 h1).2
  have hG1 := h4 δ hδb
  have hfin : t / 2 * η ^ 2 + 1 / (2 * t) * 1 = η := by
    rw [ht_def]; field_simp; ring
  calc |∫ x in ball y δ, f n x * w n x| = ‖∫ x in ball y δ, f n x * w n x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in ball y δ, ‖f n x * w n x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in ball y δ, (t / 2 * (F n x * w n x) + 1 / (2 * t) * (G n x * w n x)) :=
        setIntegral_mono_on hfw.norm ((hFw.const_mul _).add (hGw.const_mul _)) measurableSet_ball hb
    _ = t / 2 * (∫ x in ball y δ, F n x * w n x) + 1 / (2 * t) * (∫ x in ball y δ, G n x * w n x) := by
        rw [← integral_const_mul, ← integral_const_mul]
        exact integral_add (hFw.const_mul _) (hGw.const_mul _)
    _ ≤ t / 2 * η ^ 2 + 1 / (2 * t) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hF1 (by positivity : (0 : ℝ) ≤ t / 2))
          (mul_le_mul_of_nonneg_left hG1 (by positivity : (0 : ℝ) ≤ 1 / (2 * t)))
    _ = η := hfin

theorem setIntegral_ball_le_integral [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
    [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
    (G : OrthonormalFrameMetric 𝒜) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ f a x) (a : Fin 𝒜.numCharts)
    {y : RealFourSpace} {δ : ℝ} (hb : ball y δ ⊆ 𝒜.chartTarget a) :
    ∫ x in ball y δ, f a x * (G.frame a).volumeDensity x ≤ G.integral f := by
  have hM : G.IntegralProperties := ‹Fact IntegralPropertiesHold›.out G
  have hA : 𝒜.IsAdmissible := ‹Fact AtlasPropertiesHold›.out 𝒜
  have hS : (𝒜.chart a).symm '' ball y δ = (𝒜.chart a).source ∩ 𝒜.chart a ⁻¹' ball y δ :=
    (𝒜.chart a).symm_image_eq_source_inter_preimage hb
  have hSo : IsOpen ((𝒜.chart a).symm '' ball y δ) := hS ▸ (𝒜.chart a).isOpen_inter_preimage isOpen_ball
  have hSs : (𝒜.chart a).symm '' ball y δ ⊆ (𝒜.chart a).source := hS ▸ inter_subset_left
  have himg : 𝒜.chart a '' ((𝒜.chart a).symm '' ball y δ) = ball y δ :=
    (𝒜.chart a).toPartialEquiv.image_symm_image_of_subset_target hb
  have hgc : Continuous (𝒜.globalize f) := hA.continuous_globalize hf
  have hg0 : ∀ p, 0 ≤ 𝒜.globalize f p := fun p => h0 _ _ ((𝒜.chart _).map_source (hA.mem_chart_chartIndex_source p))
  have hL := hM.lintegral_eq_lintegral_chart a (f := fun p => ENNReal.ofReal (𝒜.globalize f p))
    (ENNReal.measurable_ofReal.comp hgc.measurable) hSo.measurableSet hSs
  rw [himg] at hL
  have hvc : ContinuousOn (G.frame a).volumeDensity (𝒜.chartTarget a) := continuousOn_volumeDensity (G.frame_isSmoothOn a)
  have e1 : ∫ x in ball y δ, f a x * (G.frame a).volumeDensity x = (∫⁻ x in ball y δ,
      ENNReal.ofReal (𝒜.globalize f ((𝒜.chart a).symm x)) * ENNReal.ofReal ((G.frame a).volumeDensity x)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae]
    · congr 1
      refine setLIntegral_congr_fun measurableSet_ball (fun x hx => ?_)
      rw [hA.globalize_chart_symm hf.1 a x (hb hx), ENNReal.ofReal_mul (h0 a x (hb hx))]
    · exact (ae_restrict_mem measurableSet_ball).mono fun x hx =>
        mul_nonneg (h0 a x (hb hx)) (volumeDensity_nonneg _ _)
    · exact (((hf.2 a).mul hvc).mono hb).aestronglyMeasurable measurableSet_ball
  have e2 : ∫ p in (𝒜.chart a).symm '' ball y δ, 𝒜.globalize f p ∂G.frameVolumeMeasure =
      (∫⁻ p in (𝒜.chart a).symm '' ball y δ, ENNReal.ofReal (𝒜.globalize f p) ∂G.frameVolumeMeasure).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => hg0 p) hgc.aestronglyMeasurable
  rw [e1, ← hL, ← e2]
  have := hM.isFiniteMeasure_volume
  exact setIntegral_le_integral (hM.integrable_globalize hf) (Eventually.of_forall fun p => hg0 p)

end CovariantSectionLimits
end MonopoleEquations
