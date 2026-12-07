import MonopoleEquations.BubbleTreeModels.TransportedSectionAffineIntegral
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalConvergence.ChartCutoffEstimates
section

theorem integrable_integral_comp_affine_of_integrable {H : RealFourSpace → ℝ} (hH : Integrable H) (y : RealFourSpace) (L : RealFourSpace →L[ℝ] RealFourSpace) (hL : L.det ≠ 0) :
    Integrable (fun z => H (y + L z)) ∧ ∫ z, H (y + L z) = |L.det|⁻¹ * ∫ u, H u := by
  have hL' : LinearMap.det (L : RealFourSpace →ₗ[ℝ] RealFourSpace) ≠ 0 := hL
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure RealFourSpace) hL'
  have hH' : Integrable (fun u => H (y + u)) := hH.comp_add_left y
  have hc : ENNReal.ofReal |(LinearMap.det (L : RealFourSpace →ₗ[ℝ] RealFourSpace))⁻¹| ≠ ⊤ := ENNReal.ofReal_ne_top
  have hLm : AEMeasurable (fun z => (L : RealFourSpace →ₗ[ℝ] RealFourSpace) z) volume := L.continuous.aemeasurable
  have hmap' : Measure.map (fun z => (L : RealFourSpace →ₗ[ℝ] RealFourSpace) z) volume =
      ENNReal.ofReal |(LinearMap.det (L : RealFourSpace →ₗ[ℝ] RealFourSpace))⁻¹| • volume := hmap
  have hI : Integrable (fun u => H (y + u)) (Measure.map (fun z => (L : RealFourSpace →ₗ[ℝ] RealFourSpace) z) volume) := by
    rw [hmap']; exact hH'.smul_measure hc
  refine ⟨(integrable_map_measure hI.aestronglyMeasurable hLm).mp hI, ?_⟩
  have := integral_map hLm hI.aestronglyMeasurable
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [← this, show Measure.map (fun z => L z) volume = _ from hmap, integral_smul_measure, integral_add_left_eq_self, ENNReal.toReal_ofReal (abs_nonneg _),
    smul_eq_mul, abs_inv]

theorem continuous_mul_of_continuousOn_of_tsupport_subset {E : Type} [TopologicalSpace E] {ρ k : E → ℝ} {U : Set E} (hρ : Continuous ρ)
    (hU : IsOpen U) (hs : tsupport ρ ⊆ U) (hk : ContinuousOn k U) : Continuous (fun x => ρ x * k x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact hρ.continuousAt.mul (hk.continuousAt (hU.mem_nhds hx))
  · have h0 : (fun x => ρ x * k x) =ᶠ[𝓝 x] fun _ => 0 := by
      have := (notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hs h))
      filter_upwards [this] with z hz
      simp [hz]
    exact (continuousAt_const.congr h0.symm)

theorem norm_eq_one_of_star_mul_self_eq_one {a : ℍ} (h : star a * a = 1) : ‖a‖ = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self] at h
  have h2 : ‖a‖ * ‖a‖ = 1 := by simpa using congrArg QuaternionAlgebra.re h
  nlinarith [norm_nonneg a]

theorem star_mul_self_eq_one_of_norm_eq_one {a : ℍ} (h : ‖a‖ = 1) : star a * a = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h]; simp

theorem norm_quaternionAction_apply_of_norm_eq_one {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r s : ℕ} {P : QuaternionicRepresentation r s V}
    (hP : P.IsQuaternionicUnitary) {a : ℍ} (ha : ‖a‖ = 1) (w : V) : ‖P.quaternionMul a w‖ = ‖w‖ := by
  have h1 : ⟪P.quaternionMul a w, P.quaternionMul a w⟫ = ⟪w, w⟫ := by
    rw [hP.inner_quaternionMul_left, ← ContinuousLinearMap.mul_apply, ← hP.quaternionMul_mul, star_mul_self_eq_one_of_norm_eq_one ha, hP.quaternionMul_one]; rfl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have := norm_nonneg (P.quaternionMul a w); have := norm_nonneg w
  nlinarith

theorem norm_groupAction_apply_of_mem_unitary {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r s : ℕ} {P : QuaternionicRepresentation r s V}
    (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (w : V) : ‖P.groupAction g w‖ = ‖w‖ := by
  have h1 : ⟪P.groupAction g w, P.groupAction g w⟫ = ⟪w, w⟫ := by
    rw [hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, Unitary.star_mul_self_of_mem hg,
      hP.groupAction_one]; rfl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have := norm_nonneg (P.groupAction g w); have := norm_nonneg w
  nlinarith

end
section

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

def extendByZero (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) (f : RealFourSpace → ℝ) : X → ℝ := (𝒜.chart a).source.indicator fun p => f (𝒜.chart a p)

theorem extendByZero_eq_zero_of_not_mem_image (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) {f : RealFourSpace → ℝ} {p : X}
    (hp : p ∉ (𝒜.chart a).symm '' tsupport f) : extendByZero 𝒜 a f p = 0 := by
  unfold extendByZero
  by_cases h : p ∈ (𝒜.chart a).source
  · rw [indicator_of_mem h]
    by_contra hne
    exact hp ⟨𝒜.chart a p, subset_tsupport _ hne, (𝒜.chart a).left_inv h⟩
  · rw [indicator_of_notMem h]

theorem continuous_extendByZero (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) {f : RealFourSpace → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ 𝒜.chartTarget a) : Continuous (extendByZero 𝒜 a f) := by
  have hK : IsCompact ((𝒜.chart a).symm '' tsupport f) :=
    hc.isCompact.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono hs)
  have hKs : (𝒜.chart a).symm '' tsupport f ⊆ (𝒜.chart a).source := by
    rintro _ ⟨x, hx, rfl⟩; exact (𝒜.chart a).map_target (hs hx)
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ (𝒜.chart a).source
  · have h1 : ContinuousOn (fun p => f (𝒜.chart a p)) (𝒜.chart a).source :=
      hf.comp_continuousOn (𝒜.chart a).continuousOn
    have h2 : extendByZero 𝒜 a f =ᶠ[𝓝 p] fun p => f (𝒜.chart a p) := by
      filter_upwards [(𝒜.chart a).open_source.mem_nhds hp] with q hq
      simp [extendByZero, indicator_of_mem hq]
    exact (h1.continuousAt ((𝒜.chart a).open_source.mem_nhds hp)).congr h2.symm
  · have hpK : p ∉ (𝒜.chart a).symm '' tsupport f := fun h => hp (hKs h)
    have h2 : extendByZero 𝒜 a f =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with q hq
      exact extendByZero_eq_zero_of_not_mem_image 𝒜 a hq
    exact continuousAt_const.congr h2.symm

theorem extendByZero_nonneg_and_le_one (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) {f : RealFourSpace → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (p : X) :
    0 ≤ extendByZero 𝒜 a f p ∧ extendByZero 𝒜 a f p ≤ 1 := by
  unfold extendByZero
  by_cases h : p ∈ (𝒜.chart a).source
  · rw [indicator_of_mem h]; exact ⟨h0 _, h1 _⟩
  · rw [indicator_of_notMem h]; simp

theorem setIntegral_sq_cutoff_mul_volumeDensity_le_integral [Fact IntegralPropertiesHold] (h𝒜 : 𝒜.IsAdmissible) (G : OrthonormalFrameMetric 𝒜) (a : Fin 𝒜.numCharts) {rt : RealFourSpace → ℝ}
    (hc : Continuous rt) (hcs : HasCompactSupport rt) (hs : tsupport rt ⊆ 𝒜.chartTarget a)
    (h0 : ∀ x, 0 ≤ rt x) (h1 : ∀ x, rt x ≤ 1) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f)
    (hf0 : ∀ b, ∀ x ∈ 𝒜.chartTarget b, 0 ≤ f b x) :
    ∫ x in 𝒜.chartTarget a, rt x ^ 2 * f a x * (G.frame a).volumeDensity x ≤ G.integral f := by
  have hM : G.IntegralProperties := (Fact.out (p := IntegralPropertiesHold)) G
  set F : X → ℝ := fun p => extendByZero 𝒜 a rt p ^ 2 * 𝒜.globalize f p with hF
  have hFc : Continuous F := ((continuous_extendByZero 𝒜 a hc hcs hs).pow 2).mul (h𝒜.continuous_globalize hf)
  have hh : 𝒜.IsContinuous (𝒜.localize F) := h𝒜.continuous_localize hFc
  have e1 : G.integral (𝒜.localize F) = ∫ x in 𝒜.chartTarget a, 𝒜.localize F a x * (G.frame a).volumeDensity x := by
    refine hM.int_eq_setIntegral_chart_of_isCompact a hh hcs.isCompact hs (fun p hp => ?_)
    rw [h𝒜.globalize_localize]
    simp [hF, extendByZero_eq_zero_of_not_mem_image 𝒜 a hp]
  have e2 : ∫ x in 𝒜.chartTarget a, 𝒜.localize F a x * (G.frame a).volumeDensity x =
      ∫ x in 𝒜.chartTarget a, rt x ^ 2 * f a x * (G.frame a).volumeDensity x := by
    refine setIntegral_congr_fun ((h𝒜.isOpen_chartTarget a).measurableSet) (fun x hx => ?_)
    have hsx : (𝒜.chart a).symm x ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hx
    simp only [FiniteAtlas.localize, Function.comp, hF, extendByZero, indicator_of_mem hsx, (𝒜.chart a).right_inv hx,
      h𝒜.globalize_chart_symm hf.1 a x hx]
  have e3 : G.integral (𝒜.localize F) ≤ G.integral f := by
    refine hM.integral_mono hh hf (fun b x hx => ?_)
    simp only [FiniteAtlas.localize, Function.comp, hF, h𝒜.globalize_chart_symm hf.1 b x hx]
    have := extendByZero_nonneg_and_le_one 𝒜 a h0 h1 ((𝒜.chart b).symm x)
    have := hf0 b x hx
    have : extendByZero 𝒜 a rt ((𝒜.chart b).symm x) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  rw [← e2, ← e1]; exact e3

end
section

theorem det_ne_zero_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (h : L.IsInvertible) : L.det ≠ 0 := by
  obtain ⟨M, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero

theorem continuous_hasCompactSupport_sq_cutoff {rt : RealFourSpace → ℝ} (hc : Continuous rt) (hcs : HasCompactSupport rt) :
    Continuous (fun x => rt x ^ 2) ∧ HasCompactSupport (fun x => rt x ^ 2) ∧
      tsupport (fun x => rt x ^ 2) ⊆ tsupport rt :=
  ⟨hc.pow 2, hcs.comp_left (g := fun u : ℝ => u ^ 2) (by norm_num),
    closure_mono fun x hx => by
      simp only [Function.mem_support] at hx ⊢
      exact fun h => hx (by simp [h])⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem exists_bound_integral_sq_cutoff_mul_norm_sq [Fact IntegralPropertiesHold] (h𝒜 : 𝒜.IsAdmissible) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (C : ChartCutoffs 𝒜)
    (a : Fin 𝒜.numCharts) (R : ℝ) : ∃ D Vb : ℝ, 0 ≤ D ∧ 0 ≤ Vb ∧
    (∀ t, |t| ≤ R → ∀ y ∈ tsupport (C.outerCutoff a), ((𝒟.metric t).frame a).volumeDensity y ≤ Vb) ∧
    ∀ (G : OrthonormalFrameMetric 𝒜) (t : ℝ), |t| ≤ R → G.frame a = (𝒟.metric t).frame a → ∀ (χ : 𝒜.LocalFamily V),
      ContinuousOn (χ a) (𝒜.chartTarget a) → 𝒜.IsContinuous (fun b x => ⟪χ b x, χ b x⟫) →
      G.integral (fun b x => ⟪χ b x, χ b x⟫) ≤ 1 →
      Integrable (fun x => C.outerCutoff a x ^ 2 * ‖χ a x‖ ^ 2) ∧ ∫ x, C.outerCutoff a x ^ 2 * ‖χ a x‖ ^ 2 ≤ D := by
  set K : Set (ℝ × RealFourSpace) := Icc (-R) R ×ˢ tsupport (C.outerCutoff a) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (C.hasCompactSupport_outerCutoff a).1.isCompact
  have hKU : K ⊆ univ ×ˢ 𝒜.chartTarget a := prod_mono (subset_univ _) (C.hasCompactSupport_outerCutoff a).2
  have hcont : ContinuousOn (fun z : ℝ × RealFourSpace => (𝒟.metric z.1).frame a z.2) K :=
    (𝒟.isSmoothFamily_metric a).continuousOn.mono hKU
  have hdet : ContinuousOn (fun z : ℝ × RealFourSpace => ((𝒟.metric z.1).frame a z.2).det) K :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hcont
  have hne : ∀ z ∈ K, ((𝒟.metric z.1).frame a z.2).det ≠ 0 := fun z hz =>
    det_ne_zero_of_isInvertible (((𝒟.metric z.1).frame_isSmoothOn a).isInvertible z.2 ((C.hasCompactSupport_outerCutoff a).2 hz.2))
  obtain ⟨D0, hD0⟩ := hKc.exists_bound_of_continuousOn hdet
  have hvolc : ContinuousOn (fun z : ℝ × RealFourSpace => |((𝒟.metric z.1).frame a z.2).det|⁻¹) K :=
    hdet.abs.inv₀ fun z hz => abs_ne_zero.mpr (hne z hz)
  obtain ⟨Vbd, hVbd⟩ := hKc.exists_bound_of_continuousOn hvolc
  have hmemK : ∀ t, |t| ≤ R → ∀ y ∈ tsupport (C.outerCutoff a), ((t, y) : ℝ × RealFourSpace) ∈ K :=
    fun t ht y hy => ⟨abs_le.mp ht, hy⟩
  refine ⟨max D0 1, max Vbd 0, by positivity, le_max_right _ _, fun t ht y hy => ?_, ?_⟩
  · have := hVbd _ (hmemK t ht y hy)
    simp only [Real.norm_eq_abs, abs_inv, abs_abs] at this
    simp only [Frame.volumeDensity]
    exact this.trans (le_max_left _ _)
  intro G t ht hG χ hχ hcf hint
  obtain ⟨hr2c, hr2s, hr2t⟩ := continuous_hasCompactSupport_sq_cutoff (C.contDiff_innerCutoff_outerCutoff a).2.continuous (C.hasCompactSupport_outerCutoff a).1
  have hU : IsOpen (𝒜.chartTarget a) := h𝒜.isOpen_chartTarget a
  have hsU : tsupport (fun x => C.outerCutoff a x ^ 2) ⊆ 𝒜.chartTarget a := hr2t.trans (C.hasCompactSupport_outerCutoff a).2
  have hkc : ContinuousOn (fun x => ‖χ a x‖ ^ 2) (𝒜.chartTarget a) := (hχ.norm).pow 2
  have hvc : ContinuousOn (fun x => ((𝒟.metric t).frame a).volumeDensity x) (𝒜.chartTarget a) := by
    have h1 : ContinuousOn (fun x => ((𝒟.metric t).frame a x).det) (𝒜.chartTarget a) :=
      ContinuousLinearMap.continuous_det.comp_continuousOn ((𝒟.metric t).frame_isSmoothOn a).contDiffOn.continuousOn
    exact h1.abs.inv₀ fun x hx => abs_ne_zero.mpr (det_ne_zero_of_isInvertible (((𝒟.metric t).frame_isSmoothOn a).isInvertible x hx))
  have hI1 : Integrable (fun x => C.outerCutoff a x ^ 2 * ‖χ a x‖ ^ 2) :=
    (continuous_mul_of_continuousOn_of_tsupport_subset hr2c hU hsU hkc).integrable_of_hasCompactSupport (hr2s.mul_right)
  have hI2 : Integrable (fun x => C.outerCutoff a x ^ 2 * (‖χ a x‖ ^ 2 * ((𝒟.metric t).frame a).volumeDensity x)) :=
    (continuous_mul_of_continuousOn_of_tsupport_subset hr2c hU hsU (hkc.mul hvc)).integrable_of_hasCompactSupport (hr2s.mul_right)
  refine ⟨hI1, ?_⟩
  have hpt : ∀ x, C.outerCutoff a x ^ 2 * ‖χ a x‖ ^ 2 ≤
      max D0 1 * (C.outerCutoff a x ^ 2 * (‖χ a x‖ ^ 2 * ((𝒟.metric t).frame a).volumeDensity x)) := by
    intro x
    by_cases hx : C.outerCutoff a x = 0
    · simp [hx]
    have hxs : x ∈ tsupport (C.outerCutoff a) := subset_tsupport _ hx
    have hz := hmemK t ht x hxs
    have hd := hD0 _ hz
    have hn := hne _ hz
    simp only [Real.norm_eq_abs] at hd hn
    have hpos : 0 < |((𝒟.metric t).frame a x).det| := abs_pos.mpr hn
    have h1 : 1 ≤ max D0 1 * ((𝒟.metric t).frame a).volumeDensity x := by
      simp only [Frame.volumeDensity]
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
      exact hd.trans (le_max_left _ _)
    have h2 : 0 ≤ C.outerCutoff a x ^ 2 * ‖χ a x‖ ^ 2 := by positivity
    nlinarith
  have hmono := integral_mono hI1 (hI2.const_mul (max D0 1)) hpt
  rw [integral_const_mul] at hmono
  have hset : ∫ x, C.outerCutoff a x ^ 2 * (‖χ a x‖ ^ 2 * ((𝒟.metric t).frame a).volumeDensity x) =
      ∫ x in 𝒜.chartTarget a, C.outerCutoff a x ^ 2 * (fun b x => ⟪χ b x, χ b x⟫) a x * (G.frame a).volumeDensity x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := 𝒜.chartTarget a)]
    · refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
      simp only [hG, real_inner_self_eq_norm_sq]; ring
    · intro x hx
      have : C.outerCutoff a x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx ((C.hasCompactSupport_outerCutoff a).2 h)
      simp [this]
  have hci := setIntegral_sq_cutoff_mul_volumeDensity_le_integral h𝒜 G a (C.contDiff_innerCutoff_outerCutoff a).2.continuous (C.hasCompactSupport_outerCutoff a).1 (C.hasCompactSupport_outerCutoff a).2
    (fun x => (C.cutoffs_nonneg_le_one a x).2.2.1) (fun x => (C.cutoffs_nonneg_le_one a x).2.2.2) hcf
    (fun b x _ => real_inner_self_nonneg)
  rw [hset] at hmono
  have : 0 ≤ max D0 1 := by positivity
  nlinarith

end

end SampleFunctionalConvergence.ChartCutoffEstimates
end MonopoleEquations
