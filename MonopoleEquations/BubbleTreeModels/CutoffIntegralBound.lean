import MonopoleEquations.BubbleTreeModels.ChartIndicator
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalBounds

theorem det_ne_zero_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (h : L.IsInvertible) : L.det ≠ 0 := by
  obtain ⟨M, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero

theorem continuous_hasCompactSupport_sq {rt : RealFourSpace → ℝ} (hc : Continuous rt) (hcs : HasCompactSupport rt) :
    Continuous (fun x => rt x ^ 2) ∧ HasCompactSupport (fun x => rt x ^ 2) ∧
      tsupport (fun x => rt x ^ 2) ⊆ tsupport rt :=
  ⟨hc.pow 2, hcs.comp_left (g := fun u : ℝ => u ^ 2) (by norm_num),
    closure_mono fun x hx => by
      simp only [Function.mem_support] at hx ⊢
      exact fun h => hx (by simp [h])⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem exists_integral_outerCutoff_sq_mul_norm_sq_le [Fact IntegralPropertiesHold] (h𝒜 : 𝒜.IsAdmissible) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (C : ChartCutoffs 𝒜)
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
  obtain ⟨hr2c, hr2s, hr2t⟩ := continuous_hasCompactSupport_sq (C.contDiff_innerCutoff_outerCutoff a).2.continuous (C.hasCompactSupport_outerCutoff a).1
  have hU : IsOpen (𝒜.chartTarget a) := h𝒜.isOpen_chartTarget a
  have hsU : tsupport (fun x => C.outerCutoff a x ^ 2) ⊆ 𝒜.chartTarget a := hr2t.trans (C.hasCompactSupport_outerCutoff a).2
  have hkc : ContinuousOn (fun x => ‖χ a x‖ ^ 2) (𝒜.chartTarget a) := (hχ.norm).pow 2
  have hvc : ContinuousOn (fun x => ((𝒟.metric t).frame a).volumeDensity x) (𝒜.chartTarget a) := by
    have h1 : ContinuousOn (fun x => ((𝒟.metric t).frame a x).det) (𝒜.chartTarget a) :=
      ContinuousLinearMap.continuous_det.comp_continuousOn ((𝒟.metric t).frame_isSmoothOn a).contDiffOn.continuousOn
    exact h1.abs.inv₀ fun x hx => abs_ne_zero.mpr (det_ne_zero_of_isInvertible (((𝒟.metric t).frame_isSmoothOn a).isInvertible x hx))
  have hI1 : Integrable (fun x => C.outerCutoff a x ^ 2 * ‖χ a x‖ ^ 2) :=
    (continuous_mul_of_tsupport_subset hr2c hU hsU hkc).integrable_of_hasCompactSupport (hr2s.mul_right)
  have hI2 : Integrable (fun x => C.outerCutoff a x ^ 2 * (‖χ a x‖ ^ 2 * ((𝒟.metric t).frame a).volumeDensity x)) :=
    (continuous_mul_of_tsupport_subset hr2c hU hsU (hkc.mul hvc)).integrable_of_hasCompactSupport (hr2s.mul_right)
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
  have hci := setIntegral_sq_cutoff_mul_le_integral h𝒜 G a (C.contDiff_innerCutoff_outerCutoff a).2.continuous (C.hasCompactSupport_outerCutoff a).1 (C.hasCompactSupport_outerCutoff a).2
    (fun x => (C.cutoffs_nonneg_le_one a x).2.2.1) (fun x => (C.cutoffs_nonneg_le_one a x).2.2.2) hcf
    (fun b x _ => real_inner_self_nonneg)
  rw [hset] at hmono
  have : 0 ≤ max D0 1 := by positivity
  nlinarith

end SampleFunctionalBounds
end MonopoleEquations
