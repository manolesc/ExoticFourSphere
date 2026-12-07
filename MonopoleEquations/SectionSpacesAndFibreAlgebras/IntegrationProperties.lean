import MonopoleEquations.SectionSpacesAndFibreAlgebras.ChartImageIntegral
open scoped Topology ContDiff Manifold
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open ChartIntegral

theorem integrationProperties_hold [Fact AtlasShrinkingExists] [Fact VolumeRestrictChartEq] : IntegralOfCompatibleFamily := by
  intro X _ _ _ _ _ _ _ 𝒜 G
  have hM := fun a => (@Fact.out VolumeRestrictChartEq _) G a
  have hfin : IsFiniteMeasure G.frameVolumeMeasure := by
    obtain ⟨K⟩ := ((Fact.out : AtlasShrinkingExists) X 𝒜).2.1
    constructor
    have hcov : (univ : Set X) ⊆ ⋃ a, (𝒜.chart a).symm '' K.compactPiece a := fun p _ => by
      obtain ⟨a, hs, hi⟩ := K.exists_mem_interior p
      exact mem_iUnion.2 ⟨a, _, interior_subset hi, (𝒜.chart a).left_inv hs⟩
    calc G.frameVolumeMeasure univ ≤ G.frameVolumeMeasure (⋃ a, (𝒜.chart a).symm '' K.compactPiece a) := measure_mono hcov
      _ ≤ ∑ a, G.frameVolumeMeasure ((𝒜.chart a).symm '' K.compactPiece a) := measure_iUnion_fintype_le _ _
      _ < ⊤ := ENNReal.sum_lt_top.2 fun a _ =>
        volume_chart_symm_image_lt_top G (hM a) (K.isCompact a) (K.subset_chartTarget a)
  have hint : ∀ f : 𝒜.LocalFamily ℝ, 𝒜.IsCompatible f → (∀ a, ContinuousOn (f a) (𝒜.chartTarget a)) →
      Integrable (𝒜.globalize f) G.frameVolumeMeasure := fun f hf hc =>
    integrableOn_univ.1 ((continuous_globalize hf hc).continuousOn.integrableOn_compact isCompact_univ)
  refine ⟨hfin, fun f hf hc => ⟨continuous_globalize hf hc, hint f hf hc, fun a x hx => globalize_chart_symm_apply hf hx⟩,
    ?_, ?_⟩
  · intro f a L hf hc hL hLU hsupp
    unfold OrthonormalFrameMetric.integral
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (𝒜.chart a).symm '' L) ?_]
    · rw [setIntegral_chart_symm_image G (hM a) hL hLU (continuous_globalize hf hc)]
      exact setIntegral_congr_fun hL.measurableSet fun x hx => by rw [globalize_chart_symm_apply hf (hLU hx)]
    · intro p hp
      by_contra h
      obtain ⟨hs, hl⟩ := hsupp p h
      exact hp ⟨_, hl, (𝒜.chart a).left_inv hs⟩
  · intro K
    choose M hM' using fun a => exists_volumeDensity_le_of_isCompact (G.frame_isSmoothOn a) (K.isCompact a) (K.subset_chartTarget a)
    choose B hB hB' using fun a => exists_one_le_mul_volumeDensity_of_isCompact (G.frame_isSmoothOn a) (K.isCompact a) (K.subset_chartTarget a)
    have hMs : 0 ≤ ∑ a, |M a| := Finset.sum_nonneg fun a _ => abs_nonneg (M a)
    have hBs : 0 ≤ ∑ a, B a := Finset.sum_nonneg fun a _ => (hB a).le
    refine ⟨∑ a, |M a| + ∑ a, B a + 1, by linarith, fun f hf hc hnn => ?_⟩
    have hg := hint f hf hc
    have hgn : ∀ p, 0 ≤ 𝒜.globalize f p := fun p =>
      hnn _ _ ((𝒜.chart _).map_source (𝒜.exists_mem_chart_source p).choose_spec)
    have hmeasPiece : ∀ a, MeasurableSet ((𝒜.chart a).symm '' K.compactPiece a) := fun a => measurableSet_chart_symm_image (K.isCompact a) (K.subset_chartTarget a)
    have hloc : ∀ a, ∫ p in (𝒜.chart a).symm '' K.compactPiece a, 𝒜.globalize f p ∂G.frameVolumeMeasure =
        ∫ x in K.compactPiece a, f a x * (G.frame a).volumeDensity x := fun a => by
      rw [setIntegral_chart_symm_image G (hM a) (K.isCompact a) (K.subset_chartTarget a) (continuous_globalize hf hc)]
      exact setIntegral_congr_fun (K.isCompact a).measurableSet fun x hx => by
        rw [globalize_chart_symm_apply hf (K.subset_chartTarget a hx)]
    have hfi : ∀ a, IntegrableOn (f a) (K.compactPiece a) := fun a =>
      ((hc a).mono (K.subset_chartTarget a)).integrableOn_compact (K.isCompact a)
    have hfvi : ∀ a, IntegrableOn (fun x => f a x * (G.frame a).volumeDensity x) (K.compactPiece a) := fun a =>
      (((hc a).mono (K.subset_chartTarget a)).mul ((continuousOn_volumeDensity (G.frame_isSmoothOn a)).mono (K.subset_chartTarget a))).integrableOn_compact
        (K.isCompact a)
    have hF : ∀ a, 0 ≤ ∫ x in K.compactPiece a, f a x :=
      fun a => setIntegral_nonneg (K.isCompact a).measurableSet fun x hx => hnn a x (K.subset_chartTarget a hx)
    have I1 : ∫ p, 𝒜.globalize f p ∂G.frameVolumeMeasure ≤ ∑ a, ∫ p in (𝒜.chart a).symm '' K.compactPiece a, 𝒜.globalize f p ∂G.frameVolumeMeasure := by
      have e1 : ∀ a, ∫ p in (𝒜.chart a).symm '' K.compactPiece a, 𝒜.globalize f p ∂G.frameVolumeMeasure =
          ∫ p, ((𝒜.chart a).symm '' K.compactPiece a).indicator (𝒜.globalize f) p ∂G.frameVolumeMeasure :=
        fun a => (integral_indicator (hmeasPiece a)).symm
      simp only [e1]
      rw [← integral_finsetSum _ fun a _ => hg.indicator (hmeasPiece a)]
      refine integral_mono hg (integrable_finsetSum _ fun a _ => hg.indicator (hmeasPiece a)) fun p => ?_
      obtain ⟨a, hs, hi⟩ := K.exists_mem_interior p
      have hpa : p ∈ (𝒜.chart a).symm '' K.compactPiece a := ⟨_, interior_subset hi, (𝒜.chart a).left_inv hs⟩
      show 𝒜.globalize f p ≤ ∑ b, ((𝒜.chart b).symm '' K.compactPiece b).indicator (𝒜.globalize f) p
      calc 𝒜.globalize f p = ((𝒜.chart a).symm '' K.compactPiece a).indicator (𝒜.globalize f) p :=
            (indicator_of_mem hpa _).symm
        _ ≤ ∑ b, ((𝒜.chart b).symm '' K.compactPiece b).indicator (𝒜.globalize f) p :=
            Finset.single_le_sum (f := fun b => ((𝒜.chart b).symm '' K.compactPiece b).indicator (𝒜.globalize f) p)
              (fun b _ => indicator_nonneg (fun q _ => hgn q) p) (Finset.mem_univ a)
    have I2 : ∀ a, ∫ p in (𝒜.chart a).symm '' K.compactPiece a, 𝒜.globalize f p ∂G.frameVolumeMeasure ≤ ∫ p, 𝒜.globalize f p ∂G.frameVolumeMeasure :=
      fun a => setIntegral_le_integral hg (Filter.Eventually.of_forall hgn)
    have I3 : ∀ a, ∫ x in K.compactPiece a, f a x * (G.frame a).volumeDensity x ≤ |M a| * ∫ x in K.compactPiece a, f a x := by
      intro a
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hfvi a) ((hfi a).const_mul _) (K.isCompact a).measurableSet
        fun x hx => ?_
      have := hnn a x (K.subset_chartTarget a hx)
      have h2 := (hM' a x hx).trans (le_abs_self (M a))
      nlinarith
    have I4 : ∀ a, ∫ x in K.compactPiece a, f a x ≤ B a * ∫ x in K.compactPiece a, f a x * (G.frame a).volumeDensity x := by
      intro a
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hfi a) ((hfvi a).const_mul _) (K.isCompact a).measurableSet
        fun x hx => ?_
      have := hnn a x (K.subset_chartTarget a hx)
      have h2 := hB' a x hx
      nlinarith
    have hgi : 0 ≤ ∫ p, 𝒜.globalize f p ∂G.frameVolumeMeasure := integral_nonneg hgn
    unfold OrthonormalFrameMetric.integral
    constructor
    · calc ∫ p, 𝒜.globalize f p ∂G.frameVolumeMeasure ≤ ∑ a, |M a| * ∫ x in K.compactPiece a, f a x := by
            refine I1.trans (Finset.sum_le_sum fun a _ => ?_)
            rw [hloc a]; exact I3 a
        _ ≤ ∑ a, (∑ b, |M b|) * ∫ x in K.compactPiece a, f a x :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun b => |M b|) (fun b _ => abs_nonneg _)
                (Finset.mem_univ a)) (hF a)
        _ = (∑ b, |M b|) * ∑ a, ∫ x in K.compactPiece a, f a x := by rw [Finset.mul_sum]
        _ ≤ (∑ a, |M a| + ∑ a, B a + 1) * ∑ a, ∫ x in K.compactPiece a, f a x :=
            mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun a _ => hF a)
    · calc ∑ a, ∫ x in K.compactPiece a, f a x ≤ ∑ a, B a * ∫ p, 𝒜.globalize f p ∂G.frameVolumeMeasure := by
            refine Finset.sum_le_sum fun a _ => (I4 a).trans ?_
            rw [← hloc a]
            exact mul_le_mul_of_nonneg_left (I2 a) (hB a).le
        _ = (∑ a, B a) * ∫ p, 𝒜.globalize f p ∂G.frameVolumeMeasure := by rw [Finset.sum_mul]
        _ ≤ (∑ a, |M a| + ∑ a, B a + 1) * ∫ p, 𝒜.globalize f p ∂G.frameVolumeMeasure :=
            mul_le_mul_of_nonneg_right (by linarith) hgi

instance instFactIntegralProperties [Fact AtlasShrinkingExists] [Fact VolumeRestrictChartEq] :
    Fact IntegralOfCompatibleFamily := ⟨integrationProperties_hold⟩

end MonopoleEquations
