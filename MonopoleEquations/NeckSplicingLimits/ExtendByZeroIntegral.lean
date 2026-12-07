import MonopoleEquations.NeckSplicingLimits.ExtendByZeroSection
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleRescaling
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem integral_invariant_extendByZero [Fact ExtensionByZeroProperties] [Fact DeformationOperatorGlobalProperties] [hM : Fact IntegralPropertiesHold] [hA : Fact AtlasPropertiesHold] (M : CompatibleMetric B)
    (hP : P.IsQuaternionicUnitary) (a : Fin 𝒜.numCharts) {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a)
    {f f' : RealFourSpace → DeformationTargetFiber r s V} (hf : ContDiff ℝ ∞ f) (hfL : tsupport f ⊆ L) (hf0 : ∀ x, x ∉ L → f x = 0)
    (hf' : ContDiff ℝ ∞ f') (hf'L : tsupport f' ⊆ L) (hf'0 : ∀ x, x ∉ L → f' x = 0)
    (Φ : DeformationTargetFiber r s V → DeformationTargetFiber r s V → ℝ) (hΦ : Continuous fun w : DeformationTargetFiber r s V × DeformationTargetFiber r s V => Φ w.1 w.2)
    (hΦ0 : ∀ w, Φ 0 w = 0)
    (hΦk : ∀ b c, ∀ x ∈ 𝒜.overlap b c, ∀ w w', Φ (B.negativeFieldCocycle b c x w) (B.negativeFieldCocycle b c x w') = Φ w w') :
    M.frameGeometry.integral (fun b x => Φ (B.negativeFieldCocycle.extendByZero a f b x) (B.negativeFieldCocycle.extendByZero a f' b x)) =
      ∫ x, Φ (f x) (f' x) * (M.frame a).volumeDensity x := by
  obtain ⟨hσ, hσa⟩ := extendByZero_mem_smoothSections_and_eq M hP a hL hLU hf hfL
  obtain ⟨hσ', hσa'⟩ := extendByZero_mem_smoothSections_and_eq M hP a hL hLU hf' hf'L
  have AA := hA.out 𝒜
  have MA := hM.out M.frameGeometry
  have hcf : 𝒜.IsContinuous fun b x => Φ (B.negativeFieldCocycle.extendByZero a f b x) (B.negativeFieldCocycle.extendByZero a f' b x) := by
    refine ⟨fun b c x hx => ?_, fun b => ?_⟩
    · show Φ (B.negativeFieldCocycle.extendByZero a f b x) (B.negativeFieldCocycle.extendByZero a f' b x) = Φ (B.negativeFieldCocycle.extendByZero a f c (𝒜.transition b c x)) (B.negativeFieldCocycle.extendByZero a f' c (𝒜.transition b c x))
      rw [hσ.1.2 b c x hx, hσ'.1.2 b c x hx, hΦk b c x hx]
    · exact hΦ.comp_continuousOn ((hσ.1.1 b).continuousOn.prodMk (hσ'.1.1 b).continuousOn)
  rw [MA.int_eq_setIntegral_chart_of_isCompact a hcf hL hLU]
  · have hU : IsOpen (𝒜.chartTarget a) := AA.isOpen_chartTarget a
    have h0 : ∀ x, x ∉ 𝒜.chartTarget a → Φ (f x) (f' x) * (M.frame a).volumeDensity x = 0 := by
      intro x hx
      rw [hf0 x fun h => hx (hLU h), hΦ0, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
    simp only [M.frameGeometry_frame, hσa x hx, hσa' x hx]
  · intro p hp
    have hsrc := AA.mem_chart_chartIndex_source p
    set b := 𝒜.chartIndex p
    have hx : 𝒜.chart b p ∈ 𝒜.chartTarget b := (𝒜.chart b).map_source hsrc
    have hxO : 𝒜.chart b p ∈ 𝒜.chartTargetOver ((𝒜.chart a).symm '' L)ᶜ b :=
      ⟨hx, by simp only [mem_preimage, (𝒜.chart b).left_inv hsrc]; exact hp⟩
    show Φ (B.negativeFieldCocycle.extendByZero a f b (𝒜.chart b p)) (B.negativeFieldCocycle.extendByZero a f' b (𝒜.chart b p)) = 0
    rw [vanishesOn_compl_extendByZero B.negativeFieldCocycle a hf0 b _ hxO, hΦ0]

theorem l2Inner_fst_extendByZero [Fact ExtensionByZeroProperties] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact FiberActionProperties] (M : CompatibleMetric B)
    (hP : P.IsQuaternionicUnitary) (a : Fin 𝒜.numCharts) {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a)
    {f f' : RealFourSpace → DeformationTargetFiber r s V} (hf : ContDiff ℝ ∞ f) (hfL : tsupport f ⊆ L) (hf0 : ∀ x, x ∉ L → f x = 0)
    (hf' : ContDiff ℝ ∞ f') (hf'L : tsupport f' ⊆ L) (hf'0 : ∀ x, x ∉ L → f' x = 0) :
    M.l2Inner (fun b x => (B.negativeFieldCocycle.extendByZero a f b x).fst) (fun b x => (B.negativeFieldCocycle.extendByZero a f' b x).fst) =
      ∫ x, ⟪(f x).fst, (f' x).fst⟫ * (M.frame a).volumeDensity x := by
  refine integral_invariant_extendByZero M hP a hL hLU hf hfL hf0 hf' hf'L hf'0 (fun w w' => ⟪w.fst, w'.fst⟫) ?_ ?_ ?_
  · exact ((orthogonalSumFst V (CotangentTensor (InfinitesimalGaugeAlgebra r s))).continuous.comp continuous_fst).inner
      ((orthogonalSumFst V (CotangentTensor (InfinitesimalGaugeAlgebra r s))).continuous.comp continuous_snd)
  · intro w; simp
  · intro b c x hx w w'
    exact inner_targetFiberAction_fst P hP (B.liftedTransition_mem_unitary b c x hx) w w'

theorem l2Inner_snd_extendByZero [Fact ExtensionByZeroProperties] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact FiberActionProperties] (M : CompatibleMetric B)
    (hP : P.IsQuaternionicUnitary) (a : Fin 𝒜.numCharts) {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a)
    {f f' : RealFourSpace → DeformationTargetFiber r s V} (hf : ContDiff ℝ ∞ f) (hfL : tsupport f ⊆ L) (hf0 : ∀ x, x ∉ L → f x = 0)
    (hf' : ContDiff ℝ ∞ f') (hf'L : tsupport f' ⊆ L) (hf'0 : ∀ x, x ∉ L → f' x = 0) :
    M.l2Inner (fun b x => (B.negativeFieldCocycle.extendByZero a f b x).snd) (fun b x => (B.negativeFieldCocycle.extendByZero a f' b x).snd) =
      ∫ x, ⟪(f x).snd, (f' x).snd⟫ * (M.frame a).volumeDensity x := by
  refine integral_invariant_extendByZero M hP a hL hLU hf hfL hf0 hf' hf'L hf'0 (fun w w' => ⟪w.snd, w'.snd⟫) ?_ ?_ ?_
  · exact ((orthogonalSumSnd V (CotangentTensor (InfinitesimalGaugeAlgebra r s))).continuous.comp continuous_fst).inner
      ((orthogonalSumSnd V (CotangentTensor (InfinitesimalGaugeAlgebra r s))).continuous.comp continuous_snd)
  · intro w; simp
  · intro b c x hx w w'
    exact inner_targetFiberAction_snd P hP (B.liftedTransition_mem_unitary b c x hx) w w'

theorem setIntegral_norm_pow_four_le_integralNormPowFour [h2 : Fact DeformationOperatorGlobalProperties] [hM : Fact IntegralPropertiesHold] [hA : Fact AtlasPropertiesHold] [hC : Fact HasSmoothSectionCalculus] (M : CompatibleMetric B)
    (hP : P.IsQuaternionicUnitary) (a : Fin 𝒜.numCharts) {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a)
    (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (hu : u ∈ B.positiveFieldCocycle.smoothSections) :
    ∫ x in L, ‖u a x‖ ^ 4 * (M.frame a).volumeDensity x ≤ M.integralNormPowFour u := by
  have D := h2.out r s V X P 𝒜 B M hP
  have AA := hA.out 𝒜
  have MA := hM.out M.frameGeometry
  have hn := (hC.out M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle).isSmooth_norm_sq D.1 hu.1
  set f4 : 𝒜.LocalFamily ℝ := fun b x => ‖u b x‖ ^ 4 with hf4
  have hcf : 𝒜.IsContinuous f4 := by
    refine ⟨fun b c x hx => ?_, fun b => (hn.1.2 b).pow 4⟩
    have := hn.1.1 b c x hx
    simp only at this
    simp only [hf4, this]
  set F := 𝒜.globalize f4 with hF
  have hFc : Continuous F := AA.continuous_globalize hcf
  have hF0 : ∀ p, 0 ≤ F p := fun p => by simp only [hF, FiniteAtlas.globalize, hf4]; positivity
  have hS := isCompact_chart_symm_image a hL hLU
  have hmeas : MeasurableSet ((𝒜.chart a).symm '' L) := hS.isClosed.measurableSet
  have hSsrc : (𝒜.chart a).symm '' L ⊆ (𝒜.chart a).source := by
    rintro _ ⟨x, hx, rfl⟩; exact (𝒜.chart a).map_target (hLU hx)
  have himg : (𝒜.chart a) '' ((𝒜.chart a).symm '' L) = L := by
    ext x; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rw [(𝒜.chart a).right_inv (hLU hy)]; exact hy
    · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, (𝒜.chart a).right_inv (hLU hx)⟩
  have hint : Integrable F M.frameGeometry.frameVolumeMeasure := MA.integrable_globalize hcf
  have step1 : ∫ p in (𝒜.chart a).symm '' L, F p ∂M.frameGeometry.frameVolumeMeasure ≤ M.integralNormPowFour u :=
    setIntegral_le_integral hint (Eventually.of_forall hF0)
  have hcont : ContinuousOn (fun x => ‖u a x‖ ^ 4 * (M.frame a).volumeDensity x) L :=
    (((hn.1.2 a).mono hLU).pow 4).mul ((continuousOn_volumeDensity (M.frame_isSmoothOn a)).mono hLU)
  have step2 : ∫ p in (𝒜.chart a).symm '' L, F p ∂M.frameGeometry.frameVolumeMeasure = ∫ x in L, ‖u a x‖ ^ 4 * (M.frame a).volumeDensity x := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0) hFc.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x => mul_nonneg (by positivity) (volumeDensity_nonneg _ _))
        (hcont.aestronglyMeasurable hL.measurableSet)]
    congr 1
    rw [MA.lintegral_eq_lintegral_chart a (f := fun p => ENNReal.ofReal (F p))
      (ENNReal.measurable_ofReal.comp hFc.measurable) hmeas hSsrc, himg]
    refine setLIntegral_congr_fun hL.measurableSet (fun x hx => ?_)
    rw [hF, AA.globalize_chart_symm hcf.1 a x (hLU hx), ENNReal.ofReal_mul (by positivity)]
    rfl
  linarith

end BubbleRescaling
end MonopoleEquations
