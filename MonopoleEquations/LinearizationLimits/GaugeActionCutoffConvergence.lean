import MonopoleEquations.LinearizationLimits.PositiveGaugeActionEnergyBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeActionIntegralConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {M : ℝ → CompatibleMetric B}
variable {ι : Type} {l : Filter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ}
  {c' : Configuration 𝒜 r s V} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem exists_section_cutoff_of_tsupport_subset_chart [Fact DeformationOperatorGlobalProperties] [Fact AtlasPropertiesHold] [Fact ExtensionByZeroProperties] (hP : P.IsQuaternionicUnitary) (M : ℝ → CompatibleMetric B) (B' : B.EquivalentOffFinite) (t' : ℝ)
    (a : Fin 𝒜.numCharts) {φ : RealFourSpace → DeformationDomainFiber r s V} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ)
    (h3 : tsupport φ ⊆ 𝒜.chartTargetOver (↑S)ᶜ a) : ∃ σ ∈ B'.1.positiveFieldCocycle.smoothSections, 𝒜.VanishesNear S σ ∧ ∃ β : X → ℝ, Continuous β ∧
      (∀ p, 0 ≤ β p ∧ β p ≤ 1) ∧ tsupport β ⊆ (𝒜.chart a).source ∩ (↑S)ᶜ ∧
      (∀ b, ∀ x ∈ 𝒜.chartTarget b, (1 - 𝒜.localize β b x) • σ b x = 0) ∧
      (∀ x ∈ 𝒜.chartTarget a, ((M t').frame a).volumeDensity x • σ a x = φ x) ∧ tsupport φ ⊆ 𝒜.chart a '' tsupport β := by
  have he := (M t').frame_isSmoothOn a
  have hLa : tsupport φ ⊆ 𝒜.chartTarget a := fun x hx => (h3 hx).1
  let ψ : RealFourSpace → DeformationDomainFiber r s V := fun x => (((M t').frame a).volumeDensity x)⁻¹ • φ x
  have hψs : tsupport ψ ⊆ tsupport φ := tsupport_smul_subset_right _ _
  have hψ : ContDiff ℝ ∞ ψ := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport ψ
    · exact ((he.contDiffOn_volumeDensity.inv fun y hy => (he.volumeDensity_pos hy).ne').contDiffAt
        (he.isOpen.mem_nhds (hLa (hψs hx)))).smul h1.contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  obtain ⟨hσ, hσa⟩ := ((@Fact.out ExtensionByZeroProperties _) X 𝒜 _ B'.1.positiveFieldCocycle (positiveFieldCocycle_isValid hP M B') a (tsupport φ) h2 hLa).1 ψ hψ hψs
  let T : Set X := (𝒜.chart a).symm '' tsupport φ
  have hT : IsCompact T := IsCompact.image_of_continuousOn h2 ((𝒜.chart a).continuousOn_symm.mono hLa)
  have hTs : T ⊆ (𝒜.chart a).source ∩ (↑S)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(𝒜.chart a).map_target (hLa hx), (h3 hx).2⟩
  have hvan : ∀ b x, (𝒜.chart b).symm x ∉ T → B'.1.positiveFieldCocycle.extendByZero a ψ b x = 0 := by
    intro b x hx
    unfold TransitionCocycle.extendByZero
    split_ifs with h
    · have : 𝒜.transition b a x ∉ tsupport ψ := fun h' => hx ⟨_, hψs h', (𝒜.chart a).left_inv h.2⟩
      rw [image_eq_zero_of_notMem_tsupport this, map_zero]
    · rfl
  have hop : IsOpen ((𝒜.chart a).source ∩ (↑S : Set X)ᶜ) :=
    (𝒜.chart a).open_source.inter S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨β, b1, b2, b3⟩ := exists_tsupport_one_of_isOpen_isClosed hop isClosed_closure.isCompact
    hT.isClosed hTs
  refine ⟨_, hσ, ⟨Tᶜ, hT.isClosed.isOpen_compl, fun p hp h => (hTs h).2 hp, fun b x hx => hvan b x hx.2⟩,
    β, β.continuous, fun p => b3 p, b1, fun b x _ => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases h : (𝒜.chart b).symm x ∈ T
    · have : 𝒜.localize β b x = 1 := b2 h
      rw [this, sub_self, zero_smul]
    · rw [hvan b x h, smul_zero]
  · rw [hσa x hx, smul_smul, mul_inv_cancel₀ (he.volumeDensity_pos hx).ne', one_smul]
  · refine ⟨(𝒜.chart a).symm x, subset_tsupport _ ?_, (𝒜.chart a).right_inv (hLa hx)⟩
    have : β ((𝒜.chart a).symm x) = 1 := b2 ⟨x, hx, rfl⟩
    simp [this]

theorem tendsto_integral_one_sub_cutoff_inner_zero [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus] [Fact TendstoSmoothLocallyProperties] [Fact AtlasPropertiesHold]
    [Fact IntegralOfCompatibleFamily] [Fact CurvatureVolumeBounded] [Fact IntegralPropertiesHold] (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    (hc : TendstoModGaugeOffFinite l M Bn tn cn B' t' c' S g) (hev : ∀ᶠ n in l, tn n ∈ Icc (-1 : ℝ) 2)
    {u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {C : ℝ} (hu : ∀ᶠ n in l, (Bn n).1.positiveFieldCocycle.IsSmoothSection (u n) ∧ (M (tn n)).l2NormSq (u n) ≤ C)
    {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)} {β : X → ℝ} (hβ : Continuous β) (hβ1 : ∀ p, 0 ≤ β p ∧ β p ≤ 1)
    (hσ : ∀ b, ∀ x ∈ 𝒜.chartTarget b, (1 - 𝒜.localize β b x) • σ b x = 0) {σn : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {O : Set X}
    (hO : IsOpen O) (hSO : ↑S ⊆ O) (hn : ∀ᶠ n in l, (Bn n).1.positiveFieldCocycle.IsSmoothSection (σn n) ∧ 𝒜.VanishesOn O (σn n))
    (hs : TendstoSectionsModGauge l S g P.positiveGaugeAction σn σ) :
    Tendsto (fun n => (M (tn n)).frameGeometry.integral fun a x => (1 - 𝒜.localize β a x) * ⟪u n a x, σn n a x⟫) l (𝓝 0) := by
  have hb : 𝒜.IsContinuous fun a x => 1 - 𝒜.localize β a x := (atlasProperties 𝒜).continuous_localize (continuous_const.sub hβ)
  have hb0 : ∀ a x, 0 ≤ 1 - 𝒜.localize β a x := fun a x => sub_nonneg.mpr (hβ1 _).2
  have hb1 : ∀ a x, 1 - 𝒜.localize β a x ≤ 1 := fun a x => sub_le_self _ (hβ1 _).1
  have hN : ∀ n {v}, (Bn n).1.positiveFieldCocycle.IsSmoothSection v → 𝒜.IsContinuous fun a x => ‖v a x‖ := fun n v hv =>
    ((cocycleCalculus_self (M 0).frameGeometry _).isSmooth_norm_sq (positiveFieldCocycle_isValid hP M (Bn n)) hv).1
  refine tendsto_integral_zero_of_abs_le_mul_of_sq_tendsto_zero (f := fun n a x => ‖u n a x‖) (g := fun n a x => (1 - 𝒜.localize β a x) * ‖σn n a x‖) (C := C)
    ?_ (tendsto_integral_zero_of_tendsto_setIntegral hP hM hO (compl_subset_compl.mpr hSO) ?_ fun a K hKU hK => ?_)
  · filter_upwards [hu, hn] with n h1 h2
    refine ⟨isContinuous_mul hb ((cocycleCalculus_self (M 0).frameGeometry _).isSmooth_inner (positiveFieldCocycle_isValid hP M (Bn n)) h1.1 h2.1).1, hN n h1.1,
      isContinuous_mul hb (hN n h2.1), fun a x _ => ?_, h1.2⟩
    rw [abs_mul, abs_of_nonneg (hb0 a x), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hb0 a x)
  · filter_upwards [hev, hn] with n h1 h2
    refine ⟨h1, ?_, fun _ _ _ => sq_nonneg _, fun a x hx => by simp [h2.2 a x hx]⟩
    simp only [sq]
    exact isContinuous_mul (isContinuous_mul hb (hN n h2.1)) (isContinuous_mul hb (hN n h2.1))
  · refine tendsto_setIntegral_zero_of_eventually_le hK fun δ hδ => ?_
    filter_upwards [eventually_forall_exists_isSmoothUnitaryOn (hc.eventuallyUnitary a) hK hKU, eventually_norm_sub_le_of_tendstoSmoothLocally (hs a) hK hKU _ (Real.sqrt_pos.mpr hδ)] with n h1 h2 x hx
    have e1 : (1 - 𝒜.localize β a x) * ‖σn n a x‖ =
        (1 - 𝒜.localize β a x) * ‖P.positiveGaugeAction (g n a x) (σn n a x) - σ a x‖ := by
      rw [← (positiveGaugeAction_isometry_smooth_covariant hP).1 _ (mem_unitary_of_forall_exists_isSmoothUnitaryOn h1 hx) (σn n a x), ← norm_smul_of_nonneg (hb0 a x),
        ← norm_smul_of_nonneg (hb0 a x), smul_sub, hσ a x (hKU hx).1, sub_zero]
    rw [Real.norm_of_nonneg (sq_nonneg _), e1, ← Real.sq_sqrt hδ.le]
    refine pow_le_pow_left₀ (mul_nonneg (hb0 a x) (norm_nonneg _)) ?_ 2
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb1 a x)).trans (h2 x hx)

theorem tendsto_integral_cutoff_inner_sub_chart_integral [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus] [Fact TendstoSmoothLocallyProperties] [Fact AtlasPropertiesHold]
    [Fact IntegralOfCompatibleFamily] [Fact CurvatureVolumeBounded] [Fact IntegralPropertiesHold] (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    (hc : TendstoModGaugeOffFinite l M Bn tn cn B' t' c' S g) (hev : ∀ᶠ n in l, tn n ∈ Icc (-1 : ℝ) 2)
    {u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {C : ℝ} (hu : ∀ᶠ n in l, (Bn n).1.positiveFieldCocycle.IsSmoothSection (u n) ∧ (M (tn n)).l2NormSq (u n) ≤ C)
    {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)} {β : X → ℝ} (hβ : Continuous β) (hβ1 : ∀ p, 0 ≤ β p ∧ β p ≤ 1)
    (hσ : ∀ b, ∀ x ∈ 𝒜.chartTarget b, (1 - 𝒜.localize β b x) • σ b x = 0) {σn : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)}
    (hn : ∀ᶠ n in l, (Bn n).1.positiveFieldCocycle.IsSmoothSection (σn n)) (hs : TendstoSectionsModGauge l S g P.positiveGaugeAction σn σ) (a : Fin 𝒜.numCharts)
    (hβs : tsupport β ⊆ (𝒜.chart a).source ∩ (↑S)ᶜ) {φ : RealFourSpace → DeformationDomainFiber r s V} (hφ : Continuous φ)
    (hσφ : ∀ x ∈ 𝒜.chartTarget a, ((M t').frame a).volumeDensity x • σ a x = φ x) (hL : tsupport φ ⊆ 𝒜.chart a '' tsupport β) :
    Tendsto (fun n => ((M (tn n)).frameGeometry.integral fun a x => 𝒜.localize β a x * ⟪u n a x, σn n a x⟫) -
      ∫ x in tsupport φ, ⟪P.positiveGaugeAction (g n a x) (u n a x), φ x⟫) l (𝓝 0) := by
  obtain ⟨hK, hKa⟩ := (atlasProperties 𝒜).isCompact_image_chart a (tsupport β) (isClosed_tsupport β) fun p hp => (hβs hp).1
  set K := 𝒜.chart a '' tsupport β
  have hKU : K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨hKa ⟨p, hp, rfl⟩, ?_⟩
    rw [mem_preimage, (𝒜.chart a).left_inv (hβs hp).1]
    exact (hβs hp).2
  have hU := ((M 0).frame_isSmoothOn a).isOpen
  have hvol := continuousOn_volumeDensity (e := fun t => (M t).frame a) (hM a) fun t => ((M t).frame_isSmoothOn a).isInvertible
  have hb : 𝒜.IsContinuous (𝒜.localize β) := (atlasProperties 𝒜).continuous_localize hβ
  obtain ⟨C', hf⟩ := exists_eventually_integral_norm_sq_gaugeAction_le hP hM hc hev hu a hKU hK
  obtain ⟨c1, hc1⟩ := exists_bound_of_continuousOn_prod_compact hvol hK hKa
  obtain ⟨c2, hc2⟩ := hK.exists_bound_of_continuousOn ((hs a).contDiffOn.continuousOn.mono hKU)
  have key := tendsto_setIntegral_inner_zero (w := fun n x => (𝒜.localize β a x * ((M (tn n)).frame a).volumeDensity x) •
    P.positiveGaugeAction (g n a x) (σn n a x) - φ x) hK hf fun δ hδ => ?_
  · refine key.congr' ?_
    filter_upwards [hf, hu, hn, eventually_forall_exists_isSmoothUnitaryOn (hc.eventuallyUnitary a) hK hKU] with n h1 h2 h3 h4
    have f1 := isContinuous_mul hb ((cocycleCalculus_self (M 0).frameGeometry _).isSmooth_inner (positiveFieldCocycle_isValid hP M (Bn n)) h2.1 h3).1
    have c3 : ContinuousOn (fun x => (𝒜.localize β a x * ((M (tn n)).frame a).volumeDensity x) • P.positiveGaugeAction (g n a x) (σn n a x)) K :=
      ((((hb.2 a).mul ((M (tn n)).frame_isSmoothOn a).contDiffOn_volumeDensity.continuousOn).mono hKa)).smul (continuousOn_positiveGaugeAction hP hU hKa h4 (h3.1 a))
    rw [((@Fact.out IntegralOfCompatibleFamily _) X 𝒜 (M (tn n)).frameGeometry).2.2.1 _ a K f1.1 f1.2 hK hKa,
      ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.measurableSet hL]
    · simp only [inner_sub_right]
      rw [integral_sub ((h1.1.inner (𝕜 := ℝ) c3).integrableOn_compact hK)
        ((h1.1.inner (𝕜 := ℝ) hφ.continuousOn).integrableOn_compact hK)]
      congr 1
      refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
      simp only [real_inner_smul_right, inner_positiveGaugeAction hP (mem_unitary_of_forall_exists_isSmoothUnitaryOn h4 hx), CompatibleMetric.frameGeometry]
      ring
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport hx.2, inner_zero_right]
    · intro p hp
      have : β p ≠ 0 := fun h => hp (by
        simp only [FiniteAtlas.globalize, FiniteAtlas.localize, Function.comp_apply, (𝒜.chart _).left_inv ((atlasProperties 𝒜).mem_chart_chartIndex_source p), h, zero_mul])
      exact ⟨(hβs (subset_tsupport _ this)).1, p, subset_tsupport _ this, rfl⟩
  · have hp : 0 < |c1| + |c2| + 1 := by positivity
    have hδ' : 0 < δ / (|c1| + |c2| + 1) := by positivity
    filter_upwards [hev, eventually_norm_sub_le_of_tendstoSmoothLocally (hs a) hK hKU _ hδ', eventually_forall_abs_sub_le_of_tendsto hc.tendsto_time hU hvol hK hKa _ hδ'] with n h1 h2 h3 x hx
    have e0 : 𝒜.localize β a x • σ a x = σ a x := by
      have := hσ a x (hKa hx)
      rw [sub_smul, one_smul, sub_eq_zero] at this
      exact this.symm
    have e1 : (𝒜.localize β a x * ((M (tn n)).frame a).volumeDensity x) • P.positiveGaugeAction (g n a x) (σn n a x) - φ x =
        𝒜.localize β a x • (((M (tn n)).frame a).volumeDensity x • (P.positiveGaugeAction (g n a x) (σn n a x) - σ a x) +
          (((M (tn n)).frame a).volumeDensity x - ((M t').frame a).volumeDensity x) • σ a x) := by
      rw [← hσφ x (hKa hx)]
      conv_lhs => rw [← e0]
      module
    rw [e1, norm_smul_of_nonneg (show 0 ≤ 𝒜.localize β a x from (hβ1 _).1)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hβ1 _).2).trans ((norm_add_le _ _).trans ?_)
    rw [norm_smul, norm_smul]
    have a1 := mul_le_mul ((hc1 _ h1 x hx).trans (le_abs_self c1)) (h2 x hx) (norm_nonneg _) (abs_nonneg _)
    have a2 := mul_le_mul (h3 x hx) ((hc2 x hx).trans (le_abs_self c2)) (norm_nonneg _) hδ'.le
    have a3 : δ / (|c1| + |c2| + 1) * (|c1| + |c2| + 1) = δ := div_mul_cancel₀ _ hp.ne'
    simp only [Real.norm_eq_abs] at a1 a2 ⊢
    nlinarith

end GaugeActionIntegralConvergence
end MonopoleEquations
