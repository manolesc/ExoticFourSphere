import MonopoleEquations.LinearizationLimits.GaugeActionCutoffConvergence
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

theorem tendsto_integral_inner_positiveGaugeAction_zero [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus] [Fact TendstoSmoothLocallyProperties] [Fact AtlasPropertiesHold] [Fact IntegralOfCompatibleFamily]
    [Fact CurvatureVolumeBounded] [Fact IntegralPropertiesHold] [Fact ExtensionByZeroProperties] [Fact StandardRepresentationsCompatible] (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    (hc : TendstoModGaugeOffFinite l M Bn tn cn B' t' c' S g) (hev : ∀ᶠ n in l, tn n ∈ Icc (-1 : ℝ) 2)
    {u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {C : ℝ} (hu : ∀ᶠ n in l, (Bn n).1.positiveFieldCocycle.IsSmoothSection (u n) ∧ (M (tn n)).l2NormSq (u n) ≤ C)
    (hw : ∀ σ ∈ B'.1.positiveFieldCocycle.smoothSections, 𝒜.VanishesNear S σ → ∀ ε > 0, ∃ σn, TendstoVanishingNearSections l S g P.domainFiberTangentAction Bn σn σ ∧
      ∀ᶠ n in l, |(M (tn n)).l2Inner (u n) (σn n)| ≤ ε)
    (a : Fin 𝒜.numCharts) {φ : RealFourSpace → DeformationDomainFiber r s V} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ)
    (h3 : tsupport φ ⊆ 𝒜.chartTargetOver (↑S)ᶜ a) :
    Tendsto (fun n => ∫ x in tsupport φ, ⟪P.positiveGaugeAction (g n a x) (u n a x), φ x⟫) l (𝓝 0) := by
  obtain ⟨σ, hσ, hv, β, b1, b2, b3, b4, b5, b6⟩ := exists_section_cutoff_of_tsupport_subset_chart hP M B' t' a h1 h2 h3
  have hT := fun B'' : B.EquivalentOffFinite => (@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 B''.1 (B''.metric M 0) hP
  refine tendsto_zero_of_eventually_norm_le_mul (D := 3) fun δ hδ => ?_
  obtain ⟨σn, ⟨⟨O, hO, hSO, hn⟩, hs⟩, hε⟩ := hw σ hσ hv δ hδ
  rw [(hT B').2.2.1.1] at hs
  have hn' : ∀ᶠ n in l, (Bn n).1.positiveFieldCocycle.IsSmoothSection (σn n) ∧ 𝒜.VanishesOn O (σn n) := hn.mono fun n h =>
    ⟨(hT (Bn n)).2.1.2.2.2.2.2.1 ▸ h.1.1, h.2⟩
  have t1 := tendsto_integral_one_sub_cutoff_inner_zero hP hM hc hev hu b1 b2 b4 hO hSO hn' hs
  have t2 := tendsto_integral_cutoff_inner_sub_chart_integral hP hM hc hev hu b1 b2 b4 (hn'.mono fun n h => h.1) hs a b3 h1.continuous b5 b6
  rw [NormedAddGroup.tendsto_nhds_zero] at t1 t2
  filter_upwards [t1 δ hδ, t2 δ hδ, hε, hu, hn'] with n e1 e2 e3 e4 e5
  have hi := ((cocycleCalculus_self (M 0).frameGeometry _).isSmooth_inner (positiveFieldCocycle_isValid hP M (Bn n)) e4.1 e5.1).1
  have hb : 𝒜.IsContinuous (𝒜.localize β) := (atlasProperties 𝒜).continuous_localize b1
  have hb' : 𝒜.IsContinuous fun a x => 1 - 𝒜.localize β a x := (atlasProperties 𝒜).continuous_localize (continuous_const.sub b1)
  have := (integralProperties (M (tn n)).frameGeometry).integral_add (isContinuous_mul hb hi) (isContinuous_mul hb' hi)
  simp only [← add_mul, add_sub_cancel, one_mul] at this
  rw [CompatibleMetric.l2Inner, this] at e3
  rw [Real.norm_eq_abs] at e1 e2 ⊢
  rw [abs_lt] at e1 e2
  rw [abs_le] at e3 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

end GaugeActionIntegralConvergence
open GaugeActionIntegralConvergence

theorem noLossOfL2Norm_holds [Fact LocallyNullOfBoundedWeaklyNull] [Fact SmallMassNearFiniteSets] [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact CurvatureVolumeBounded]
    [Fact IntegralPropertiesHold] [Fact IntegralOfCompatibleFamily] [Fact ExtensionByZeroProperties] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact TendstoSmoothLocallyProperties] : TendstoL2ZeroOfWeaklyNullOffFinite := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hc hev u C hu hw
  have hev' := hev.mono fun n h => h.1
  have hu' : ∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (u n) ∧ (M (tn n)).l2NormSq (u n) ≤ C := hu.mono fun n h =>
    ⟨h.1, le_trans (le_add_of_nonneg_right ((integralProperties _).integral_nonneg fun _ _ _ => sq_nonneg _)) h.2⟩
  have hloc : ∀ a, ∀ K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a, IsCompact K →
      Tendsto (fun n => ∫ x in K, ‖u n a x‖ ^ 2) l (𝓝 0) := by
    intro a K hKU hK
    have hU := (hc.tendsto_potential a).isOpen
    have := (@Fact.out LocallyNullOfBoundedWeaklyNull _) _ ι l _ (fun n x => P.positiveGaugeAction (g n a x) (u n a x)) hU (fun x hx => ?_)
      (fun K hKU hK => exists_eventually_firstOrderNorm_gaugeAction_le hP hM hc hev hu a hKU hK)
      (fun φ h1 h2 h3 => tendsto_integral_inner_positiveGaugeAction_zero hP hM hc hev' hu' hw a h1 h2 h3) K hKU hK
    · refine this.congr' ?_
      filter_upwards [eventually_forall_exists_isSmoothUnitaryOn (hc.eventuallyUnitary a) hK hKU] with n h
      exact setIntegral_congr_fun hK.measurableSet fun x hx => by
        simp only [(positiveGaugeAction_isometry_smooth_covariant hP).1 _ (mem_unitary_of_forall_exists_isSmoothUnitaryOn h hx)]
    · obtain ⟨ρ, hρ, h⟩ := hc.eventuallyUnitary a x hx
      obtain ⟨ρ', hρ', h'⟩ := Metric.isOpen_iff.mp hU x hx
      refine ⟨min ρ ρ', lt_min hρ hρ', ?_⟩
      filter_upwards [h, hu] with n h1 h2
      have s1 : ball x (min ρ ρ') ⊆ ball x ρ := ball_subset_ball (min_le_left _ _)
      have s2 : ball x (min ρ ρ') ⊆ 𝒜.chartTarget a := fun y hy => (h' (ball_subset_ball (min_le_right _ _) hy)).1
      exact contDiffOn_positiveGaugeAction hP ⟨h1.contDiffOn.mono s1, fun y hy => h1.mem_unitary y (s1 hy)⟩ ((h2.1.1 a).mono s2)
  refine tendsto_zero_of_eventually_norm_le_mul (D := C + 1) fun δ hδ => ?_
  obtain ⟨φ, p1, p2, p3, p4⟩ := (@Fact.out SmallMassNearFiniteSets _) r s V X P 𝒜 B M hP hM S δ hδ
  obtain ⟨O, hO, hSO, hφ⟩ := eventually_nhdsSet_iff_exists.mp p3
  have hb : 𝒜.IsContinuous (𝒜.localize φ) := (atlasProperties 𝒜).continuous_localize p1
  have hb' : 𝒜.IsContinuous fun a x => 1 - 𝒜.localize φ a x := (atlasProperties 𝒜).continuous_localize (continuous_const.sub p1)
  have hb0 : ∀ a x, 0 ≤ 1 - 𝒜.localize φ a x := fun a x => sub_nonneg.mpr (p2 _).2
  have hb1 : ∀ a x, 1 - 𝒜.localize φ a x ≤ 1 := fun a x => sub_le_self _ (p2 _).1
  have hN : ∀ n {v}, (Bn n).1.positiveFieldCocycle.IsSmoothSection v → 𝒜.IsContinuous fun a x => ‖v a x‖ ^ 2 := fun n v hv =>
    ((cocycleCalculus_self (M 0).frameGeometry _).isSmooth_norm_sq (positiveFieldCocycle_isValid hP M (Bn n)) hv).2.1
  have t1 : Tendsto (fun n => (M (tn n)).frameGeometry.integral fun a x => (1 - 𝒜.localize φ a x) * ‖u n a x‖ ^ 2) l (𝓝 0) := by
    refine tendsto_integral_zero_of_tendsto_setIntegral hP hM hO (compl_subset_compl.mpr hSO) ?_ fun a K hKU hK => ?_
    · filter_upwards [hev', hu] with n h1 h2
      refine ⟨h1, isContinuous_mul hb' (hN n h2.1), fun a x _ => mul_nonneg (hb0 a x) (sq_nonneg _), fun a x hx => ?_⟩
      have : 𝒜.localize φ a x = 1 := hφ _ hx.2
      rw [this, sub_self, zero_mul]
    · refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x =>
        mul_nonneg (hb0 a x) (sq_nonneg _)) (hu.mono fun n h => ?_) (hloc a K hKU hK)
      exact integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (hb0 a x) (sq_nonneg _))
        ((((hN n h.1).2 a).mono fun x hx => (hKU hx).1).integrableOn_compact hK)
        (Eventually.of_forall fun x => mul_le_of_le_one_left (sq_nonneg _) (hb1 a x))
  rw [NormedAddGroup.tendsto_nhds_zero] at t1
  filter_upwards [t1 δ hδ, hev, hu] with n e1 e2 e3
  have e4 := (p4 _ e2.1 _ _ _ (positiveFieldCocycle_isValid hP M (Bn n)) (isMetricConnection_domainFiberConnection hP (Bn n) e2.2.isConnection) _ e3.1).trans
    (mul_le_mul_of_nonneg_left e3.2 hδ.le)
  have := (integralProperties (M (tn n)).frameGeometry).integral_add (isContinuous_mul hb (hN n e3.1)) (isContinuous_mul hb' (hN n e3.1))
  simp only [← add_mul, add_sub_cancel, one_mul] at this
  rw [CompatibleMetric.l2NormSq, Real.norm_of_nonneg ((integralProperties _).integral_nonneg fun _ _ _ => sq_nonneg _), this]
  have := (le_abs_self _).trans_lt e1
  linarith

instance instFactNoEnergyLoss
    [Fact LocallyNullOfBoundedWeaklyNull] [Fact SmallMassNearFiniteSets] [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact CurvatureVolumeBounded]
    [Fact IntegralPropertiesHold] [Fact IntegralOfCompatibleFamily] [Fact ExtensionByZeroProperties] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact TendstoSmoothLocallyProperties] : Fact TendstoL2ZeroOfWeaklyNullOffFinite := ⟨noLossOfL2Norm_holds⟩

end MonopoleEquations
