import MonopoleEquations.LinearizationLimits.GaugeActionIntegralLocalization
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeActionIntegralConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {M : ℝ → CompatibleMetric B}

theorem positiveGaugeAction_isometry_smooth_covariant [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) : (∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ u, ‖P.positiveGaugeAction g u‖ = ‖u‖) ∧
    (∃ Gp : GaugeAmbientAlgebra r s → DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V, ContDiff ℝ ∞ Gp ∧ ∀ g u, Gp g u = P.positiveGaugeAction g u) ∧
    ∀ (e : Frame) U A g, e.IsSmoothOn U → ContDiffOn ℝ ∞ A U → IsSmoothUnitaryOn g U → ∀ x ∈ U,
      ∀ u : RealFourSpace → DeformationDomainFiber r s V, DifferentiableAt ℝ u x →
      ∀ i, covariantDerivAlong e (P.domainFiberConnection e (gaugeTransform e g A)) i (fun y => P.positiveGaugeAction (g y) (u y)) x =
        P.positiveGaugeAction (g x) (covariantDerivAlong e (P.domainFiberConnection e A) i u x) := by
  obtain ⟨-, -, -, -, -, -, h1, ⟨Gp, -, h2, -, -, -, h3, -⟩, h4⟩ := (@Fact.out DeformationOperatorLocalCalculus _) r s V P 0 hP
  exact ⟨fun g hg => (h1 g hg).1, ⟨Gp, h2, h3⟩,
    fun e U A g he hA hg x hx u hu => ((h4 e U A g he hA hg x hx).1 u hu).2⟩

theorem inner_positiveGaugeAction [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (u v : DeformationDomainFiber r s V) :
    ⟪P.positiveGaugeAction g u, P.positiveGaugeAction g v⟫ = ⟪u, v⟫ := by
  obtain ⟨h1, ⟨Gp, -, h3⟩, -⟩ := positiveGaugeAction_isometry_smooth_covariant hP
  rw [← h3, ← h3]
  exact (LinearMap.norm_map_iff_inner_map_map (Gp g)).mp (fun w => by rw [h3]; exact h1 g hg w) u v

theorem contDiffOn_positiveGaugeAction [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) {g : RealFourSpace → GaugeAmbientAlgebra r s} {O : Set RealFourSpace} (hg : IsSmoothUnitaryOn g O)
    {u : RealFourSpace → DeformationDomainFiber r s V} (hu : ContDiffOn ℝ ∞ u O) : ContDiffOn ℝ ∞ (fun y => P.positiveGaugeAction (g y) (u y)) O := by
  obtain ⟨-, ⟨Gp, h2, h3⟩, -⟩ := positiveGaugeAction_isometry_smooth_covariant hP
  simp only [← h3]
  exact (h2.comp_contDiffOn hg.contDiffOn).clm_apply hu

theorem continuousOn_positiveGaugeAction [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) {g : RealFourSpace → GaugeAmbientAlgebra r s} {K U : Set RealFourSpace} (hU : IsOpen U) (hKU : K ⊆ U)
    (hg : ∀ x ∈ K, ∃ O, IsOpen O ∧ x ∈ O ∧ IsSmoothUnitaryOn g O) {u : RealFourSpace → DeformationDomainFiber r s V} (hu : ContDiffOn ℝ ∞ u U) :
    ContinuousOn (fun y => P.positiveGaugeAction (g y) (u y)) K := by
  intro x hx
  obtain ⟨O, hO, hxO, h⟩ := hg x hx
  have h' : IsSmoothUnitaryOn g (O ∩ U) := ⟨h.contDiffOn.mono inter_subset_left, fun y hy => h.mem_unitary y hy.1⟩
  exact ((contDiffOn_positiveGaugeAction hP h' (hu.mono inter_subset_right)).continuousOn.continuousAt
    ((hO.inter hU).mem_nhds ⟨hxO, hKU hx⟩)).continuousWithinAt

theorem mem_unitary_of_forall_exists_isSmoothUnitaryOn {g : RealFourSpace → GaugeAmbientAlgebra r s} {K : Set RealFourSpace}
    (hg : ∀ x ∈ K, ∃ O, IsOpen O ∧ x ∈ O ∧ IsSmoothUnitaryOn g O) {x : RealFourSpace} (hx : x ∈ K) :
    g x ∈ unitary (GaugeAmbientAlgebra r s) := by
  obtain ⟨O, -, hxO, h⟩ := hg x hx
  exact h.mem_unitary x hxO

theorem norm_sq_covariantDeriv_gaugeTransform [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) {g : RealFourSpace → GaugeAmbientAlgebra r s} {O U : Set RealFourSpace} {e : Frame} {A : GaugePotential r s}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hO : IsOpen O) (h : IsSmoothUnitaryOn g O) {x : RealFourSpace} (hxO : x ∈ O)
    (hx : x ∈ U) {u : RealFourSpace → DeformationDomainFiber r s V} (hu : ContDiffOn ℝ ∞ u U) :
    ‖covariantDeriv e (P.domainFiberConnection e (gaugeTransform e g A)) (fun y => P.positiveGaugeAction (g y) (u y)) x‖ ^ 2 =
      ‖covariantDeriv e (P.domainFiberConnection e A) u x‖ ^ 2 := by
  obtain ⟨h1, -, h4⟩ := positiveGaugeAction_isometry_smooth_covariant hP
  have h' : IsSmoothUnitaryOn g (O ∩ U) := ⟨h.contDiffOn.mono inter_subset_left, fun y hy => h.mem_unitary y hy.1⟩
  have he' : e.IsSmoothOn (O ∩ U) :=
    ⟨hO.inter he.isOpen, he.contDiffOn.mono inter_subset_right, fun y hy => he.isInvertible y hy.2⟩
  have hd : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (he.isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [covariantDeriv]
  rw [h4 e _ A g he' (hA.mono inter_subset_right) h' x ⟨hxO, hx⟩ u hd i, h1 _ (h.mem_unitary x hxO)]

theorem positiveFieldCocycle_isValid [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) (M : ℝ → CompatibleMetric B) (B' : B.EquivalentOffFinite) : B'.1.positiveFieldCocycle.IsOrthogonalCocycle :=
  ((@Fact.out DeformationOperatorGlobalProperties _) r s V X P 𝒜 B'.1 (B'.metric M 0) hP).1

theorem isMetricConnection_domainFiberConnection [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) (B' : B.EquivalentOffFinite) {t : ℝ} {A : Fin 𝒜.numCharts → GaugePotential r s}
    (hA : (B'.metric M t).IsConnection A) : B'.1.positiveFieldCocycle.IsMetricConnection (M t).frameGeometry fun a => P.domainFiberConnection ((M t).frame a) (A a) :=
  isMetricConnection_of_equivalentOffFinite_metric B' t (((@Fact.out DeformationOperatorGlobalProperties _) r s V X P 𝒜 B'.1 (B'.metric M t) hP).2.2.2.2.2.2.2.2 A hA).1

omit [MeasurableSpace X] [BorelSpace X] in
theorem cocycleCalculus_self [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W) : TransitionCocycle.SmoothSectionCalculus G κ κ := (@Fact.out HasSmoothSectionCalculus _) G κ κ

theorem isContinuous_norm_sq_localCovariantDeriv [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] (hP : P.IsQuaternionicUnitary) (B' : B.EquivalentOffFinite) {t : ℝ}
    {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : (B'.metric M t).IsConnection A) {u : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hu : B'.1.positiveFieldCocycle.IsSmoothSection u) :
    𝒜.IsContinuous fun a x => ‖(M t).localCovariantDeriv A u a x‖ ^ 2 := by
  have hv := positiveFieldCocycle_isValid hP M B'
  have h := (((@Fact.out HasMetricConnectionCalculus _) (M t).frameGeometry).2.2 _ _ B'.1.positiveFieldCocycle (fun a => P.domainFiberConnection ((M t).frame a) (A a)) hv
    (isMetricConnection_domainFiberConnection hP B' hA)).isSmoothSection_covariantDeriv hu
  exact ((cocycleCalculus_self (M t).frameGeometry _).isSmooth_norm_sq ((cocycleCalculus_self (M t).frameGeometry _).cotangentTensor_isOrthogonalCocycle hv) h).2.1

variable {ι : Type} {l : Filter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ}
  {c' : Configuration 𝒜 r s V} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem eventually_norm_sub_le_of_tendstoSmoothLocally {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Fact TendstoSmoothLocallyProperties]
    {U K : Set RealFourSpace} {f : ι → RealFourSpace → W} {f' : RealFourSpace → W} (h : TendstoSmoothLocally l U f f') (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ δ > 0, ∀ᶠ n in l, ∀ x ∈ K, ‖f n x - f' x‖ ≤ δ := by
  intro δ hδ
  have := ((((@Fact.out TendstoSmoothLocallyProperties _) ι RealFourSpace W U f f').1 l h).2.2.2.1 K hKU hK).1
  exact (Metric.tendstoUniformlyOn_iff.mp this δ hδ).mono fun n hn x hx => by
    rw [← dist_eq_norm, dist_comm]; exact (hn x hx).le

theorem exists_eventually_firstOrderNorm_gaugeAction_le [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact TendstoSmoothLocallyProperties] [Fact AtlasPropertiesHold]
    [Fact IntegralOfCompatibleFamily] [Fact CurvatureVolumeBounded] [Fact IntegralPropertiesHold] (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    (hc : TendstoModGaugeOffFinite l M Bn tn cn B' t' c' S g)
    (hev : ∀ᶠ n in l, tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n))
    {u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {C : ℝ} (hu : ∀ᶠ n in l, (Bn n).1.positiveFieldCocycle.IsSmoothSection (u n) ∧
      (M (tn n)).l2NormSq (u n) + (M (tn n)).l2NormSq ((M (tn n)).localCovariantDeriv (cn n).potential (u n)) ≤ C)
    (a : Fin 𝒜.numCharts) {K : Set RealFourSpace} (hKU : K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a) (hK : IsCompact K) :
    ∃ C', ∀ᶠ n in l, integralJetNormSq K 1 (fun x => P.positiveGaugeAction (g n a x) (u n a x)) ≤ C' := by
  have hKa : K ⊆ 𝒜.chartTarget a := fun x hx => (hKU hx).1
  have hU := ((M 0).frame_isSmoothOn a).isOpen
  have hinv : ∀ t, ∀ x ∈ 𝒜.chartTarget a, ((M t).frame a x).IsInvertible := fun t => ((M t).frame_isSmoothOn a).isInvertible
  obtain ⟨c1, hc1⟩ := exists_bound_of_continuousOn_prod_compact (contDiffOn_coframe (e := fun t => (M t).frame a) hU (hM a) hinv).continuousOn hK hKa
  obtain ⟨c2, hc2⟩ := exists_bound_of_continuousOn_prod_compact (continuousOn_pi.mpr (continuousOn_selfDualConnectionForm (e := fun t => (M t).frame a) hU (hM a) hinv)) hK hKa
  obtain ⟨c3, hc3⟩ := hK.exists_bound_of_continuousOn ((hc.tendsto_potential a).contDiffOn.continuousOn.mono hKU)
  obtain ⟨c4, hc4⟩ := exists_norm_connectionCoefficient_le P (max c2 (c3 + 1))
  obtain ⟨D, hD, hloc⟩ := exists_setIntegral_le_mul_integral hP hM a hK hKa
  set c := max c1 c4
  refine ⟨(1 + 32 * c ^ 2 + 32 * c ^ 4) * (D * C), ?_⟩
  filter_upwards [hev, hu, eventually_forall_exists_isSmoothUnitaryOn (hc.eventuallyUnitary a) hK hKU, eventually_norm_sub_le_of_tendstoSmoothLocally (hc.tendsto_potential a) hK hKU 1 one_pos] with n h1 h2 h3 h4
  have f1 := ((cocycleCalculus_self (M 0).frameGeometry _).isSmooth_norm_sq (positiveFieldCocycle_isValid hP M (Bn n)) h2.1).2.1
  have f2 := isContinuous_norm_sq_localCovariantDeriv hP (Bn n) h1.2.isConnection h2.1
  have f3 := isContinuous_add f1 f2
  have i3 := hloc _ h1.1 _ f3 fun _ _ _ => by positivity
  rw [(integralProperties _).integral_add f1 f2] at i3
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (i3.trans (mul_le_mul_of_nonneg_left h2.2 hD))
    (by positivity))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((((f3.2 a).mono hKa).integrableOn_compact hK).const_mul _)
    ((ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall fun x hx => ?_))
  obtain ⟨O, hO, hxO, hg⟩ := h3 x hx
  have hA : ‖gaugeTransform ((M (tn n)).frame a) (g n a) ((cn n).potential a) x‖ ≤ c3 + 1 := by
    have := norm_le_norm_add_norm_sub' (gaugeTransform ((M (tn n)).frame a) (g n a) ((cn n).potential a) x) (c'.potential a x)
    linarith [h4 x hx, hc3 x hx]
  refine (jetNormSq_one_le ((M (tn n)).frame_isSmoothOn a) (hKa hx) (c := c)
    (Γ := P.domainFiberConnection ((M (tn n)).frame a) (gaugeTransform ((M (tn n)).frame a) (g n a) ((cn n).potential a)))
    ((hc1 _ h1.1 x hx).trans (le_max_left _ _)) (fun i => ?_) _).trans (le_of_eq ?_)
  · rw [domainFiberConnection_eq_connectionCoefficient]
    refine (hc4 _ _ ?_ ?_).trans (le_max_right _ _)
    · exact ((norm_le_pi_norm _ i).trans (hc2 _ h1.1 x hx)).trans (le_max_left _ _)
    · exact ((PiLp.norm_apply_le _ i).trans hA).trans (le_max_right _ _)
  · rw [norm_sq_covariantDeriv_gaugeTransform hP ((M (tn n)).frame_isSmoothOn a) (h1.2.isConnection.smooth a) hO hg hxO (hKa hx) (h2.1.1 a),
      (positiveGaugeAction_isometry_smooth_covariant hP).1 _ (hg.mem_unitary x hxO)]
    rfl

theorem exists_eventually_integral_norm_sq_gaugeAction_le [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold]
    [Fact IntegralOfCompatibleFamily] [Fact CurvatureVolumeBounded] [Fact IntegralPropertiesHold] (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    (hc : TendstoModGaugeOffFinite l M Bn tn cn B' t' c' S g) (hev : ∀ᶠ n in l, tn n ∈ Icc (-1 : ℝ) 2)
    {u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {C : ℝ} (hu : ∀ᶠ n in l, (Bn n).1.positiveFieldCocycle.IsSmoothSection (u n) ∧ (M (tn n)).l2NormSq (u n) ≤ C)
    (a : Fin 𝒜.numCharts) {K : Set RealFourSpace} (hKU : K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a) (hK : IsCompact K) :
    ∃ C', ∀ᶠ n in l, ContinuousOn (fun x => P.positiveGaugeAction (g n a x) (u n a x)) K ∧
      ∫ x in K, ‖P.positiveGaugeAction (g n a x) (u n a x)‖ ^ 2 ≤ C' := by
  have hKa : K ⊆ 𝒜.chartTarget a := fun x hx => (hKU hx).1
  obtain ⟨D, hD, hloc⟩ := exists_setIntegral_le_mul_integral hP hM a hK hKa
  refine ⟨D * C, ?_⟩
  filter_upwards [hev, hu, eventually_forall_exists_isSmoothUnitaryOn (hc.eventuallyUnitary a) hK hKU] with n h1 h2 h3
  refine ⟨continuousOn_positiveGaugeAction hP ((M 0).frame_isSmoothOn a).isOpen hKa h3 (h2.1.1 a), ?_⟩
  have f1 := ((cocycleCalculus_self (M 0).frameGeometry _).isSmooth_norm_sq (positiveFieldCocycle_isValid hP M (Bn n)) h2.1).2.1
  have i3 := hloc _ h1 _ f1 fun _ _ _ => by positivity
  refine le_trans (le_of_eq ?_) (i3.trans (mul_le_mul_of_nonneg_left h2.2 hD))
  exact setIntegral_congr_fun hK.measurableSet fun x hx => by
    simp only [(positiveGaugeAction_isometry_smooth_covariant hP).1 _ (mem_unitary_of_forall_exists_isSmoothUnitaryOn h3 hx)]

end GaugeActionIntegralConvergence
end MonopoleEquations
