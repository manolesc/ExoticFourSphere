import MonopoleEquations.LinearizationLimits.ChartwiseSmoothConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartwiseGaugeLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {M : ℝ → CompatibleMetric B}
  {ι : Type} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ}
  {c' : Configuration 𝒜 r s V} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

def localConfigurationSeq (M : ℝ → CompatibleMetric B) (tn : ι → ℝ) (cn : ι → Configuration 𝒜 r s V) (S : Finset X) (a : Fin 𝒜.numCharts) (n : ι) :
    LocalConfiguration r s V :=
  ⟨𝒜.chartTargetOver (↑S)ᶜ a, (M (tn n)).frame a, (cn n).potential a, (cn n).matterField a⟩

def localConfigurationLimit (M : ℝ → CompatibleMetric B) (t' : ℝ) (c' : Configuration 𝒜 r s V) (S : Finset X) (a : Fin 𝒜.numCharts) : LocalConfiguration r s V :=
  ⟨𝒜.chartTargetOver (↑S)ᶜ a, (M t').frame a, c'.potential a, c'.matterField a⟩

theorem localConfigurationSeq_admissibleNear
    (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n))
    (a : Fin 𝒜.numCharts) : EventuallySmoothLocally (l : Filter ι) (localConfigurationSeq M tn cn S a) (𝒜.chartTargetOver (↑S)ᶜ a) := by
  intro x hx
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 (isOpen_chartTargetOver_compl 𝒜 S.finite_toSet a) x hx
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hev] with n hn
  have hs : ball x ρ ⊆ 𝒜.chartTarget a := hb.trans (chartTargetOver_subset 𝒜 _ a)
  exact ⟨isSmoothOn_mono ((M (tn n)).frame_isSmoothOn a) isOpen_ball hs, (hn.2.isConnection.smooth a).mono hs,
    (hn.2.isSmoothSection.1 a).mono hs⟩

theorem convergesAfterGauge_localConfigurationSeq (hM : CompatibleMetric.IsSmoothFamily M) (hR : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n))
    (a : Fin 𝒜.numCharts) : ConvergesAfterGauge P (l : Filter ι) (localConfigurationSeq M tn cn S a) (fun n => g n a) (localConfigurationLimit M t' c' S a) where
  frame_isSmoothOn := isSmoothOn_mono ((M t').frame_isSmoothOn a) (isOpen_chartTargetOver_compl 𝒜 S.finite_toSet a) (chartTargetOver_subset 𝒜 _ a)
  eventuallySmoothLocally := localConfigurationSeq_admissibleNear hev a
  eventuallyUnitaryLocally := hR.eventuallyUnitary a
  tendsto_frame := tendstoSmoothLocally_mono (tendstoSmoothLocally_of_tendsto_param (isOpen_chartTarget 𝒜 a) (F := fun t x => (M t).frame a x) (hM a) hR.tendsto_time)
    (isOpen_chartTargetOver_compl 𝒜 S.finite_toSet a) (chartTargetOver_subset 𝒜 _ a)
  tendsto_potential := hR.tendsto_potential a
  tendsto_spinor := hR.tendsto_matterField a

theorem convergesAfterGauge_mul_gaugeTransform [Fact CurvatureGaugeCovariant] (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    (hR : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n))
    (h : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (hh : ∀ᶠ n in (l : Filter ι), (Bn n).1.IsGaugeTransformation (h n) ∧
      𝒜.EqOnTargets (cn n).potential (((Bn n).metric M (tn n)).applyGauge (h n) (cn n)).potential ∧
      𝒜.EqOnTargets (cn n).matterField (((Bn n).metric M (tn n)).applyGauge (h n) (cn n)).matterField) (a : Fin 𝒜.numCharts) :
    ConvergesAfterGauge P (l : Filter ι) (localConfigurationSeq M tn cn S a) (fun n x => g n a x * h n a x) (localConfigurationLimit M t' c' S a) := by
  have hO := isOpen_chartTargetOver_compl 𝒜 S.finite_toSet a
  have near : ∀ x ∈ 𝒜.chartTargetOver (↑S)ᶜ a, ∃ ρ > 0, ball x ρ ⊆ 𝒜.chartTargetOver (↑S)ᶜ a ∧
      ∀ᶠ n in (l : Filter ι), IsSmoothUnitaryOn (g n a) (ball x ρ) := by
    intro x hx
    obtain ⟨ρ, hρ, H⟩ := hR.eventuallyUnitary a x hx
    obtain ⟨ρ₀, hρ₀, hb⟩ := Metric.isOpen_iff.1 hO x hx
    refine ⟨min ρ ρ₀, lt_min hρ hρ₀, (ball_subset_ball (min_le_right _ _)).trans hb, ?_⟩
    filter_upwards [H] with n hn
    exact ⟨hn.contDiffOn.mono (ball_subset_ball (min_le_left _ _)),
      fun y hy => hn.mem_unitary y (ball_subset_ball (min_le_left _ _) hy)⟩
  refine ⟨isSmoothOn_mono ((M t').frame_isSmoothOn a) hO (chartTargetOver_subset 𝒜 _ a), localConfigurationSeq_admissibleNear hev a, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨ρ, hρ, hb, H⟩ := near x hx
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [H, hh] with n hn hhn
    have hs : ball x ρ ⊆ 𝒜.chartTarget a := hb.trans (chartTargetOver_subset 𝒜 _ a)
    exact ⟨hn.contDiffOn.mul (hhn.1.smooth a |>.mono hs),
      fun y hy => mul_mem (hn.mem_unitary y hy) (hhn.1.mem_unitary a y (hs hy))⟩
  · exact (convergesAfterGauge_localConfigurationSeq hM hR hev a).tendsto_frame
  · refine tendstoSmoothLocally_congr_of_eventuallyEq_near (hR.tendsto_potential a) fun x hx => ?_
    obtain ⟨ρ, hρ, hb, H⟩ := near x hx
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [H, hh, hev] with n hn hhn hevn y hy
    have hs : ball x ρ ⊆ 𝒜.chartTarget a := hb.trans (chartTargetOver_subset 𝒜 _ a)
    have GC := (Fact.out : CurvatureGaugeCovariant) r s ((M (tn n)).frame a) (ball x ρ) ((cn n).potential a) (h n a)
      (isSmoothOn_mono ((M (tn n)).frame_isSmoothOn a) isOpen_ball hs) ((hevn.2.isConnection.smooth a).mono hs)
      ⟨(hhn.1.smooth a).mono hs, fun z hz => hhn.1.mem_unitary a z (hs hz)⟩
    have e1 : (cn n).potential a y = gaugeTransform ((M (tn n)).frame a) (h n a) ((cn n).potential a) y := hhn.2.1 a (hs hy)
    show gaugeTransform ((M (tn n)).frame a) (g n a) ((cn n).potential a) y =
      gaugeTransform ((M (tn n)).frame a) (fun x => g n a x * h n a x) ((cn n).potential a) y
    rw [gaugeTransform_apply_congr _ _ e1]
    exact GC.2.2.2.1 (g n a) hn hy
  · refine tendstoSmoothLocally_congr_of_eventuallyEq_near (hR.tendsto_matterField a) fun x hx => ?_
    obtain ⟨ρ, hρ, hb, -⟩ := near x hx
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [hh] with n hhn y hy
    have hs : ball x ρ ⊆ 𝒜.chartTarget a := hb.trans (chartTargetOver_subset 𝒜 _ a)
    have e1 : P.groupAction (h n a y) ((cn n).matterField a y) = (cn n).matterField a y := (hhn.2.2 a (hs hy)).symm
    show P.groupAction (g n a y) ((cn n).matterField a y) = P.groupAction (g n a y * h n a y) ((cn n).matterField a y)
    rw [hP.groupAction_mul, ContinuousLinearMap.mul_apply, e1]

theorem exists_unitary_limit_of_gauge_fixing [Fact GaugeLimitsDifferByTransform] [Fact SmoothExtensionAcrossShadowRays] [Fact CurvatureGaugeCovariant] (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    (hR : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n))
    (h : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (hh : ∀ᶠ n in (l : Filter ι), (Bn n).1.IsGaugeTransformation (h n) ∧
      𝒜.EqOnTargets (cn n).potential (((Bn n).metric M (tn n)).applyGauge (h n) (cn n)).potential ∧
      𝒜.EqOnTargets (cn n).matterField (((Bn n).metric M (tn n)).applyGauge (h n) (cn n)).matterField) (a : Fin 𝒜.numCharts) :
    ∃ T : RealFourSpace → GaugeAmbientAlgebra r s, IsSmoothUnitaryOn T (𝒜.chartTarget a) ∧ Set.EqOn (c'.potential a) (gaugeTransform ((M t').frame a) T (c'.potential a)) (𝒜.chartTarget a) ∧
      Set.EqOn (c'.matterField a) (fun x => P.groupAction (T x) (c'.matterField a x)) (𝒜.chartTarget a) ∧
      ∀ x ∈ 𝒜.chartTargetOver (↑S)ᶜ a, Tendsto (fun n => g n a x * h n a x * star (g n a x)) (l : Filter ι) (𝓝 (T x)) := by
  obtain ⟨t, ht, hconv, hA, hΦ⟩ := (Fact.out : GaugeLimitsDifferByTransform) r s V P 0 hP ι l (localConfigurationSeq M tn cn S a)
    (fun n x => g n a x * h n a x) (fun n => g n a) (𝒜.chartTargetOver (↑S)ᶜ a) ((M t').frame a) (c'.potential a) (c'.potential a)
    (c'.matterField a) (c'.matterField a) (convergesAfterGauge_mul_gaugeTransform hP hM hR hev h hh a) (convergesAfterGauge_localConfigurationSeq hM hR hev a)
  have hZ : 𝒜.chartTarget a \ 𝒜.chartTargetOver (↑S) a = 𝒜.chartTargetOver (↑S)ᶜ a := (chartTargetOver_compl 𝒜 _ a).symm
  obtain ⟨T, hT, hTt, hTA⟩ := ((Fact.out : SmoothExtensionAcrossShadowRays) (𝒜.chartTarget a) (𝒜.chartTargetOver (↑S) a) (𝒜.chartTargetOver (↑S) a)
    (isOpen_chartTarget 𝒜 a) (chartTargetOver_finite 𝒜 S.finite_toSet a) (Or.inl rfl)).2 r s ((M t').frame a) (c'.potential a) (c'.potential a) t
    ((M t').frame_isSmoothOn a) (hR.limit_isConfiguration.isConnection.smooth a) (hR.limit_isConfiguration.isConnection.smooth a) (by rw [hZ]; exact ht)
    (by rw [hZ]; exact hA)
  have hTx : ∀ x ∈ 𝒜.chartTargetOver (↑S)ᶜ a, T x = t x := fun x hx => hTt (by rw [hZ]; exact hx)
  refine ⟨T, hT, hTA, ?_, fun x hx => ?_⟩
  · refine eqOn_of_eq_off_finite (isOpen_chartTarget 𝒜 a) (chartTargetOver_finite 𝒜 S.finite_toSet a) (hR.limit_isConfiguration.isSmoothSection.1 a).continuousOn
      ((hP.contDiff_groupAction.continuous.comp_continuousOn hT.contDiffOn.continuousOn).clm_apply
        (hR.limit_isConfiguration.isSmoothSection.1 a).continuousOn) fun x hx hxF => ?_
    have hx' := mem_chartTargetOver_compl 𝒜 hx hxF
    rw [hTx x hx']
    exact hΦ hx'
  · rw [hTx x hx]
    exact tendsto_of_tendstoSmoothLocally hconv hx

theorem eventually_mem_unitary (hR : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g) {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTargetOver (↑S)ᶜ a) : ∀ᶠ n in (l : Filter ι), g n a x ∈ unitary (GaugeAmbientAlgebra r s) := by
  obtain ⟨ρ, hρ, H⟩ := hR.eventuallyUnitary a x hx
  filter_upwards [H] with n hn
  exact hn.mem_unitary x (mem_ball_self hρ)

end ChartwiseGaugeLimit

open ChartwiseGaugeLimit in
theorem stabilizer_limit_property [Fact GaugeLimitsDifferByTransform] [Fact SmoothExtensionAcrossShadowRays] [Fact CurvatureGaugeCovariant] : StabilizerLimitExists := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev h hh
  choose T hTu hTA hTΦ hTl using fun a => exists_unitary_limit_of_gauge_fixing hP hM hR hev h hh a
  refine ⟨T, ⟨fun a => (hTu a).contDiffOn, fun a x hx => (hTu a).mem_unitary x hx, ?_⟩,
    fun a x hx => hTA a hx, fun a x hx => hTΦ a hx, fun a x hx => hTl a x hx⟩
  intro a b x hx
  have hK : ContinuousOn (SpinGaugeMonoid.gaugePart (B'.1.liftedTransition a b)) (𝒜.overlap a b) :=
    (continuous_snd.comp continuous_snd).comp_continuousOn (B'.1.contDiffOn_liftedTransition a b).continuousOn
  have hTa : ContinuousOn (T a) (𝒜.overlap a b) := (hTu a).contDiffOn.continuousOn.mono fun _ hy => hy.1
  have hTb : ContinuousOn (fun y => T b (𝒜.transition a b y)) (𝒜.overlap a b) :=
    (hTu b).contDiffOn.continuousOn.comp (continuousOn_transition 𝒜 a b) fun _ hy => transition_mem_chartTarget 𝒜 hy
  refine eqOn_of_eq_off_finite (isOpen_overlap 𝒜 a b) (chartTargetOver_finite 𝒜 S.finite_toSet a) (hTa.mul hK) (hK.mul hTb)
    (fun y hy hyF => ?_) hx
  have hy' := mem_chartTargetOver_compl 𝒜 hy.1 hyF
  have hz := transition_mem_chartTargetOver 𝒜 hy hy'
  have l1 := hTl a y hy'
  have l2 := hTl b _ hz
  have l3 := tendsto_of_tendstoSmoothLocally (hR.tendsto_transition a b) ⟨hy, hy'⟩
  have e : ∀ᶠ n in (l : Filter ι),
      g n a y * h n a y * star (g n a y) *
        (g n a y * SpinGaugeMonoid.gaugePart ((Bn n).1.liftedTransition a b) y * star (g n b (𝒜.transition a b y))) =
      g n a y * SpinGaugeMonoid.gaugePart ((Bn n).1.liftedTransition a b) y * star (g n b (𝒜.transition a b y)) *
        (g n b (𝒜.transition a b y) * h n b (𝒜.transition a b y) * star (g n b (𝒜.transition a b y))) := by
    filter_upwards [eventually_mem_unitary hR hy', eventually_mem_unitary hR hz, hh] with n hua hub hhn
    have c1 := hhn.1.mul_gaugePart_eq a b y hy
    have u1 := Unitary.star_mul_self_of_mem hua
    have u2 := Unitary.star_mul_self_of_mem hub
    set G := g n a y
    set G' := g n b (𝒜.transition a b y)
    set K := SpinGaugeMonoid.gaugePart ((Bn n).1.liftedTransition a b) y
    have s1 : G * h n a y * star G * (G * K * star G') = G * (h n a y * ((star G * G) * (K * star G'))) := by
      simp only [mul_assoc]
    have s2 : G * K * star G' * (G' * h n b (𝒜.transition a b y) * star G') =
        G * (K * ((star G' * G') * (h n b (𝒜.transition a b y) * star G'))) := by
      simp only [mul_assoc]
    rw [s1, s2, u1, u2, one_mul, one_mul, ← mul_assoc (h n a y) K, c1, mul_assoc]
  exact tendsto_nhds_unique ((l1.mul l3).congr' e) (l3.mul l2)

end MonopoleEquations
