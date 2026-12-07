import MonopoleEquations.NeckSplicingLimits.CovariantSectionLimits
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CovariantSectionLimits
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def covariantOperatorSection {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
    (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) : 𝒜.LocalFamily V := fun a => P.chiralOperator (M.frame a) (c.potential a) (c.matterField a)

theorem tendstoSmoothLocally_inner_indicatorTarget [Fact TendstoSmoothLocallyClosureProperties] {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
    (P : QuaternionicRepresentation r s V) (hv : P.IsQuaternionicUnitary) {ι : Type} {l : Ultrafilter ι} {S : Finset X}
    {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (a : Fin 𝒜.numCharts) (hsub : 𝒜.chartTargetOver (↑S)ᶜ a ⊆ 𝒜.chartTarget a)
    (hunit : EventuallyUnitaryLocally (l : Filter ι) (fun n => g n a) (𝒜.chartTargetOver (↑S)ᶜ a))
    {u v : ι → 𝒜.LocalFamily V} {u' v' : 𝒜.LocalFamily V}
    (hu : TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a) (fun n x => P.groupAction (g n a x) (u n a x)) (u' a))
    (hw : TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a) (fun n x => P.groupAction (g n a x) (v n a x)) (v' a)) :
    TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a) (fun n x => ⟪𝒜.indicatorTarget (u n) a x, 𝒜.indicatorTarget (v n) a x⟫)
      (fun x => ⟪𝒜.indicatorTarget u' a x, 𝒜.indicatorTarget v' a x⟫) := by
  have h := tendstoSmoothLocally_bilinear_apply hu hw (innerSL ℝ (E := V))
  refine tendstoSmoothLocally_congr_of_eventuallyEqOn h (fun x hx => ?_) (fun x hx => ?_)
  · simp only [FiniteAtlas.indicatorTarget, indicator_of_mem (hsub hx)]
    rfl
  · obtain ⟨ρ₁, hρ₁, hev⟩ := hunit x hx
    obtain ⟨ρ₂, hρ₂, hb⟩ := Metric.isOpen_iff.1 hu.isOpen x hx
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, hev.mono fun n hn y hy => ?_⟩
    have hy1 : y ∈ ball x ρ₁ := ball_subset_ball (min_le_left _ _) hy
    have hy2 : y ∈ 𝒜.chartTarget a := hsub (hb (ball_subset_ball (min_le_right _ _) hy))
    simp only [FiniteAtlas.indicatorTarget, indicator_of_mem hy2]
    exact (inner_groupAction_of_mem_unitary P hv (hn.mem_unitary y hy1) _ _).symm

theorem integral_eq_of_frame_eq {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}
    (G G' : OrthonormalFrameMetric 𝒜) (h : G.frame = G'.frame) (f : 𝒜.LocalFamily ℝ) : G.integral f = G'.integral f := by
  unfold OrthonormalFrameMetric.integral OrthonormalFrameMetric.frameVolumeMeasure
  rw [h]

theorem frameGeometry_frame {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) : M.frameGeometry.frame = M.frame := rfl

theorem integral_frameGeometry_metric {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) (f : 𝒜.LocalFamily ℝ) :
    (B'.metric M t).frameGeometry.integral f = (M t).frameGeometry.integral f :=
  integral_eq_of_frame_eq _ _ (by rw [frameGeometry_frame, frameGeometry_frame]; rfl) f

theorem covariantOperatorSection_metric {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) (c : Configuration 𝒜 r s V) :
    covariantOperatorSection (B'.metric M t) c = covariantOperatorSection (M t) c := rfl

theorem tendsto_integral_inner_covariantOperatorSection [Fact IntegralLimitWithAtoms] [Fact OperatorsTendstoModGauge] [Fact StandardRepresentationsCompatible] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold]
    [Fact IntegralPropertiesHold] [Fact TendstoSmoothLocallyProperties] [Fact TendstoSmoothLocallyClosureProperties]
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B) (M : ℝ → CompatibleMetric B) (hv : P.IsQuaternionicUnitary)
    (hsm : CompatibleMetric.IsSmoothFamily M) {ι : Type} {l : Ultrafilter ι} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V}
    {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    (hR : TendstoModGaugeOffFinite (l : Filter ι) M (fun _ => ⟨B, hB⟩) tn cn B' t' c' S g)
    (hcfg : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ (M (tn n)).IsSmoothConfiguration (cn n))
    {w : ι → 𝒜.LocalFamily V} {w' : 𝒜.LocalFamily V}
    (hw : ∀ᶠ n in (l : Filter ι), B.negativeActionCocycle.IsSmoothSection (w n) ∧
      (M (tn n)).frameGeometry.integral (fun a x => ⟪w n a x, w n a x⟫) ≤ 1)
    (hw' : B'.1.negativeActionCocycle.IsSmoothSection w') (hwc : TendstoSectionsModGauge (l : Filter ι) S g (fun h v => P.groupAction h v) w w')
    (hnsq : Tendsto (fun n => (M (tn n)).frameGeometry.integral fun a x =>
        ⟪𝒜.indicatorTarget (covariantOperatorSection (M (tn n)) (cn n)) a x, 𝒜.indicatorTarget (covariantOperatorSection (M (tn n)) (cn n)) a x⟫) l
      (𝓝 ((M t').frameGeometry.integral fun a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M t') c') a x, 𝒜.indicatorTarget (covariantOperatorSection (M t') c') a x⟫))) :
    Tendsto (fun n => (M (tn n)).frameGeometry.integral fun a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M (tn n)) (cn n)) a x, w n a x⟫) l
      (𝓝 ((M t').frameGeometry.integral fun a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M t') c') a x, w' a x⟫)) := by
  have hTR := ‹Fact StandardRepresentationsCompatible›.out r s V X P 𝒜 B (M 0) hv
  have hTR' := ‹Fact StandardRepresentationsCompatible›.out r s V X P 𝒜 B'.1 (B'.metric M 0) hv
  have hκM : B.negativeActionCocycle.IsOrthogonalCocycle := by
    have h := hTR.2.2.2 V P.negativeAction hTR.1.2.2.2.2.1
    rwa [hTR.2.1.2.2.2.2.1] at h
  have hκM' : B'.1.negativeActionCocycle.IsOrthogonalCocycle := by
    have h := hTR'.2.2.2 V P.negativeAction hTR'.1.2.2.2.2.1
    rwa [hTR'.2.1.2.2.2.2.1] at h
  have hgP : gaugeAction P.positiveAction = fun (g : GaugeAmbientAlgebra r s) (v : V) => P.groupAction g v := hTR.2.2.1.2.2.1
  have hgM : gaugeAction P.negativeAction = fun (g : GaugeAmbientAlgebra r s) (v : V) => P.groupAction g v := hTR.2.2.1.2.2.2.1
  have hA : 𝒜.IsAdmissible := ‹Fact AtlasPropertiesHold›.out 𝒜
  have hMA : ∀ t, (M t).frameGeometry.IntegralProperties := fun t => ‹Fact IntegralPropertiesHold›.out (M t).frameGeometry
  have hcoc : TransitionCocycle.SmoothSectionCalculus (M 0).frameGeometry B.negativeActionCocycle B.negativeActionCocycle := ‹Fact HasSmoothSectionCalculus›.out (M 0).frameGeometry B.negativeActionCocycle B.negativeActionCocycle
  have hcoc' : TransitionCocycle.SmoothSectionCalculus (M 0).frameGeometry B'.1.negativeActionCocycle B'.1.negativeActionCocycle := ‹Fact HasSmoothSectionCalculus›.out (M 0).frameGeometry B'.1.negativeActionCocycle B'.1.negativeActionCocycle
  have hop := ‹Fact OperatorsTendstoModGauge›.out r s V X P 𝒜 B M hv hsm ι l (fun _ => ⟨B, hB⟩) tn cn B' t' c' S g hR hcfg
  have hΦ : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) (fun n => (cn n).matterField) c'.matterField := by
    rw [hgP]; exact hR.tendsto_matterField
  have hD0 := (hop.2.2.2.1 (fun n => (cn n).matterField) c'.matterField (hcfg.mono fun n h => h.2.isSmoothSection.1) hΦ).1
  rw [hgM] at hD0
  have hD : TendstoSectionsModGauge (l : Filter ι) S g (fun h v => P.groupAction h v) (fun n => covariantOperatorSection (M (tn n)) (cn n))
      (covariantOperatorSection (M t') c') := hD0
  have hsmooth : ∀ᶠ n in (l : Filter ι), B.negativeActionCocycle.IsSmoothSection (𝒜.indicatorTarget (covariantOperatorSection (M (tn n)) (cn n))) := by
    filter_upwards [hcfg] with n h
    exact hcoc.isSmoothSection_indicatorTarget ((‹Fact HasSmoothOperations›.out (M (tn n)) (fun _ => 1) hv).isSmoothSection_chiralOperator h.2.isConnection h.2.isSmoothSection)
  have hsmooth' : B'.1.negativeActionCocycle.IsSmoothSection (𝒜.indicatorTarget (covariantOperatorSection (M t') c')) :=
    hcoc'.isSmoothSection_indicatorTarget ((‹Fact HasSmoothOperations›.out (B'.metric M t') (fun _ => 1) hv).isSmoothSection_chiralOperator hR.limit_isConfiguration.isConnection hR.limit_isConfiguration.isSmoothSection)
  have hfC : ∀ᶠ n in (l : Filter ι), 𝒜.IsContinuous ((fun n a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M (tn n)) (cn n)) a x, 𝒜.indicatorTarget (w n) a x⟫) n) := by
    filter_upwards [hsmooth, hw] with n h1 h2
    exact (hcoc.isSmooth_inner hκM h1 (hcoc.isSmoothSection_indicatorTarget h2.1)).1
  have hf'C : 𝒜.IsContinuous (fun a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M t') c') a x, 𝒜.indicatorTarget w' a x⟫) := (hcoc'.isSmooth_inner hκM' hsmooth' (hcoc'.isSmoothSection_indicatorTarget hw')).1
  have hFC : ∀ᶠ n in (l : Filter ι), 𝒜.IsContinuous ((fun n a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M (tn n)) (cn n)) a x, 𝒜.indicatorTarget (covariantOperatorSection (M (tn n)) (cn n)) a x⟫) n) := by
    filter_upwards [hsmooth] with n h1
    exact (hcoc.isSmooth_inner hκM h1 h1).1
  have hF'C : 𝒜.IsContinuous (fun a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M t') c') a x, 𝒜.indicatorTarget (covariantOperatorSection (M t') c') a x⟫) := (hcoc'.isSmooth_inner hκM' hsmooth' hsmooth').1
  have hGC : ∀ᶠ n in (l : Filter ι), 𝒜.IsContinuous ((fun n a x => ⟪𝒜.indicatorTarget (w n) a x, 𝒜.indicatorTarget (w n) a x⟫) n) := by
    filter_upwards [hw] with n h2
    exact (hcoc.isSmooth_inner hκM (hcoc.isSmoothSection_indicatorTarget h2.1) (hcoc.isSmoothSection_indicatorTarget h2.1)).1
  have hSo : IsOpen ((↑S : Set X)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  have hsub : ∀ a, 𝒜.chartTargetOver (↑S)ᶜ a ⊆ 𝒜.chartTarget a := fun a => inter_subset_left
  have hunif : ∀ {u v : ι → 𝒜.LocalFamily V} {u' v' : 𝒜.LocalFamily V},
      TendstoSectionsModGauge (l : Filter ι) S g (fun h v => P.groupAction h v) u u' →
      TendstoSectionsModGauge (l : Filter ι) S g (fun h v => P.groupAction h v) v v' →
      ∀ a, ∀ K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a, IsCompact K →
        TendstoUniformlyOn (fun n x => ⟪𝒜.indicatorTarget (u n) a x, 𝒜.indicatorTarget (v n) a x⟫)
          (fun x => ⟪𝒜.indicatorTarget u' a x, 𝒜.indicatorTarget v' a x⟫) l K :=
    fun hu hu' a K hK hKc => tendstoUniformlyOn_of_tendstoSmoothLocally (tendstoSmoothLocally_inner_indicatorTarget P hv a (hsub a) (hR.eventuallyUnitary a) (hu a) (hu' a)) hK hKc
  have hIS := ‹Fact IntegralLimitWithAtoms›.out r s V X P 𝒜 B M hv hsm ι l tn t' S
  have hF0 := (hIS (fun n a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M (tn n)) (cn n)) a x, 𝒜.indicatorTarget (covariantOperatorSection (M (tn n)) (cn n)) a x⟫) (fun a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M t') c') a x, 𝒜.indicatorTarget (covariantOperatorSection (M t') c') a x⟫) hR.tendsto_time hF'C hFC (hunif hD hD)).2
    (Eventually.of_forall fun n a x _ => real_inner_self_nonneg) hnsq
  have hmain := (hIS (fun n a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M (tn n)) (cn n)) a x, 𝒜.indicatorTarget (w n) a x⟫) (fun a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M t') c') a x, 𝒜.indicatorTarget w' a x⟫) hR.tendsto_time hf'C hfC (hunif hD hwc)).1 (fun _ => 0) (by
    intro q hq
    have hq' := hA.mem_chart_chartIndex_source q
    refine ⟨𝒜.chartIndex q, hq', ?_⟩
    have hyU : 𝒜.chart (𝒜.chartIndex q) q ∈ 𝒜.chartTarget (𝒜.chartIndex q) := (𝒜.chart (𝒜.chartIndex q)).map_source hq'
    obtain ⟨ε, hε, hbε⟩ := Metric.isOpen_iff.1 (hA.isOpen_chartTarget (𝒜.chartIndex q)) _ hyU
    have hcb : closedBall (𝒜.chart (𝒜.chartIndex q) q) (ε / 2) ⊆ 𝒜.chartTarget (𝒜.chartIndex q) :=
      (closedBall_subset_ball (half_lt_self hε)).trans hbε
    refine massConcentratesAt_mul_of_abs_le_half_mul_add (half_pos hε) (f := fun n x => (fun n a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M (tn n)) (cn n)) a x, 𝒜.indicatorTarget (w n) a x⟫) n (𝒜.chartIndex q) x)
      (F := fun n x => (fun n a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M (tn n)) (cn n)) a x, 𝒜.indicatorTarget (covariantOperatorSection (M (tn n)) (cn n)) a x⟫) n (𝒜.chartIndex q) x) (G := fun n x => (fun n a x => ⟪𝒜.indicatorTarget (w n) a x, 𝒜.indicatorTarget (w n) a x⟫) n (𝒜.chartIndex q) x)
      (w := fun n x => ((M (tn n)).frame (𝒜.chartIndex q)).volumeDensity x) (hF0 q hq (𝒜.chartIndex q) hq') ?_ ?_ ?_
    · exact Eventually.of_forall fun n x _ => ⟨fun t ht => abs_inner_le_half_mul_add ht _ _, volumeDensity_nonneg _ _⟩
    · filter_upwards [hfC, hFC, hGC] with n h1 h2 h3
      exact ⟨(h1.2 _).mono hcb, (h2.2 _).mono hcb, (h3.2 _).mono hcb,
        (continuousOn_volumeDensity ((M (tn n)).frame_isSmoothOn _)).mono hcb⟩
    · filter_upwards [hw, hGC] with n h1 h2 δ hδ
      have hb : ball (𝒜.chart (𝒜.chartIndex q) q) δ ⊆ 𝒜.chartTarget (𝒜.chartIndex q) :=
        ball_subset_closedBall.trans ((closedBall_subset_closedBall hδ.2).trans hcb)
      have h3 := setIntegral_ball_le_integral (M (tn n)).frameGeometry h2 (fun a x _ => real_inner_self_nonneg) (𝒜.chartIndex q) hb
      have heq : (M (tn n)).frameGeometry.integral ((fun n a x => ⟪𝒜.indicatorTarget (w n) a x, 𝒜.indicatorTarget (w n) a x⟫) n) = (M (tn n)).frameGeometry.integral fun a x => ⟪w n a x, w n a x⟫ :=
        (hMA _).integral_congr fun a x hx => by simp [FiniteAtlas.indicatorTarget, indicator_of_mem hx]
      exact h3.trans (heq ▸ h1.2))
  simp only [Finset.sum_const_zero, add_zero] at hmain
  have e1 : ∀ n, (M (tn n)).frameGeometry.integral ((fun n a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M (tn n)) (cn n)) a x, 𝒜.indicatorTarget (w n) a x⟫) n) =
      (M (tn n)).frameGeometry.integral fun a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M (tn n)) (cn n)) a x, w n a x⟫ := fun n =>
    (hMA _).integral_congr fun a x hx => by simp [FiniteAtlas.indicatorTarget, indicator_of_mem hx]
  have e2 : (M t').frameGeometry.integral (fun a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M t') c') a x, 𝒜.indicatorTarget w' a x⟫) = (M t').frameGeometry.integral fun a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (M t') c') a x, w' a x⟫ :=
    (hMA _).integral_congr fun a x hx => by simp [FiniteAtlas.indicatorTarget, indicator_of_mem hx]
  rw [← e2]
  exact hmain.congr e1

end CovariantSectionLimits
end MonopoleEquations
