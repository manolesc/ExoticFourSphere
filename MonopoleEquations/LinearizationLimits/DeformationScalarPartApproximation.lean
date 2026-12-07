import MonopoleEquations.LinearizationLimits.DeformationScalarPartNormLimit
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace DeformationScalarPartLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {M : ℝ → CompatibleMetric B}
variable {ι : Type} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite}
  {t' : ℝ} {c' : Configuration 𝒜 r s V} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [BorelSpace X] in
theorem integral_eq_of_frame_eq (G G' : OrthonormalFrameMetric 𝒜) (h : G.frame = G'.frame) (f : 𝒜.LocalFamily ℝ) : G.integral f = G'.integral f := by
  simp only [OrthonormalFrameMetric.integral, OrthonormalFrameMetric.frameVolumeMeasure, h]
omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem frameGeometry_frame {B₀ : LiftedPrincipalBundle P 𝒜} (M₀ : CompatibleMetric B₀) : M₀.frameGeometry.frame = M₀.frame := rfl
omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem metric_frame (B₀ : B.EquivalentOffFinite) (t : ℝ) : (B₀.metric M t).frame = (M t).frame := rfl
omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [BorelSpace X] in
theorem metric_l2NormSq {W : Type} [NormedAddCommGroup W] (B₀ : B.EquivalentOffFinite) (t : ℝ) (f : 𝒜.LocalFamily W) :
    (B₀.metric M t).l2NormSq f = (M t).l2NormSq f := by
  rw [CompatibleMetric.l2NormSq, CompatibleMetric.l2NormSq]; exact integral_eq_of_frame_eq _ _ ((frameGeometry_frame _).trans ((metric_frame B₀ t).trans (frameGeometry_frame _).symm)) _
omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [BorelSpace X] in
theorem metric_l2Inner {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (B₀ : B.EquivalentOffFinite) (t : ℝ)
    (f h : 𝒜.LocalFamily W) : (B₀.metric M t).l2Inner f h = (M t).l2Inner f h := by
  rw [CompatibleMetric.l2Inner, CompatibleMetric.l2Inner]; exact integral_eq_of_frame_eq _ _ ((frameGeometry_frame _).trans ((metric_frame B₀ t).trans (frameGeometry_frame _).symm)) _
omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem deformationScalarPart_metric (B₀ : B.EquivalentOffFinite) (t : ℝ) (c : Configuration 𝒜 r s V) (w : 𝒜.LocalFamily (ConfigurationFibre r s V)) :
    deformationScalarPart (B₀.metric M t) c w = deformationScalarPart (M t) c w := rfl

theorem adjointCocycle_isOrthogonalCocycle [Fact StandardRepresentationsCompatible] (hP : P.IsQuaternionicUnitary) {B₀ : LiftedPrincipalBundle P 𝒜} (M₀ : CompatibleMetric B₀) : B₀.adjointCocycle.IsOrthogonalCocycle := by
  obtain ⟨⟨oAd, -⟩, ⟨eAd, -⟩, -, hV⟩ := (@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 B₀ M₀ hP
  exact eAd ▸ hV _ _ oAd

theorem isQuotientOrthogonalRep_domain_and_configuration [Fact StandardRepresentationsCompatible] (hP : P.IsQuaternionicUnitary) {B₀ : LiftedPrincipalBundle P 𝒜} (M₀ : CompatibleMetric B₀) :
    IsQuotientOrthogonalRep P P.domainFiberTangentAction ∧ IsQuotientOrthogonalRep P P.configurationFibreAction := by
  obtain ⟨⟨-, -, -, -, -, oWp, -, oX, -⟩, -⟩ := (@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 B₀ M₀ hP
  exact ⟨oWp, oX⟩

theorem exists_approximating_tendstoVanishingNearSections [Fact DeformationOperatorGaugePartSurjective] [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact PointsHaveZeroCapacity] [Fact StandardRepresentationsCompatible]
    [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold] [Fact HasMetricConnectionCalculus]
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    (hc : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n))
    (hfree : ∀ ξ ∈ B'.1.adjointCocycle.smoothSections,
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.infinitesimalGaugeAction ((M t').frame a) (c'.potential a) (c'.matterField a) (ξ a) x = 0) → ξ = 0)
    {ξn : ι → 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s)}
    (hξ : ∀ᶠ n in (l : Filter ι), (Bn n).1.adjointCocycle.IsSmoothSection (ξn n) ∧
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.infinitesimalGaugeAction ((M (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a) (ξn n a) x = 0) ∧
      (M (tn n)).l2NormSq (ξn n) = 1) :
    ∀ σ ∈ B'.1.positiveFieldCocycle.smoothSections, 𝒜.VanishesNear S σ → ∀ ε > 0, ∃ σn, TendstoVanishingNearSections (l : Filter ι) S g P.domainFiberTangentAction Bn σn σ ∧
      ∀ᶠ n in (l : Filter ι),
        |(M (tn n)).l2Inner (fun a x => (orthogonalSumMk 0 (orthogonalSumMk (ξn n a x) 0) : DeformationDomainFiber r s V)) (σn n)| ≤ ε := by
  intro σ hσ hvan ε hε
  obtain ⟨v, hv, heq, K, hK0, hKv, hKd⟩ := exists_deformationScalarPart_eq_gaugeAlgebraComponent hP (B'.metric M t') hc.limit_isConfiguration hfree hσ
  set D := 2 * K ^ 2 + 2 * ((∑ i, ‖codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i‖) * K) ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  set ε' := ε ^ 2 / (2 * (D + 1)) with hε'd
  have hε' : 0 < ε' := by positivity
  obtain ⟨β, hβs, -, ⟨O, hO, hSO, hβO⟩, hβ1, hβ2⟩ := (@Fact.out PointsHaveZeroCapacity _) r s V X P 𝒜 B (M t') hP S ε' hε'
  have hA := finiteAtlas_isAdmissible 𝒜
  set w : 𝒜.LocalFamily (ConfigurationFibre r s V) := fun a x => 𝒜.localize β a x • v a x with hwd
  have hw : w ∈ B'.1.configCocycle.smoothSections :=
    ⟨(smoothSectionCalculus_self (M t').frameGeometry _).isSmoothSection_smul (hA.isCompatible_localize β) (hA.isSmooth_localize hβs) hv.1, fun a x hx => by
      simp [w, hv.2 a x hx]⟩
  have hwv : 𝒜.VanishesNear S w := ⟨O, hO, hSO, fun a x hx => by
    have : 𝒜.localize β a x = 0 := hβO _ hx.2
    simp [w, this]⟩
  have eB' := isQuotientOrthogonalRep_adjoint_and_associatedCocycle_eq hP (B'.metric M 0)
  have oB' := isQuotientOrthogonalRep_domain_and_configuration hP (B'.metric M 0)
  obtain ⟨wn, hwn⟩ := (@Fact.out ExistsTransportedSectionSequence _) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hc hev
    (ConfigurationFibre r s V) P.configurationFibreAction oB'.2 w (eB'.2.2.2 ▸ hw) hwv
  obtain ⟨σn, hσn⟩ := (@Fact.out ExistsTransportedSectionSequence _) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hc hev
    (DeformationDomainFiber r s V) P.domainFiberTangentAction oB'.1 σ (eB'.2.2.1 ▸ hσ) hvan
  refine ⟨σn, hσn, ?_⟩
  have hlim := tendsto_l2NormSq_gaugeComponent_sub_deformationScalarPart hP hM hc hev hσ hσn hw hwn
  have hbd : (M t').l2NormSq (fun a x => gaugeAlgebraComponent σ a x - deformationScalarPart (M t') c' w a x) ≤ D * ε' := by
    have h := l2NormSq_sub_deformationScalarPart_cutoff_le hP (B'.metric M t') hc.limit_isConfiguration hv.1 (gaugeAlgebraComponent_mem_smoothSections hP (B'.metric M t') hσ).1 heq hKv hKd hβs
    simp only [metric_l2NormSq, deformationScalarPart_metric, metric_frame] at h
    refine h.trans ?_
    rw [hD, add_mul]
    gcongr
  have hlt : D * ε' < ε ^ 2 := by
    rw [hε'd, mul_div_assoc']
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ε, pow_pos hε 2]
  have hev2 := hlim.eventually (eventually_lt_nhds (lt_of_le_of_lt hbd hlt))
  filter_upwards [hev2, hξ, hev, hσn.1.choose_spec.2.2, hwn.1.choose_spec.2.2] with n h1 h2 h3 h4 h5
  have en := isQuotientOrthogonalRep_adjoint_and_associatedCocycle_eq hP ((Bn n).metric M 0)
  have vA := adjointCocycle_isOrthogonalCocycle hP ((Bn n).metric M 0)
  have hls : (Bn n).1.adjointCocycle.IsSmoothSection (gaugeAlgebraComponent (σn n)) := isSmoothSection_gaugeAlgebraComponent hP ((Bn n).metric M 0) (en.2.2.1 ▸ h4.1).1
  have hws : (Bn n).1.configCocycle.IsSmoothSection (wn n) := (en.2.2.2 ▸ h5.1).1
  have hl := l2Inner_inclusion_eq_of_infinitesimalGaugeAction_eq_zero hP ((Bn n).metric M (tn n)) h3.2 vA h2.1 h2.2.1 hls hws
  simp only [metric_l2Inner, deformationScalarPart_metric] at hl
  have hy : (Bn n).1.adjointCocycle.IsSmoothSection (fun a x => gaugeAlgebraComponent (σn n) a x - deformationScalarPart (M (tn n)) (cn n) (wn n) a x) :=
    (smoothSectionCalculus_self (M 0).frameGeometry _).isSmoothSection_sub hls (isSmoothSection_deformationScalarPart hP ((Bn n).metric M (tn n)) h3.2 hws)
  have hcs := sq_integral_inner_le_mul (M (tn n)).frameGeometry vA h2.1 hy
  have hn1 : (M (tn n)).frameGeometry.integral (fun a x => ‖ξn n a x‖ ^ 2) = 1 := h2.2.2
  rw [hn1, one_mul] at hcs
  rw [hl]
  calc |(M (tn n)).l2Inner (ξn n) (fun a x => gaugeAlgebraComponent (σn n) a x - deformationScalarPart (M (tn n)) (cn n) (wn n) a x)|
      ≤ √(ε ^ 2) := Real.abs_le_sqrt (hcs.trans h1.le)
    _ = ε := Real.sqrt_sq hε.le

end DeformationScalarPartLimit
end MonopoleEquations
