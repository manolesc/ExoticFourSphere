import MonopoleEquations.LinearizationLimits.DeformationScalarPartApproximation
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace DeformationScalarPartLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem infinitesimalGaugeAction_smul (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) {ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s} {x : RealFourSpace}
    (hξ : DifferentiableAt ℝ ξ x) (c : ℝ) :
    P.infinitesimalGaugeAction e A Φ (fun y => c • ξ y) x = c • P.infinitesimalGaugeAction e A Φ ξ x := by
  have hd : ∀ i, e.directionalDeriv i (fun y => c • ξ y) x = c • e.directionalDeriv i ξ x := fun i => by
    rw [directionalDeriv_smul (f := fun _ => c) e i (differentiableAt_const c) hξ]
    simp [Frame.directionalDeriv]
  have hcov : covariantDeriv e (adjointConnection A) (fun y => c • ξ y) x = c • covariantDeriv e (adjointConnection A) ξ x := by
    apply WithLp.ofLp_injective
    funext i
    simp [covariantDeriv, covariantDerivAlong, hd, map_smul, smul_add]
  simp only [QuaternionicRepresentation.infinitesimalGaugeAction, hcov, map_smul]
  apply WithLp.ofLp_injective
  simp [smul_neg]

theorem covariantDeriv_eq_zero_of_infinitesimalGaugeAction_eq_zero (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) {ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s} {x : RealFourSpace}
    (h : P.infinitesimalGaugeAction e A Φ ξ x = 0) : covariantDeriv e (adjointConnection A) ξ x = 0 := by
  have := congrArg WithLp.fst h
  simpa [QuaternionicRepresentation.infinitesimalGaugeAction] using this

end DeformationScalarPartLimit
open DeformationScalarPartLimit

theorem infinitesimalFreenessIsOpen_holds [Fact TendstoL2ZeroOfWeaklyNullOffFinite] [Fact DeformationOperatorGaugePartSurjective] [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge]
    [Fact PointsHaveZeroCapacity] [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold]
    [Fact HasMetricConnectionCalculus] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : InfinitesimalFreenessIsOpen := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hc hev b _hb hfree
  by_contra hcon
  have hnot := (Ultrafilter.eventually_not (f := l)).mpr hcon
  have hex : ∀ n, ∃ ξ : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s),
      (¬ ∀ ξ ∈ (Bn n).1.adjointCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a,
        P.infinitesimalGaugeAction ((M (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a) (ξ a) x = 0) → ξ = 0) →
      ξ ∈ (Bn n).1.adjointCocycle.smoothSections ∧
        (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.infinitesimalGaugeAction ((M (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a) (ξ a) x = 0) ∧ ξ ≠ 0 := by
    intro n
    by_cases h : ∀ ξ ∈ (Bn n).1.adjointCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a,
        P.infinitesimalGaugeAction ((M (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a) (ξ a) x = 0) → ξ = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · push Not at h
      obtain ⟨ξ, h1, h2, h3⟩ := h
      exact ⟨ξ, fun _ => ⟨h1, h2, h3⟩⟩
  choose ξ0 hξ0 using hex
  let cc : ι → ℝ := fun n => 1 / √((M (tn n)).l2NormSq (ξ0 n))
  let ξn : ι → 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s) := fun n a x => cc n • ξ0 n a x
  have hA := finiteAtlas_isAdmissible 𝒜
  have hgood : ∀ᶠ n in (l : Filter ι), (Bn n).1.adjointCocycle.IsSmoothSection (ξn n) ∧
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.infinitesimalGaugeAction ((M (tn n)).frame a) ((cn n).potential a) ((cn n).matterField a) (ξn n a) x = 0) ∧
      (M (tn n)).l2NormSq (ξn n) = 1 := by
    filter_upwards [hnot] with n hn
    obtain ⟨h1, h2, h3⟩ := hξ0 n hn
    have vA := adjointCocycle_isOrthogonalCocycle hP ((Bn n).metric M 0)
    have hpos : 0 < (M (tn n)).l2NormSq (ξ0 n) := integral_norm_sq_pos_of_ne_zero (M (tn n)).frameGeometry vA h1 h3
    refine ⟨((Bn n).1.adjointCocycle.smoothSections.smul_mem (cc n) h1).1, fun a x hx => ?_, ?_⟩
    · have hd : DifferentiableAt ℝ (ξ0 n a) x :=
        ((h1.1.1 a).contDiffAt ((hA.isOpen_chartTarget a).mem_nhds hx)).differentiableAt (by simp)
      show P.infinitesimalGaugeAction _ _ _ (fun y => cc n • ξ0 n a y) x = 0
      rw [infinitesimalGaugeAction_smul P _ _ _ hd, h2 a x hx, smul_zero]
    · have e1 : (M (tn n)).l2NormSq (ξn n) = cc n ^ 2 * (M (tn n)).l2NormSq (ξ0 n) := by
        rw [CompatibleMetric.l2NormSq, CompatibleMetric.l2NormSq, ← (frameMetric_integralProperties _).integral_const_mul]
        congr 1
        funext a x
        simp only [ξn, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [e1]
      simp only [cc, div_pow, one_pow, Real.sq_sqrt hpos.le]
      field_simp
  let u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V) := fun n a x => orthogonalSumMk 0 (orthogonalSumMk (ξn n a x) 0)
  have hu : ∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (u n) ∧
      (M (tn n)).l2NormSq (u n) + (M (tn n)).l2NormSq ((M (tn n)).localCovariantDeriv (cn n).potential (u n)) ≤ 1 := by
    filter_upwards [hgood] with n h
    have hD := (@Fact.out DeformationOperatorGlobalProperties _) r s V X P 𝒜 (Bn n).1 ((Bn n).metric M 0) hP
    have cP := smoothSectionCalculus_self (M 0).frameGeometry (Bn n).1.positiveActionCocycle
    have cS := smoothSectionCalculus_self (M 0).frameGeometry ((Bn n).1.selfDualCocycle (Bn n).1.adjointCocycle)
    refine ⟨(hD.2.2.2.2.1 (u n)).mpr ⟨cP.isSmoothSection_congr cP.isSmoothSection_zero fun a x _ => by simp [u, orthogonalSumMk], h.1, cS.isSmoothSection_congr cS.isSmoothSection_zero
      fun a x _ => by simp [u, orthogonalSumMk]⟩, ?_⟩
    have e1 : (M (tn n)).l2NormSq (u n) = 1 := by
      rw [← h.2.2, CompatibleMetric.l2NormSq, CompatibleMetric.l2NormSq]
      congr 1
      funext a x
      simp only [u, norm_orthogonalSumMk_gaugeAlgebra]
    have e2 : (M (tn n)).l2NormSq ((M (tn n)).localCovariantDeriv (cn n).potential (u n)) = 0 := by
      rw [CompatibleMetric.l2NormSq, (frameMetric_integralProperties _).integral_congr (g := fun _ _ => 0) fun a x hx => ?_, geometryIntegral_zero]
      have hd : DifferentiableAt ℝ (ξn n a) x :=
        ((h.1.1 a).contDiffAt ((hA.isOpen_chartTarget a).mem_nhds hx)).differentiableAt (by simp)
      have := covariantDeriv_inclusion_eq_zero P ((M (tn n)).frame a) ((cn n).potential a) hd (covariantDeriv_eq_zero_of_infinitesimalGaugeAction_eq_zero P _ _ _ (h.2.1 a x hx))
      simp only [CompatibleMetric.localCovariantDeriv, u]
      rw [this, norm_zero]
      ring
    rw [e1, e2, add_zero]
  have hw := exists_approximating_tendstoVanishingNearSections hP hM hc hev hfree hgood
  have hlim := (@Fact.out TendstoL2ZeroOfWeaklyNullOffFinite _) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hc hev u 1 hu hw
  have hone : Tendsto (fun n => (M (tn n)).l2NormSq (u n)) (l : Filter ι) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hgood] with n h
    refine (show (M (tn n)).l2NormSq (u n) = 1 from ?_).symm
    rw [← h.2.2, CompatibleMetric.l2NormSq, CompatibleMetric.l2NormSq]
    congr 1
    funext a x
    simp only [u, norm_orthogonalSumMk_gaugeAlgebra]
  exact one_ne_zero (tendsto_nhds_unique hone hlim)

instance instFactFreeOnOpenSet
    [Fact TendstoL2ZeroOfWeaklyNullOffFinite] [Fact DeformationOperatorGaugePartSurjective] [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge]
    [Fact PointsHaveZeroCapacity] [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold]
    [Fact HasMetricConnectionCalculus] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : Fact InfinitesimalFreenessIsOpen := ⟨infinitesimalFreenessIsOpen_holds⟩

end MonopoleEquations
