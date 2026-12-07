import MonopoleEquations.LinearizationLimits.SolutionFamilyOpenConditions
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitOfSolutions
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem integral_frameGeometry_metric_eq [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ)
    (f : 𝒜.LocalFamily ℝ) : (B'.metric M t).frameGeometry.integral f = (M t).frameGeometry.integral f := by
  simp only [OrthonormalFrameMetric.integral, OrthonormalFrameMetric.frameVolumeMeasure]
  rfl

theorem indicatorTarget_of_mem {α : Type} [Zero α] {f : 𝒜.LocalFamily α} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    𝒜.indicatorTarget f a x = f a x := Set.indicator_of_mem hx _

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem firstOrderOperator_congr_eventuallyEq {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W)
    (γ : Fin 4 → (W →L[ℝ] W')) {u u' : RealFourSpace → W} {x : RealFourSpace} (h : u =ᶠ[𝓝 x] u') :
    covariantFirstOrderOperator e Γ γ u x = covariantFirstOrderOperator e Γ γ u' x := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem indicatorTarget_eventuallyEq {α : Type} [Zero α] (f : 𝒜.LocalFamily α) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    𝒜.indicatorTarget f a =ᶠ[𝓝 x] f a :=
  Filter.eventually_of_mem ((isOpen_chartTarget a).mem_nhds hx) fun _ hy => indicatorTarget_of_mem hy

theorem chiralOperator_indicatorTarget (e : Frame) (A : GaugePotential r s) (Φ : 𝒜.LocalFamily V) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    P.chiralOperator e A (𝒜.indicatorTarget Φ a) x = P.chiralOperator e A (Φ a) x :=
  firstOrderOperator_congr_eventuallyEq _ _ _ (indicatorTarget_eventuallyEq Φ hx)

theorem chiralOperatorAdjoint_chiralOperator_indicatorTarget (e : Frame) (A : GaugePotential r s) (Φ : 𝒜.LocalFamily V) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    P.chiralOperatorAdjoint e A (P.chiralOperator e A (𝒜.indicatorTarget Φ a)) x = P.chiralOperatorAdjoint e A (P.chiralOperator e A (Φ a)) x := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply]
  congr 1
  exact firstOrderOperator_congr_eventuallyEq _ _ _ (Filter.eventually_of_mem ((isOpen_chartTarget a).mem_nhds hx) fun _ hy => chiralOperator_indicatorTarget e A Φ hy)

variable [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem hasSmoothSectionCalculus [h : Fact HasSmoothSectionCalculus] : HasSmoothSectionCalculus := h.out
theorem integralPropertiesHold [h : Fact IntegralPropertiesHold] : IntegralPropertiesHold := h.out
theorem hasSmoothOperations_of_fact [h : Fact HasSmoothOperations] : HasSmoothOperations := h.out
theorem hasAssociatedBundleCocycles_of_fact [h : Fact HasAssociatedBundleCocycles] : HasAssociatedBundleCocycles := h.out

theorem isSmoothConfiguration_indicatorTarget [Fact HasSmoothSectionCalculus] {B : LiftedPrincipalBundle P 𝒜} {M : CompatibleMetric B} {c : Configuration 𝒜 r s V} (h : M.IsSmoothConfiguration c) :
    M.IsSmoothConfiguration ⟨c.potential, 𝒜.indicatorTarget c.matterField⟩ :=
  ⟨h.isConnection, (hasSmoothSectionCalculus M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle).isSmoothSection_indicatorTarget h.isSmoothSection⟩

theorem indicatorTarget_mem_smoothSections [Fact HasSmoothSectionCalculus] {B : LiftedPrincipalBundle P 𝒜} {M : CompatibleMetric B} {c : Configuration 𝒜 r s V} (h : M.IsSmoothConfiguration c) :
    𝒜.indicatorTarget c.matterField ∈ B.positiveActionCocycle.smoothSections :=
  ⟨(isSmoothConfiguration_indicatorTarget h).isSmoothSection, fun _ _ hx => Set.indicator_of_notMem hx _⟩

theorem blockSqNorms_indicatorTarget [MeasurableSpace X] [BorelSpace X] [Fact IntegralPropertiesHold] (E : BlockWeightedExtension V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    (c : Configuration 𝒜 r s V) : E.blockSqNorms M ⟨c.potential, 𝒜.indicatorTarget c.matterField⟩ = E.blockSqNorms M c :=
  funext fun _ => (integralPropertiesHold M.frameGeometry).integral_congr fun _ _ hx => by simp only [indicatorTarget_of_mem hx]

theorem wordCombination_zero {B : LiftedPrincipalBundle P 𝒜} (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) :
    p.wordCombination M c 0 = 0 := by
  funext a x; simp [ThickeningChoice.wordCombination]

theorem chiralOperatorAdjoint_eq_zero_of_forall_eq_zero (e : Frame) (A : GaugePotential r s) {Ψ : RealFourSpace → V} {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace}
    (hx : x ∈ U) (h : ∀ y ∈ U, Ψ y = 0) : P.chiralOperatorAdjoint e A Ψ x = 0 := by
  have : P.chiralOperatorAdjoint e A Ψ x = P.chiralOperatorAdjoint e A (fun _ => 0) x := by
    simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply]
    congr 1
    exact firstOrderOperator_congr_eventuallyEq _ _ _ (Filter.eventually_of_mem (hU.mem_nhds hx) h)
  rw [this]
  simp [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]

end LimitOfSolutions

open LimitOfSolutions in
theorem trueSolutionsCorrespond [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] : TrueSolutionsCorrespond := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p hp hpx B'
  have hP : P.IsQuaternionicUnitary := hS.isAdmissible
  refine ⟨fun t c hc => ?_, fun z hz => ?_⟩
  · refine ⟨⟨isSmoothConfiguration_indicatorTarget hc.isSmoothConfiguration, indicatorTarget_mem_smoothSections hc.isSmoothConfiguration, fun a x hx => ?_, fun a x hx => ?_, fun j => ?_⟩,
      ?_, blockSqNorms_indicatorTarget _ _ _, ?_⟩
    · have h := hc.curvature_eq a hx
      simp only [BlockWeightedExtension.selfDualCurvatureMinusMoment] at h ⊢
      rw [blockSqNorms_indicatorTarget, indicatorTarget_of_mem hx, wordCombination_zero]
      simpa using h
    · show P.chiralOperatorAdjoint _ _ (P.chiralOperator _ _ (𝒜.indicatorTarget c.matterField a)) x = (p.wordCombination _ _ 0 a x).fst
      rw [chiralOperatorAdjoint_chiralOperator_indicatorTarget _ _ _ hx, wordCombination_zero]
      simpa using chiralOperatorAdjoint_eq_zero_of_forall_eq_zero (P := P) _ _ (isOpen_chartTarget a) hx fun y hy => hc.chiralOperator_eq_zero a y hy
    · show (0 : StandardInnerSpace p.numWords) (p.constraintIndex j) = _
      rw [blockSqNorms_indicatorTarget, hc.constraint_eq_zero]; simp
    · have h0 : 𝒜.EqOnTargets (fun a x => ⟪(StabilizedConfiguration.stabilizedSection (p := p) ⟨t, ⟨c.potential, 𝒜.indicatorTarget c.matterField⟩, 0, 0⟩ (B'.metric 𝒟.metric)).1 a x,
          (StabilizedConfiguration.stabilizedSection (p := p) ⟨t, ⟨c.potential, 𝒜.indicatorTarget c.matterField⟩, 0, 0⟩ (B'.metric 𝒟.metric)).1 a x⟫) (fun _ _ => (0 : ℝ) * 0) := by
        intro a x hx
        simp only [StabilizedConfiguration.stabilizedSection, indicatorTarget_of_mem hx, chiralOperator_indicatorTarget _ _ _ hx, hc.chiralOperator_eq_zero a x hx, inner_zero_left, mul_zero]
      simp only [StabilizedConfiguration.normSq, ThickeningChoice.spinorParameterInner]
      rw [(integralPropertiesHold _).integral_congr h0, (integralPropertiesHold _).integral_const_mul]
      simp [StabilizedConfiguration.stabilizedSection]
    · rintro ⟨h1, h2⟩
      refine ⟨fun ξ hξ hinf => h1 ξ hξ fun a x hx => ?_, fun g hg hA hΦ => h2 g hg hA fun a x hx => ?_⟩
      · have := hinf a x hx
        simpa only [QuaternionicRepresentation.infinitesimalGaugeAction, indicatorTarget_of_mem hx] using this
      · have := hΦ a hx
        simpa only [CompatibleMetric.applyGauge, indicatorTarget_of_mem hx] using this
  · have key : z.normSq (B'.metric 𝒟.metric) = (𝒟.metric z.time).l2NormSq (fun a => P.chiralOperator ((𝒟.metric z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a)) +
        ‖z.spinorParameter‖ ^ 2 + ‖z.curvatureParameter‖ ^ 2 := by
      simp only [StabilizedConfiguration.normSq, ThickeningChoice.spinorParameterInner, StabilizedConfiguration.stabilizedSection, real_inner_self_eq_norm_sq, CompatibleMetric.l2NormSq]
      rw [integral_frameGeometry_metric_eq]
      congr 2
      exact (integralPropertiesHold _).integral_congr fun a x hx => by simp only [indicatorTarget_of_mem hx]; rfl
    have hnn : 0 ≤ (𝒟.metric z.time).l2NormSq (fun a => P.chiralOperator ((𝒟.metric z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a)) :=
      (integralPropertiesHold _).integral_nonneg fun _ _ _ => by positivity
    refine ⟨key, hnn, fun hle => ?_⟩
    rw [key] at hle
    have h1 : ‖z.spinorParameter‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z.spinorParameter‖, sq_nonneg ‖z.curvatureParameter‖]
    have h2 : ‖z.curvatureParameter‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z.spinorParameter‖, sq_nonneg ‖z.curvatureParameter‖]
    have h3 : (𝒟.metric z.time).l2NormSq (fun a => P.chiralOperator ((𝒟.metric z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a)) ≤ 0 := by
      nlinarith [sq_nonneg ‖z.spinorParameter‖, sq_nonneg ‖z.curvatureParameter‖]
    have hγ : z.spinorParameter = 0 := by simpa using h1
    have hγF : z.curvatureParameter = 0 := by simpa using h2
    have hsm := (hasSmoothOperations_of_fact (B'.metric 𝒟.metric z.time) (𝒟.coupling z.time) hP).isSmoothSection_chiralOperator hz.isSmoothConfiguration.isConnection hz.isSmoothConfiguration.isSmoothSection
    have hval : B'.1.negativeActionCocycle.IsOrthogonalCocycle := (hasAssociatedBundleCocycles_of_fact (B := B'.1) B'.1.negativeActionCocycle hP).negativeActionCocycle_isOrthogonalCocycle
    have hcf := ((hasSmoothSectionCalculus (B'.metric 𝒟.metric z.time).frameGeometry B'.1.negativeActionCocycle B'.1.negativeActionCocycle).isSmooth_norm_sq hval hsm).2.1
    have hz0 := (integralPropertiesHold (𝒟.metric z.time).frameGeometry).eq_zero_of_integral_nonpos hcf (fun _ _ _ => by positivity) h3
    refine ⟨hγ, hγF, hz.isSmoothConfiguration, fun a x hx => ?_, fun a x hx => ?_, ?_⟩
    · have h := hz.curvature_eq a x hx
      rw [hγF, wordCombination_zero] at h
      simpa using h
    · have := hz0 a x hx
      simpa using this
    · funext j
      rw [← hz.curvatureParameter_eq_constraint j, hγF]; rfl

instance instFactTrueSolution [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold]
    [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] : Fact TrueSolutionsCorrespond := ⟨trueSolutionsCorrespond⟩

end MonopoleEquations
