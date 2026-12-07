import MonopoleEquations.ProductDecompositionDegree.LinearizationQuadraticTermSplitting
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeFixingSplitting
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem gaugeFixing_toCompletedLevel [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact ContinuousExtensionProperties] {r s : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜}
    (𝒟 : DeformationPath B) (𝒮 : B.ScaledSystem) (hgeo : 𝒟.IsGeometric 𝒮) (J : Set ℝ) (G : Type) [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) G) (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2))
    (hreal : 𝒮.IsLevelCompletion 7 J 𝒢 val) (t : ℝ) (u v : B.configCocycle.smoothSections) :
    𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (7 + 1) u) (𝒮.configScale.toCompletedLevel (7 + 1) v) = 𝒮.infinitesimalScale.toCompletedLevel 7 (𝒮.sliceOperator t u v) := by
  have hV : 𝒮.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 𝒮 hgeo
  have h := ((Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hreal).2.2.2.2 t u
  rw [h.2.2.2.2.2.2]
  exact ((Fact.out : ContinuousExtensionProperties) _ 𝒮.configScale _ 𝒮.infinitesimalScale (7 + 1) 7).2.2.2.2.2.2.2.1 _ h.2.2.2.1 v

variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {S : CoupledTheoryData r s s₁ V V₁ W 𝒜}

section
theorem eq_of_separately_continuous_of_eqOn_dense {E F : Type} [TopologicalSpace E] [TopologicalSpace F] [T2Space F] {Dn : Set E}
    (hDn : Dense Dn) (f g : E → E → F) (hf1 : ∀ z, Continuous (f z)) (hg1 : ∀ z, Continuous (g z))
    (hf2 : ∀ v, Continuous fun z => f z v) (hg2 : ∀ v, Continuous fun z => g z v)
    (h : ∀ z ∈ Dn, ∀ v ∈ Dn, f z v = g z v) (z v : E) : f z v = g z v := by
  have h2 : ∀ z ∈ Dn, f z = g z := fun z hz =>
    Continuous.ext_on hDn (hf1 z) (hg1 z) fun v hv => h z hz v hv
  exact congrFun (Continuous.ext_on hDn (hf2 v) (hg2 v) fun z hz => congrFun (h2 z hz) v) z
variable {X1 X2 X3 Y1 Y2 L0 XX : Type} [NormedAddCommGroup X1] [NormedSpace ℝ X1]
  [NormedAddCommGroup X2] [NormedSpace ℝ X2] [NormedAddCommGroup X3] [NormedSpace ℝ X3]
  [NormedAddCommGroup Y1] [NormedSpace ℝ Y1] [NormedAddCommGroup Y2] [NormedSpace ℝ Y2]
  [NormedAddCommGroup L0] [NormedSpace ℝ L0] [NormedAddCommGroup XX] [NormedSpace ℝ XX]
theorem continuous_blockLinearMap (L1 : X1 →L[ℝ] Y1) (L2 : X3 →L[ℝ] Y1) (L3 : X2 →L[ℝ] Y2) (L4 : X3 →L[ℝ] Y2) :
    Continuous fun v : X1 × X2 × X3 => (L1 v.1 + L2 v.2.2, L3 v.2.1 + L4 v.2.2) := by
  fun_prop
theorem continuous_bilinear_apply_pair (P : X1 →L[ℝ] Y1) (E : X1 →L[ℝ] X1 →L[ℝ] Y1) (B2 : X3 →L[ℝ] X3 →L[ℝ] Y1)
    (c : Y2) (M : X3 →L[ℝ] X3 →L[ℝ] Y2) (w1 : X1) (w3 : X3) :
    Continuous fun z : X1 × X2 × X3 => ((P + E z.1) w1 + B2 z.2.2 w3, c + M z.2.2 w3) := by
  fun_prop
theorem continuous_comp_add_bilinear_apply (c : L0 →L[ℝ] Y1) (P : XX →L[ℝ] L0) (E : XX →L[ℝ] XX →L[ℝ] L0) (a : X1 →L[ℝ] XX) (w : XX) :
    Continuous fun z => c ((P + E (a z)) w) := by
  fun_prop
end

theorem sys_gaugeFixing_eq_symm (Y : S.CompletedSpaceSplitting) (t : ℝ) (z v) :
    Y.productGaugeSystem.gaugeFixing t z v = Y.infinitesimalEquivLower (S.realization.gaugeSystem.gaugeFixing t (Y.configEquiv.symm z) (Y.configEquiv.symm v)) := rfl

theorem restrict_gaugeFixing_eq_reduced_add_moment [Fact PassiveBlockFibreAlgebra] (hS : S.IsAdmissible) (Z V' : S.bundle.configCocycle.smoothSections) (Z₁ V₁' : S.reducedBundle.configCocycle.smoothSections) (Zs Vs : S.passiveBundle.positiveActionCocycle.smoothSections)
    (c1 w12 : S.reducedBundle.adjointCocycle.smoothSections)
    (hZ₁ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Z₁.1 a x = orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.restrict S.factorMap)) S.reducedProjection (Z.1 a x))
    (hV₁ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, V₁'.1 a x = orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.restrict S.factorMap)) S.reducedProjection (V'.1 a x))
    (hZs : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Zs.1 a x = S.passiveProjection (Z.1 a x).snd)
    (hVs : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Vs.1 a x = S.passiveProjection (V'.1 a x).snd)
    (hc1 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, c1.1 a x = InfinitesimalGaugeAlgebra.restrict S.factorMap ((S.realization.scaledSystem.sliceOperator S.time Z V').1 a x))
    (hw12 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, w12.1 a x = -InfinitesimalGaugeAlgebra.restrict S.factorMap (S.passiveRep.infinitesimalActionDual (Zs.1 a x) (Vs.1 a x))) :
    c1 = S.reducedRealization.scaledSystem.sliceOperator S.reducedTime Z₁ V₁' + w12 := by
  have hp := (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W S.jointRepresentation S.reducedRep S.factorMap S.reducedInclusion S.reducedProjection S.passiveRep S.passiveInclusion S.passiveProjection S.circleFactor hS.isSplitWithCircleFactor
  refine smoothSections_ext _ _ fun a x hx => ?_
  change c1.1 a x = (S.reducedRealization.scaledSystem.sliceBaseOperator S.reducedTime V₁').1 a x + (S.reducedRealization.scaledSystem.sliceCorrection Z₁ V₁').1 a x + w12.1 a x
  have hδ : (S.realization.scaledSystem.sliceOperator S.time Z V').1 a x = (S.realization.scaledSystem.sliceBaseOperator S.time V').1 a x + (S.realization.scaledSystem.sliceCorrection Z V').1 a x := rfl
  rw [hc1 a x hx, hw12 a x hx, hZs a x hx, hVs a x hx, hδ, map_add,
    restrict_linearization_eq_reduced hS (fun ξ η => (hp.2.2.2.2.2.2.2.2.1 ξ η).1) V' V₁' hV₁ a x hx,
    restrict_quadraticTerm_eq_reduced_add_moment (fun ξ η => (hp.2.2.2.2.2.2.2.2.1 ξ η).1) (fun v w => (hp.2.2.2.2.2.2.2.2.2.2.1 v w).1)
      (fun ξ => (hp.1 ξ).1) Z V' Z₁ V₁' hZ₁ hV₁ a x hx]
  abel

theorem coComponent_gaugeFixing_eq_divergence_add_moment [Fact PassiveBlockFibreAlgebra] (hS : S.IsAdmissible) (Z V' : S.bundle.configCocycle.smoothSections) (Vb : S.oneFormCocycle.smoothSections) (Zs Vs : S.passiveBundle.positiveActionCocycle.smoothSections)
    (c2 wS wm : (TransitionCocycle.trivial 𝒜 ℝ).smoothSections)
    (hVb : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Vb.1 a x = oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor) (V'.1 a x).fst)
    (hZs : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Zs.1 a x = S.passiveProjection (Z.1 a x).snd)
    (hVs : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Vs.1 a x = S.passiveProjection (V'.1 a x).snd)
    (hc2 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, c2.1 a x = InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor ((S.realization.scaledSystem.sliceOperator S.time Z V').1 a x))
    (hwS : ∀ a, ∀ x ∈ 𝒜.chartTarget a, wS.1 a x = (codiffSelfDualOperator (S.metric.frame a) (0 : Connection ℝ) (Vb.1 a) x).fst)
    (hwm : ∀ a, ∀ x ∈ 𝒜.chartTarget a, wm.1 a x = -InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor (S.passiveRep.infinitesimalActionDual (Zs.1 a x) (Vs.1 a x))) :
    c2 = wS + wm := by
  have hp := (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W S.jointRepresentation S.reducedRep S.factorMap S.reducedInclusion S.reducedProjection S.passiveRep S.passiveInclusion S.passiveProjection S.circleFactor hS.isSplitWithCircleFactor
  refine smoothSections_ext _ _ fun a x hx => ?_
  change c2.1 a x = wS.1 a x + wm.1 a x
  have hδ : (S.realization.scaledSystem.sliceOperator S.time Z V').1 a x = (S.realization.scaledSystem.sliceBaseOperator S.time V').1 a x + (S.realization.scaledSystem.sliceCorrection Z V').1 a x := rfl
  rw [hc2 a x hx, hwS a x hx, hwm a x hx, hZs a x hx, hVs a x hx, hδ, map_add,
    coComponent_linearization_eq_divergence (fun ξ η => (hp.2.2.2.2.2.2.2.2.1 ξ η).2) V' Vb hVb a x hx,
    coComponent_quadraticTerm_eq_neg_moment (fun ξ η => (hp.2.2.2.2.2.2.2.2.1 ξ η).2) (fun v w => (hp.2.2.2.2.2.2.2.2.2.2.1 v w).1)
      (fun ξ => (hp.1 ξ).2.1) Z V' a x hx]

set_option maxHeartbeats 1600000 in
theorem fst_splitting_gaugeFixing_toCompletedLevel [Fact PassiveBlockFibreAlgebra] (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible) {D : Y.ComponentData} (hD : Y.IsCompatibleData D)
    (Z V' : S.bundle.configCocycle.smoothSections) (Z₁ V₁' : S.reducedBundle.configCocycle.smoothSections) (Zs Vs : S.passiveBundle.positiveActionCocycle.smoothSections)
    (hZ₁ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Z₁.1 a x = orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.restrict S.factorMap)) S.reducedProjection (Z.1 a x))
    (hV₁ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, V₁'.1 a x = orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.restrict S.factorMap)) S.reducedProjection (V'.1 a x))
    (hZs : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Zs.1 a x = S.passiveProjection (Z.1 a x).snd)
    (hVs : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Vs.1 a x = S.passiveProjection (V'.1 a x).snd) :
    (Y.infinitesimalEquivLower (S.infinitesimalScale.toCompletedLevel 7 (S.realization.scaledSystem.sliceOperator S.time Z V'))).1 =
      S.subInfinitesimalScale.toCompletedLevel 7 (S.reducedRealization.scaledSystem.sliceOperator S.reducedTime Z₁ V₁') + D.spinorPairingGauge (Y.passivePositiveScale.toCompletedLevel (7 + 1) Zs) (Y.passivePositiveScale.toCompletedLevel (7 + 1) Vs) := by
  obtain ⟨c1, hc1⟩ := hY.infinitesimalEquivLower_subsystem_extends (S.realization.scaledSystem.sliceOperator S.time Z V')
  obtain ⟨w12, hw12⟩ := hD.isLinearData.neg_restrict_momentMap_isPointwiseBilinear Zs Vs
  have e1 : (Y.infinitesimalEquivLower (S.infinitesimalScale.toCompletedLevel 7 (S.realization.scaledSystem.sliceOperator S.time Z V'))).1 = S.subInfinitesimalScale.toCompletedLevel 7 c1 := hc1.2
  have e2 : D.spinorPairingGauge (Y.passivePositiveScale.toCompletedLevel (7 + 1) Zs) (Y.passivePositiveScale.toCompletedLevel (7 + 1) Vs) = S.subInfinitesimalScale.toCompletedLevel 7 w12 := hw12.2
  rw [e1, e2, ← map_add, restrict_gaugeFixing_eq_reduced_add_moment hS Z V' Z₁ V₁' Zs Vs c1 w12 hZ₁ hV₁ hZs hVs (fun a x hx => hc1.1 a hx)
    (fun a x hx => hw12.1 a x hx)]

set_option maxHeartbeats 1600000 in
theorem snd_splitting_gaugeFixing_toCompletedLevel [Fact PassiveBlockFibreAlgebra] (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible) {D : Y.ComponentData} (hD : Y.IsCompatibleData D)
    (Z V' : S.bundle.configCocycle.smoothSections) (Vb : S.oneFormCocycle.smoothSections) (Zs Vs : S.passiveBundle.positiveActionCocycle.smoothSections)
    (hVb : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Vb.1 a x = oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor) (V'.1 a x).fst)
    (hZs : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Zs.1 a x = S.passiveProjection (Z.1 a x).snd)
    (hVs : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Vs.1 a x = S.passiveProjection (V'.1 a x).snd) :
    (Y.infinitesimalEquivLower (S.infinitesimalScale.toCompletedLevel 7 (S.realization.scaledSystem.sliceOperator S.time Z V'))).2 =
      D.codifferential (Y.oneFormScale.toCompletedLevel (7 + 1) Vb) + D.spinorPairingForm (Y.passivePositiveScale.toCompletedLevel (7 + 1) Zs) (Y.passivePositiveScale.toCompletedLevel (7 + 1) Vs) := by
  obtain ⟨c2, hc2⟩ := hY.infinitesimalEquivLower_function_extends (S.realization.scaledSystem.sliceOperator S.time Z V')
  obtain ⟨wS, hwS⟩ := hD.isLinearData.codiff_isLocal Vb
  obtain ⟨wm, hwm⟩ := hD.isLinearData.neg_complement_momentMap_isPointwiseBilinear Zs Vs
  have e1 : (Y.infinitesimalEquivLower (S.infinitesimalScale.toCompletedLevel 7 (S.realization.scaledSystem.sliceOperator S.time Z V'))).2 = Y.functionScale.toCompletedLevel 7 c2 := hc2.2
  have e2 : D.codifferential (Y.oneFormScale.toCompletedLevel (7 + 1) Vb) = Y.functionScale.toCompletedLevel 7 wS := hwS.2
  have e3 : D.spinorPairingForm (Y.passivePositiveScale.toCompletedLevel (7 + 1) Zs) (Y.passivePositiveScale.toCompletedLevel (7 + 1) Vs) = Y.functionScale.toCompletedLevel 7 wm := hwm.2
  rw [e1, e2, e3, ← map_add, coComponent_gaugeFixing_eq_divergence_add_moment hS Z V' Vb Zs Vs c2 wS wm hVb hZs hVs (fun a x hx => hc2.1 a hx)
    (fun a x hx => hwS.1 a hx) (fun a x hx => hwm.1 a x hx)]

theorem sys_gaugeFixing_splitting_apply (Y : S.CompletedSpaceSplitting) (t : ℝ) (w w' : S.configScale.CompletedLevel (7 + 1)) :
    Y.productGaugeSystem.gaugeFixing t (Y.configEquiv w) (Y.configEquiv w') = Y.infinitesimalEquivLower (S.realization.gaugeSystem.gaugeFixing t w w') :=
  (sys_gaugeFixing_eq_symm Y t (Y.configEquiv w) (Y.configEquiv w')).trans (congrArg Y.infinitesimalEquivLower (congrArg₂ (fun x y => S.realization.gaugeSystem.gaugeFixing t x y) (Y.configEquiv.symm_apply_apply w) (Y.configEquiv.symm_apply_apply w')))

set_option maxHeartbeats 1600000 in
theorem sys_gaugeFixing_splitting_toCompletedLevel [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact ContinuousExtensionProperties] [Fact PassiveBlockFibreAlgebra] (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting}
    (hY : Y.IsCompatible) {D : Y.ComponentData} (hD : Y.IsCompatibleData D) (Z V' : S.bundle.configCocycle.smoothSections) :
    Y.productGaugeSystem.gaugeFixing S.time (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) Z)) (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) V')) =
      ((S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).gaugeFixing S.reducedTime (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) Z)).1 (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) V')).1 +
        D.spinorPairingGauge (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) Z)).2.2 (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) V')).2.2,
        D.codifferential (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) V')).2.1 +
        D.spinorPairingForm (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) Z)).2.2 (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) V')).2.2) := by
  obtain ⟨Z₁, hZ₁⟩ := hY.configEquiv_subsystem_extends Z
  obtain ⟨V₁', hV₁⟩ := hY.configEquiv_subsystem_extends V'
  obtain ⟨Vb, hVb⟩ := hY.configEquiv_oneForm_extends V'
  obtain ⟨Zs, hZs⟩ := hY.configEquiv_passive_extends Z
  obtain ⟨Vs, hVs⟩ := hY.configEquiv_passive_extends V'
  refine (sys_gaugeFixing_splitting_apply Y S.time _ _).trans ((congrArg Y.infinitesimalEquivLower
    (gaugeFixing_toCompletedLevel hS.isSplitWithCircleFactor.isQuaternionicUnitary.1 S.path S.realization.scaledSystem S.realization.isGeometric S.timeSet S.realization.gaugeGroup S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion S.time Z V')).trans ?_)
  have hA := (gaugeFixing_toCompletedLevel hS.isSplitWithCircleFactor.isQuaternionicUnitary.2.1 S.reducedPath S.reducedRealization.scaledSystem S.reducedRealization.isGeometric S.reducedTimeSet S.reducedRealization.gaugeGroup S.reducedRealization.gaugeSystem S.reducedRealization.gaugeGroupValue S.reducedRealization.isLevelCompletion
    S.reducedTime Z₁ V₁').symm.trans (congrArg₂ (fun x y => S.reducedRealization.gaugeSystem.gaugeFixing S.reducedTime x y) hZ₁.2.symm hV₁.2.symm)
  refine Prod.ext ((fst_splitting_gaugeFixing_toCompletedLevel hS hY hD Z V' Z₁ V₁' Zs Vs (fun a x hx => hZ₁.1 a hx) (fun a x hx => hV₁.1 a hx)
    (fun a x hx => hZs.1 a hx) (fun a x hx => hVs.1 a hx)).trans
    (congrArg₂ (· + ·) hA (congrArg₂ (fun x y => D.spinorPairingGauge x y) hZs.2.symm hVs.2.symm))) ?_
  exact (snd_splitting_gaugeFixing_toCompletedLevel hS hY hD Z V' Vb Zs Vs (fun a x hx => hVb.1 a hx) (fun a x hx => hZs.1 a hx)
    (fun a x hx => hVs.1 a hx)).trans
    (congrArg₂ (· + ·) (congrArg (fun x => D.codifferential x) hVb.2.symm)
      (congrArg₂ (fun x y => D.spinorPairingForm x y) hZs.2.symm hVs.2.symm))

set_option maxHeartbeats 1600000 in
theorem sys_gaugeFixing_eq_of_splitting_eq [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact ContinuousExtensionProperties] [Fact PassiveBlockFibreAlgebra] (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting}
    (hY : Y.IsCompatible) {D : Y.ComponentData} (hD : Y.IsCompatibleData D) (Z V' : S.bundle.configCocycle.smoothSections) (z v)
    (hz : Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) Z) = z) (hv : Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) V') = v) :
    Y.productGaugeSystem.gaugeFixing S.time z v = ((S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).gaugeFixing S.reducedTime z.1 v.1 + D.spinorPairingGauge z.2.2 v.2.2, D.codifferential v.2.1 + D.spinorPairingForm z.2.2 v.2.2) := by
  subst hz hv
  exact sys_gaugeFixing_splitting_toCompletedLevel hS hY hD Z V'

set_option maxHeartbeats 1600000 in
theorem sys_gaugeFixing_eq_componentData [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact ContinuousExtensionProperties] [Fact PassiveBlockFibreAlgebra] (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting}
    (hY : Y.IsCompatible) {D : Y.ComponentData} (hD : Y.IsCompatibleData D) (z v : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1)) :
    Y.productGaugeSystem.gaugeFixing S.time z v = ((S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).gaugeFixing S.reducedTime z.1 v.1 + D.spinorPairingGauge z.2.2 v.2.2, D.codifferential v.2.1 + D.spinorPairingForm z.2.2 v.2.2) := by
  have hE := (Fact.out : ContinuousExtensionProperties)
  have d1 : DenseRange (S.subConfigScale.toCompletedLevel (7 + 1)) := (hE _ S.subConfigScale _ S.subConfigScale (7 + 1) (7 + 1)).2.2.1
  have d2 : DenseRange (Y.oneFormScale.toCompletedLevel (7 + 1)) := (hE _ Y.oneFormScale _ Y.oneFormScale (7 + 1) (7 + 1)).2.2.1
  have d3 : DenseRange (Y.passivePositiveScale.toCompletedLevel (7 + 1)) := (hE _ Y.passivePositiveScale _ Y.passivePositiveScale (7 + 1) (7 + 1)).2.2.1
  refine eq_of_separately_continuous_of_eqOn_dense (d1.prodMap (d2.prodMap d3)) (fun z v => Y.productGaugeSystem.gaugeFixing S.time z v)
    (fun z v => ((S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).gaugeFixing S.reducedTime z.1 v.1 + D.spinorPairingGauge z.2.2 v.2.2, D.codifferential v.2.1 + D.spinorPairingForm z.2.2 v.2.2))
    (fun z => (Y.productGaugeSystem.gaugeFixing S.time z).continuous)
    (fun z => continuous_blockLinearMap ((S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).gaugeFixing S.reducedTime z.1) (D.spinorPairingGauge z.2.2) D.codifferential (D.spinorPairingForm z.2.2)) ?_ ?_ ?_ z v
  · intro v
    exact (continuous_comp_add_bilinear_apply (Y.infinitesimalEquivLower : S.infinitesimalScale.CompletedLevel 7 →L[ℝ] _) _ _ (Y.configEquiv.symm : _ →L[ℝ] S.configScale.CompletedLevel (7 + 1)) (Y.configEquiv.symm v)).congr
      fun z => (congrArg (fun T => Y.infinitesimalEquivLower (T (Y.configEquiv.symm v))) (S.realization.isLevelCompletion.gaugeFixing_eq S.time (Y.configEquiv.symm z))).symm
  · intro v
    exact (continuous_bilinear_apply_pair _ _ D.spinorPairingGauge (D.codifferential v.2.1) D.spinorPairingForm v.1 v.2.2).congr fun z =>
      (congrArg (fun T => (T v.1 + D.spinorPairingGauge z.2.2 v.2.2, D.codifferential v.2.1 + D.spinorPairingForm z.2.2 v.2.2))
        (S.reducedRealization.isLevelCompletion.gaugeFixing_eq S.reducedTime z.1)).symm
  · rintro _ ⟨⟨u1, u2, u3⟩, rfl⟩ _ ⟨⟨w1, w2, w3⟩, rfl⟩
    obtain ⟨Z, hZ⟩ := hY.configSplitting_surjective_on_smooth u1 u2 u3
    obtain ⟨V', hV⟩ := hY.configSplitting_surjective_on_smooth w1 w2 w3
    exact sys_gaugeFixing_eq_of_splitting_eq hS hY hD Z V' _ _ hZ hV

end GaugeFixingSplitting

theorem gaugeFixing_decomposition [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact ContinuousExtensionProperties] [Fact PassiveBlockFibreAlgebra] : ForallDifferenceCondition := by
  intro X _ _ _ _ _ _ _ 𝒜 _ r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS Y hY D hD z v
  exact GaugeFixingSplitting.sys_gaugeFixing_eq_componentData hS hY hD z v

instance instFactForallDifferenceCondition [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid]
    [Fact ContinuousExtensionProperties] [Fact PassiveBlockFibreAlgebra] : Fact ForallDifferenceCondition := ⟨gaugeFixing_decomposition⟩
end MonopoleEquations
