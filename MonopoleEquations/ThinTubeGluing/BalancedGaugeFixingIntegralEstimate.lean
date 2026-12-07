import MonopoleEquations.ThinTubeGluing.BalancedGaugeFixingSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.BalancedGaugeFixing
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem finiteAtlas_isAdmissible (𝒜 : FiniteAtlas X) : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜

theorem differentiableAt_of_isSmooth {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : 𝒜.LocalFamily W} (h : 𝒜.IsSmooth f) {a : Fin 𝒜.numCharts}
    {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : DifferentiableAt ℝ (f a) x :=
  ((h a).differentiableOn (by simp)).differentiableAt (((finiteAtlas_isAdmissible 𝒜).isOpen_chartTarget a).mem_nhds hx)

theorem isContinuous_balancedInner (M : CompatibleMetric B) {p v : 𝒜.LocalFamily FieldSpace} (hp : B.configCocycle.IsSmoothSection p) (hv : B.configCocycle.IsSmoothSection v) :
    𝒜.IsContinuous fun a x => balancedInner (p a x) (v a x) :=
  ((transitionCocycle_smoothSectionCalculus M.frameGeometry B.configCocycle B.configCocycle).isSmooth_inner (configCocycle_isOrthogonalCocycle B) (isSmoothSection_balancedWeight M hp) hv).1

theorem integral_gaugeCondition_add_integral_balancedInner_eq_zero (M : CompatibleMetric B) {z : Configuration 𝒜 2 2 RepresentationSpace} (hz : M.IsSmoothConfiguration z) {ξ : 𝒜.LocalFamily GaugeAlgebra} (hξ : B.adjointCocycle.IsSmoothSection ξ)
    {v : 𝒜.LocalFamily FieldSpace} (hv : B.configCocycle.IsSmoothSection v) :
    M.frameGeometry.integral (fun a x => ⟪ξ a x, invCouplingScale (balancedGaugeCondition (M.frame a) (z.toFields a) (v a) x)⟫) +
      M.frameGeometry.integral (fun a x => balancedInner (infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a) x) (v a x)) = 0 := by
  have hMA := frameGeometry_integralProperties M
  have hAd := adjointCocycle_isOrthogonalCocycle B
  have hΓ : B.adjointCocycle.IsMetricConnection M.frameGeometry (fun a => adjointConnection (z.potential a)) := (hasSmoothGaugeOperations_firstRepCouplings M).adjointConnection_isMetricConnection hz.isConnection
  have cA := ((@Fact.out HasMetricConnectionCalculus _) M.frameGeometry).2.2 B.adjointCocycle (fun a => adjointConnection (z.potential a)) B.adjointCocycle
    (fun a => adjointConnection (z.potential a)) hAd hΓ
  have hSξ := isSmoothSection_invCouplingScale M hξ
  have haF := isSmoothSection_fst M hv
  have hibp := ((@Fact.out IntegrationByPartsIdentities _) M.frameGeometry B.adjointCocycle (fun a => adjointConnection (z.potential a)) hAd hΓ).1 _ _ hSξ haF
  have c1 : 𝒜.IsContinuous (fun a x => ⟪ξ a x, invCouplingScale (balancedGaugeCondition (M.frame a) (z.toFields a) (v a) x)⟫) :=
    ((transitionCocycle_smoothSectionCalculus M.frameGeometry B.adjointCocycle B.adjointCocycle).isSmooth_inner hAd hξ (isSmoothSection_invCouplingScale M (isSmoothSection_balancedGaugeCondition M hz hv))).1
  have c2 := isContinuous_balancedInner M (isSmoothSection_infinitesimalGaugeAction M hz hξ) hv
  have c3 := ((transitionCocycle_smoothSectionCalculus M.frameGeometry B.adjointCocycle B.adjointCocycle).isSmooth_inner hAd hSξ (cA.isSmoothSection_divergence haF)).1
  have c4 := ((transitionCocycle_smoothSectionCalculus M.frameGeometry (B.adjointCocycle.cotangentTensor M.frameGeometry) (B.adjointCocycle.cotangentTensor M.frameGeometry)).isSmooth_inner
    ((transitionCocycle_smoothSectionCalculus M.frameGeometry B.adjointCocycle B.adjointCocycle).cotangentTensor_isOrthogonalCocycle hAd) (cA.isSmoothSection_covariantDeriv hSξ) haF).1
  rw [← hMA.integral_add c1 c2]
  have e : 𝒜.EqOnTargets (fun a x => ⟪ξ a x, invCouplingScale (balancedGaugeCondition (M.frame a) (z.toFields a) (v a) x)⟫ +
      balancedInner (infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a) x) (v a x)) (fun a x => (-1) *
      ((⟪invCouplingScale (ξ a x), divergence (M.frameGeometry.frame a) (adjointConnection (z.potential a)) (fun y => (v a y).fst) x⟫) +
        ⟪covariantDeriv (M.frameGeometry.frame a) (adjointConnection (z.potential a)) (fun y => invCouplingScale (ξ a y)) x, (v a x).fst⟫)) := by
    intro a x hx
    simp only
    rw [inner_balancedGaugeCondition_add_balancedInner_eq _ _ _ _ _ (differentiableAt_of_isSmooth hξ.1 hx)]
    ring_nf; rfl
  rw [hMA.integral_congr e, hMA.integral_const_mul, hMA.integral_add c3 c4, hibp]
  ring

end
end MonopoleEquations.BalancedGaugeFixing

namespace MonopoleEquations.BalancedGaugeFixing
open PlanarFieldEquations DeckPeriodicTubeSolutions
section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) : 𝒜.IsContinuous fun a x => f a x + g a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩
theorem isContinuous_const_mul (c : ℝ) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous fun a x => c * f a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx], fun a => continuousOn_const.mul (hf.2 a)⟩

theorem integral_eq_zero_of_eqOn_zero (M : CompatibleMetric B) {f : 𝒜.LocalFamily ℝ} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = 0) : M.frameGeometry.integral f = 0 := by
  have hMA := frameGeometry_integralProperties M
  rw [hMA.integral_congr (g := fun a x => 0 * f a x) (fun a x hx => by simp [h a x hx]), hMA.integral_const_mul]
  ring

theorem integral_balancedInner_eq_zero_of_gaugeCondition_eq_zero (M : CompatibleMetric B) {z : Configuration 𝒜 2 2 RepresentationSpace} (hz : M.IsSmoothConfiguration z) {ξ : 𝒜.LocalFamily GaugeAlgebra} (hξ : B.adjointCocycle.IsSmoothSection ξ)
    {v : 𝒜.LocalFamily FieldSpace} (hv : B.configCocycle.IsSmoothSection v) (h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, balancedGaugeCondition (M.frame a) (z.toFields a) (v a) x = 0) :
    M.frameGeometry.integral (fun a x => balancedInner (infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a) x) (v a x)) = 0 := by
  have h := integral_gaugeCondition_add_integral_balancedInner_eq_zero M hz hξ hv
  rw [integral_eq_zero_of_eqOn_zero M (fun a x hx => by simp [h0 a x hx])] at h
  linarith

theorem infinitesimalGaugeAction_eq_zero_of_gaugeCondition (M : CompatibleMetric B) {z : Configuration 𝒜 2 2 RepresentationSpace} (hz : M.IsSmoothConfiguration z) {ξ : 𝒜.LocalFamily GaugeAlgebra} (hξ : B.adjointCocycle.IsSmoothSection ξ)
    (h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, balancedGaugeCondition (M.frame a) (z.toFields a) (infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a)) x = 0) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a) x = 0 := by
  have hv := isSmoothSection_infinitesimalGaugeAction M hz hξ
  have h := integral_balancedInner_eq_zero_of_gaugeCondition_eq_zero M hz hξ hv h0
  have hz0 := (frameGeometry_integralProperties M).eq_zero_of_integral_nonpos (isContinuous_balancedInner M hv hv)
    (fun a x _ => le_trans (by positivity) (norm_sq_div_three_le_balancedInner_self_le_two_mul _).1) h.le
  intro a x hx
  have h1 := (norm_sq_div_three_le_balancedInner_self_le_two_mul (infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a) x)).1
  rw [hz0 a x hx] at h1
  have : ‖infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a) x‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
  simpa using this

theorem integral_sq_norm_le_six_mul_of_balancedGaugeCondition (M : CompatibleMetric B) {z : Configuration 𝒜 2 2 RepresentationSpace} (hz : M.IsSmoothConfiguration z) {v : 𝒜.LocalFamily FieldSpace} (hv : B.configCocycle.IsSmoothSection v)
    {ξ : 𝒜.LocalFamily GaugeAlgebra} (hξ : B.adjointCocycle.IsSmoothSection ξ)
    (h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, balancedGaugeCondition (M.frame a) (z.toFields a) (v a - infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a)) x = 0)
    {ξ' : 𝒜.LocalFamily GaugeAlgebra} (hξ' : B.adjointCocycle.IsSmoothSection ξ') :
    M.frameGeometry.integral (fun a x => ‖v a x - infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a) x‖ ^ 2) ≤
      6 * M.frameGeometry.integral fun a x => ‖v a x - infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ' a) x‖ ^ 2 := by
  have hMA := frameGeometry_integralProperties M
  have hX := configCocycle_isOrthogonalCocycle B
  have cc := transitionCocycle_smoothSectionCalculus M.frameGeometry B.configCocycle B.configCocycle
  set W : 𝒜.LocalFamily FieldSpace := fun a x => v a x - infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a) x with hWdef
  set D : 𝒜.LocalFamily FieldSpace := fun a x => infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a) x - infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ' a) x with hDdef
  have hW : B.configCocycle.IsSmoothSection W := cc.isSmoothSection_sub hv (isSmoothSection_infinitesimalGaugeAction M hz hξ)
  have hD : B.configCocycle.IsSmoothSection D := cc.isSmoothSection_sub (isSmoothSection_infinitesimalGaugeAction M hz hξ) (isSmoothSection_infinitesimalGaugeAction M hz hξ')
  have hWD : B.configCocycle.IsSmoothSection fun a x => W a x + D a x := cc.isSmoothSection_add hW hD
  have hW0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, balancedGaugeCondition (M.frame a) (z.toFields a) (W a) x = 0 := h0
  have o1 := integral_balancedInner_eq_zero_of_gaugeCondition_eq_zero M hz hξ hW hW0
  have o2 := integral_balancedInner_eq_zero_of_gaugeCondition_eq_zero M hz hξ' hW hW0
  have oD : M.frameGeometry.integral (fun a x => balancedInner (D a x) (W a x)) = 0 := by
    have e : 𝒜.EqOnTargets (fun a x => balancedInner (D a x) (W a x)) (fun a x =>
        balancedInner (infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a) x) (W a x) - balancedInner (infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ' a) x) (W a x)) :=
      fun a x _ => by simp only [hDdef, balancedInner, balancedWeight_sub, inner_sub_left]
    rw [hMA.integral_congr e, hMA.integral_sub (isContinuous_balancedInner M (isSmoothSection_infinitesimalGaugeAction M hz hξ) hW) (isContinuous_balancedInner M (isSmoothSection_infinitesimalGaugeAction M hz hξ') hW), o1, o2]
    ring
  have cN := (cc.isSmooth_norm_sq hX hW).2.1
  have cNWD := (cc.isSmooth_norm_sq hX hWD).2.1
  have cBW := isContinuous_balancedInner M hW hW
  have cBDW := isContinuous_balancedInner M hD hW
  have cBWD := isContinuous_balancedInner M hWD hWD
  have s1 : M.frameGeometry.integral (fun a x => ‖W a x‖ ^ 2) ≤ M.frameGeometry.integral (fun a x => 3 * balancedInner (W a x) (W a x)) :=
    hMA.integral_mono cN (isContinuous_const_mul 3 cBW) fun a x _ => by have := (norm_sq_div_three_le_balancedInner_self_le_two_mul (W a x)).1; linarith
  have s2 : M.frameGeometry.integral (fun a x => balancedInner (W a x) (W a x) + 2 * balancedInner (D a x) (W a x)) ≤
      M.frameGeometry.integral (fun a x => balancedInner (W a x + D a x) (W a x + D a x)) := by
    refine hMA.integral_mono (isContinuous_add cBW (isContinuous_const_mul 2 cBDW)) cBWD fun a x _ => ?_
    have := (norm_sq_div_three_le_balancedInner_self_le_two_mul (D a x)).1
    rw [balancedInner_add_left, balancedInner_add_right, balancedInner_add_right, balancedInner_comm (W a x) (D a x)]
    nlinarith [sq_nonneg ‖D a x‖]
  have s3 : M.frameGeometry.integral (fun a x => balancedInner (W a x + D a x) (W a x + D a x)) ≤
      M.frameGeometry.integral (fun a x => 2 * ‖W a x + D a x‖ ^ 2) :=
    hMA.integral_mono cBWD (isContinuous_const_mul 2 cNWD) fun a x _ => (norm_sq_div_three_le_balancedInner_self_le_two_mul _).2
  rw [hMA.integral_add cBW (isContinuous_const_mul 2 cBDW), hMA.integral_const_mul, oD] at s2
  rw [hMA.integral_const_mul] at s1 s3
  have e : (fun a x => ‖W a x + D a x‖ ^ 2) = fun a x => ‖v a x - infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ' a) x‖ ^ 2 := by
    funext a x; simp only [hWdef, hDdef]; congr 2; abel
  rw [e] at s3
  show M.frameGeometry.integral (fun a x => ‖W a x‖ ^ 2) ≤ _
  linarith

end
end MonopoleEquations.BalancedGaugeFixing
