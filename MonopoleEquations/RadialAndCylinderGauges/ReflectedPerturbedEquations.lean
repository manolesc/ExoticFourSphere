import MonopoleEquations.RadialAndCylinderGauges.ReflectedConfigurationRegularity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace WeightedConfigurationReflection
open PlanarFieldEquations

theorem warpedMetric_isSmoothPositiveOn [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : (warpedMetric τ).IsSmoothPositiveOn puncturedPlane :=
  ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 τ hτ).1

theorem warpedMetric_comp_negConj [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    (warpedMetric τ).logConformalFactor (negConj z) = (warpedMetric τ).logConformalFactor z ∧ (warpedMetric τ).firstFiberWarp (negConj z) = (warpedMetric τ).firstFiberWarp z ∧ (warpedMetric τ).secondFiberWarp (negConj z) = (warpedMetric τ).secondFiberWarp z := by
  obtain ⟨-, -, -, -, h⟩ := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 τ hτ
  obtain ⟨-, -, -, -, -, -, -, -, h1, h2, h3⟩ := h z
  exact ⟨h1, h2, h3⟩

theorem fieldPullback_negConj_equivariant [Fact ReflectionCovariance] [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {c : ℂ → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c puncturedPlane) {z : ℂ} (hz : z ∈ puncturedPlane) :
    (∀ t₀ t', fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) (fieldPullback negConj (fun _ => reflectionLift) c) z =
      equationSymmetryAction reflectionLift (fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c (negConj z))) ∧
    (∀ g, IsSmoothUnitaryGauge puncturedPlane g → planarGaugeAction (warpedMetric τ) (fun y => reflectionLift.2.2 * g (negConj y) * star reflectionLift.2.2)
      (fieldPullback negConj (fun _ => reflectionLift) c) z = fieldPullback negConj (fun _ => reflectionLift) (planarGaugeAction (warpedMetric τ) g c) z) ∧
    ∀ v : ℂ → FieldSpace, ContDiffOn ℝ ∞ v puncturedPlane → ∀ t₀ t',
      linearizedEquations (doubletCouplings t₀ t') (warpedMetric τ) (fieldPullback negConj (fun _ => reflectionLift) c) (fieldPullback negConj (fun _ => reflectionLift) v) z =
        equationSymmetryAction reflectionLift (linearizedEquations (doubletCouplings t₀ t') (warpedMetric τ) c v (negConj z)) ∧
      gaugeFixingCondition (doubletCouplings t₀ t') (warpedMetric τ) (fieldPullback negConj (fun _ => reflectionLift) c) (fieldPullback negConj (fun _ => reflectionLift) v) z =
        InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 (gaugeFixingCondition (doubletCouplings t₀ t') (warpedMetric τ) c v (negConj z)) :=
  ((Fact.out : ReflectionCovariance) (warpedMetric τ) puncturedPlane (warpedMetric_isSmoothPositiveOn hτ) (fun z hz => negConj_mem_puncturedPlane hz) (fun z _ => warpedMetric_comp_negConj hτ z) c hc).2 z hz

theorem perturbedEquations_reflectConfiguration [Fact FrameChangeActionProperties] [Fact ReflectionCovariance] [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) {z : ℂ} (hz : z ∈ puncturedPlane) (t₀ t' : ℝ) (e : ℂ → BoundedPolynomialMap) :
    perturbedEquations (doubletCouplings t₀ t') (warpedMetric τ) (reflectPolynomialMap e) (reflectConfiguration c) z = equationSymmetryAction reflectionLift (perturbedEquations (doubletCouplings t₀ t') (warpedMetric τ) e c (negConj z)) := by
  have h1 : fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) (reflectConfiguration c) z = equationSymmetryAction reflectionLift (fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c (negConj z)) :=
    (fieldPullback_negConj_equivariant hτ hc hz).1 t₀ t'
  unfold perturbedEquations
  rw [h1, map_sub]
  congr 1
  show ((e (negConj z)).conjugate reflectionLift).eval (fieldSymmetryAction reflectionLift (c (negConj z))).snd = _
  rw [eval_conjugate_reflectionLift, fieldSymmetryAction_snd, positiveAction_reflectionLift_reflectionLift]

theorem boundedWeightedSolution_reflectConfiguration [Fact FrameChangeActionProperties] [Fact ReflectionCovariance] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {t₀ t' R₁ : ℝ} {y : Fin 4 → ℝ} {e : ℂ → BoundedPolynomialMap} {c : ℂ → FieldSpace}
    (h : BoundedWeightedSolution t₀ t' τ y R₁ e c) : BoundedWeightedSolution t₀ t' τ (negLastTwoCoords y) R₁ (reflectPolynomialMap e) (reflectConfiguration c) := by
  obtain ⟨⟨hcfg, hsol⟩, hbd⟩ := h
  have hc := contDiffOn_of_weightedConfiguration hτ hcfg
  refine ⟨⟨weightedConfiguration_reflectConfiguration hτ hcfg, fun z hz => ?_⟩, fun z hz => ?_⟩
  · rw [perturbedEquations_reflectConfiguration hτ hc hz, hsol _ (negConj_mem_puncturedPlane hz), map_zero]
  · rw [reflectConfiguration_apply, fieldSymmetryAction_snd, norm_positiveAction_reflectionLift]; exact hbd _ (by rwa [norm_negConj])

def reflectionLinearIsometryEquiv [Fact FrameChangeActionProperties] : EquationSpace ≃ₗᵢ[ℝ] EquationSpace :=
  { toLinearEquiv := LinearEquiv.ofInvolutive (equationSymmetryAction reflectionLift).toLinearMap (fun w => equationSymmetryAction_reflectionLift_reflectionLift w)
    norm_map' := norm_equationSymmetryAction_reflectionLift }

theorem fderiv_eval_conjugate_reflectionLift [Fact FrameChangeActionProperties] (p : BoundedPolynomialMap) (u w : MatterSpace) :
    fderiv ℝ (p.conjugate reflectionLift).eval (bifundamentalDoubletFirstRep.positiveAction reflectionLift u) (bifundamentalDoubletFirstRep.positiveAction reflectionLift w) =
      equationSymmetryAction reflectionLift (fderiv ℝ p.eval u w) := by
  have hfun : (p.conjugate reflectionLift).eval =
      (reflectionLinearIsometryEquiv.toContinuousLinearEquiv : EquationSpace ≃L[ℝ] EquationSpace) ∘ (p.eval ∘ (matterReflectionIsometry.toContinuousLinearEquiv : MatterSpace ≃L[ℝ] MatterSpace)) :=
    funext fun x => eval_conjugate_reflectionLift p x
  rw [hfun, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
  show equationSymmetryAction reflectionLift (fderiv ℝ p.eval (bifundamentalDoubletFirstRep.positiveAction reflectionLift (bifundamentalDoubletFirstRep.positiveAction reflectionLift u)) (bifundamentalDoubletFirstRep.positiveAction reflectionLift (bifundamentalDoubletFirstRep.positiveAction reflectionLift w))) = _
  rw [positiveAction_reflectionLift_reflectionLift, positiveAction_reflectionLift_reflectionLift]

theorem perturbedLinearization_reflectConfiguration [Fact FrameChangeActionProperties] [Fact ReflectionCovariance] [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {c v : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) (hv : ContDiffOn ℝ ∞ v puncturedPlane) {z : ℂ} (hz : z ∈ puncturedPlane)
    (t₀ t' : ℝ) (e : ℂ → BoundedPolynomialMap) :
    perturbedLinearization (doubletCouplings t₀ t') (warpedMetric τ) (reflectPolynomialMap e) (reflectConfiguration c) (reflectConfiguration v) z = equationSymmetryAction reflectionLift (perturbedLinearization (doubletCouplings t₀ t') (warpedMetric τ) e c v (negConj z)) ∧
    gaugeFixingCondition (doubletCouplings t₀ t') (warpedMetric τ) (reflectConfiguration c) (reflectConfiguration v) z = InfinitesimalGaugeAlgebra.adjointAction reflectionLiftGaugePart (gaugeFixingCondition (doubletCouplings t₀ t') (warpedMetric τ) c v (negConj z)) := by
  have hl := (fieldPullback_negConj_equivariant hτ hc hz).2.2 v hv t₀ t'
  refine ⟨?_, hl.2⟩
  unfold perturbedLinearization
  rw [show linearizedEquations (doubletCouplings t₀ t') (warpedMetric τ) (reflectConfiguration c) (reflectConfiguration v) z = equationSymmetryAction reflectionLift (linearizedEquations (doubletCouplings t₀ t') (warpedMetric τ) c v (negConj z))
    from hl.1, map_sub]
  congr 1
  show fderiv ℝ ((e (negConj z)).conjugate reflectionLift).eval (fieldSymmetryAction reflectionLift (c (negConj z))).snd (fieldSymmetryAction reflectionLift (v (negConj z))).snd = _
  rw [fieldSymmetryAction_snd, fieldSymmetryAction_snd, fderiv_eval_conjugate_reflectionLift]

theorem hasTrivialWeightedKernel_reflectConfiguration [Fact FrameChangeActionProperties] [Fact ReflectionCovariance] [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {t₀ t' : ℝ} {e : ℂ → BoundedPolynomialMap} {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) (h : HasTrivialWeightedKernel t₀ t' τ e c) :
    HasTrivialWeightedKernel t₀ t' τ (reflectPolynomialMap e) (reflectConfiguration c) := by
  intro v hv hsol z hz
  have hv' := weightedVariation_reflectConfiguration hv
  have key : ∀ w ∈ puncturedPlane, perturbedLinearization (doubletCouplings t₀ t') (warpedMetric τ) e c (reflectConfiguration v) w = 0 ∧
      gaugeFixingCondition (doubletCouplings t₀ t') (warpedMetric τ) c (reflectConfiguration v) w = 0 := by
    intro w hw
    have h1 := perturbedLinearization_reflectConfiguration hτ hc hv'.contDiffOn (negConj_mem_puncturedPlane hw) t₀ t' e
    rw [reflectConfiguration_reflectConfiguration, negConj_negConj] at h1
    obtain ⟨s1, s2⟩ := hsol _ (negConj_mem_puncturedPlane hw)
    rw [h1.1] at s1
    rw [h1.2] at s2
    constructor
    · rw [← norm_eq_zero, ← norm_equationSymmetryAction_reflectionLift, s1, norm_zero]
    · rw [← norm_eq_zero, ← norm_adjointAction_reflectionLiftGaugePart, s2, norm_zero]
  have h3 := h (reflectConfiguration v) hv' key (negConj z) (negConj_mem_puncturedPlane hz)
  rw [reflectConfiguration_apply, negConj_negConj] at h3
  have h4 := congrArg (fieldSymmetryAction reflectionLift) h3
  rwa [fieldSymmetryAction_reflectionLift_reflectionLift, map_zero] at h4

end WeightedConfigurationReflection
end MonopoleEquations
