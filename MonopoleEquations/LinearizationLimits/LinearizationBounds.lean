import MonopoleEquations.LinearizationLimits.L2NormInequalities
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CokernelEstimates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem scaledMomentMap_zero_left (τ : GaugeFactor r s → ℝ) (w : V) : P.scaledMomentMap τ 0 w = 0 := by
  simp [QuaternionicRepresentation.scaledMomentMap]; rfl
theorem scaledMomentMap_zero_right (τ : GaugeFactor r s → ℝ) (w : V) : P.scaledMomentMap τ w 0 = 0 := by
  simp [QuaternionicRepresentation.scaledMomentMap]; rfl
theorem chiralOperator_zero (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : P.chiralOperator e A (fun _ => 0) x = 0 := by
  simp [QuaternionicRepresentation.chiralOperator, firstOrderOperator_zero]
theorem chiralOperatorAdjoint_fun_zero (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : P.chiralOperatorAdjoint e A (fun _ => 0) x = 0 := by
  simp [QuaternionicRepresentation.chiralOperatorAdjoint, firstOrderOperator_zero]

theorem smoothSectionCalculus [h : Fact HasSmoothSectionCalculus] {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') : TransitionCocycle.SmoothSectionCalculus G κ κ' := h.out G κ κ'

theorem positiveActionCocycle_isOrthogonalCocycle [h : Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) : B.positiveActionCocycle.IsOrthogonalCocycle := (h.out (B := B) B.positiveActionCocycle hP).positiveActionCocycle_isOrthogonalCocycle
theorem negativeActionCocycle_isOrthogonalCocycle [h : Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) : B.negativeActionCocycle.IsOrthogonalCocycle := (h.out (B := B) B.positiveActionCocycle hP).negativeActionCocycle_isOrthogonalCocycle
theorem adjointCocycle_isOrthogonalCocycle [h : Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) : B.adjointCocycle.IsOrthogonalCocycle := (h.out (B := B) B.positiveActionCocycle hP).adjointCocycle_isOrthogonalCocycle
theorem selfDualCocycle_adjointCocycle_isOrthogonalCocycle [h : Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) : (B.selfDualCocycle B.adjointCocycle).IsOrthogonalCocycle :=
  (h.out (B := B) B.adjointCocycle hP).selfDualCocycle_isOrthogonalCocycle (adjointCocycle_isOrthogonalCocycle hP)

theorem eq_zero_of_l2NormSq_nonpos [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} (hv : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W}
    (hu : κ.IsSmoothSection u) (h : M.l2NormSq u ≤ 0) : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u a x = 0 := by
  intro a x hx
  have := (integralProperties M.frameGeometry).eq_zero_of_integral_nonpos ((smoothSectionCalculus M.frameGeometry κ κ).isSmooth_norm_sq hv hu).2.1 (fun _ _ _ => by positivity) h a x hx
  simpa using this

structure LinearizationBounds (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (C : ℝ) : Prop where
  l2NormSq_paramDeriv_le : ∀ u ∈ B.configCocycle.smoothSections, ∀ γ, M.l2NormSq (p.wordCombinationDeriv M z.configuration γ u) ≤ C * ‖γ‖ ^ 2 * M.l2NormSq u
  norm_sq_weightDeriv_le : ∀ u ∈ B.configCocycle.smoothSections, ‖p.extension.weightDeriv M z.configuration u‖ ^ 2 ≤ C * M.l2NormSq fun a x => (u a x).snd

theorem weightDeriv_eq_zero_of_snd_eq_zero [Fact IntegralPropertiesHold] {M : CompatibleMetric B} {p : ThickeningChoice 𝒜 r s V} {z : StabilizedConfiguration 𝒜 r s V p.numWords} {C : ℝ}
    (hL : LinearizationBounds M p z C) {u : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : u ∈ B.configCocycle.smoothSections)
    (h0 : ∀ a x, (u a x).snd = 0) : p.extension.weightDeriv M z.configuration u = 0 := by
  have h1 := hL.norm_sq_weightDeriv_le u hu
  have e : (fun a x => (u a x).snd) = (0 : 𝒜.LocalFamily V) := by funext a x; exact h0 a x
  rw [e, l2NormSq_zero, mul_zero] at h1
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg (p.extension.weightDeriv M z.configuration u)])

theorem wordCombinationDeriv_zero [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact DeformationOperatorGlobalProperties] [Fact LinearizationMapsSections] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary)
    {M : CompatibleMetric B} {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (hx : p.extension.IsAdmissible P) {z : StabilizedConfiguration 𝒜 r s V p.numWords}
    (hc : M.IsSmoothConfigurationSection z.configuration) (τ : GaugeFactor r s → ℝ) {C : ℝ} (hL : LinearizationBounds M p z C) (γ : StandardInnerSpace p.numWords) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, p.wordCombinationDeriv M z.configuration γ 0 a x = 0 := by
  have hD := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  have h0 : (0 : 𝒜.LocalFamily (ConfigurationFibre r s V)) ∈ B.configCocycle.smoothSections := Submodule.zero_mem _
  have hLS := ((Fact.out : LinearizationMapsSections) r s V X P 𝒜 B M hP p z τ hp hx hc).2 0 h0 0 (Submodule.zero_mem _)
  refine eq_zero_of_l2NormSq_nonpos M hD.1 (hLS.2.2.1 γ).1 ?_
  have := hL.l2NormSq_paramDeriv_le 0 h0 γ
  rwa [l2NormSq_zero, mul_zero] at this

end CokernelEstimates
end MonopoleEquations
