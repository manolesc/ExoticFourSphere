import MonopoleEquations.RoundFourSphere.FlatConnectionGaugeTrivialization
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.ConnectionsAndCurvature.ConstantCurvatureModels
import MonopoleEquations.ConnectionsAndCurvature.TransitionFieldEquations
import MonopoleEquations.ConnectionsAndCurvature.TransitionComposition
import MonopoleEquations.ConnectionsAndCurvature.GaugeConnectionIdentities
import MonopoleEquations.ConnectionsAndCurvature.ChiralOperatorSquareIdentity
import MonopoleEquations.BubblingCompactness.GaugeCovariance
import MonopoleEquations.BubblingCompactness.FieldStrengthPullbackNaturality
import MonopoleEquations.BubblingCompactness.InversionPullbackConformality
import MonopoleEquations.BubblingCompactness.DecayingSubharmonicSectionVanishing
import MonopoleEquations.BubblingCompactness.WeightedSectionCalculus
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FlatConnectionTriviality
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local instance instStarModuleRealQuaternionAlgebra : StarModule ℝ ℍ := ⟨fun c a => by ext <;> simp⟩

theorem chiralOperatorAdjoint_zero (P : QuaternionicRepresentation r s V) (A : GaugePotential r s) (x : RealFourSpace) : P.chiralOperatorAdjoint Frame.flat A (fun _ => 0) x = 0 := by
  simp [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]

theorem chiralOperator_zero (P : QuaternionicRepresentation r s V) (A : GaugePotential r s) (x : RealFourSpace) : P.chiralOperator Frame.flat A (fun _ => 0) x = 0 := by
  simp [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]

theorem isTransition_quaternionNegInv_clutchingTransition [Fact ConstantCurvatureModels] {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsClutchingMap g) :
    IsTransition Frame.stereographicSphere {0}ᶜ Frame.stereographicSphere univ quaternionNegInv (clutchingTransition g) :=
  (Fact.out : ConstantCurvatureModels).isTransition_inversion hg.1 hg.2

theorem contDiffOn_negativeAction_star_clutchingTransition [Fact ConstantCurvatureModels] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (hg : IsClutchingMap g) : ContDiffOn ℝ ∞ (fun y => P.negativeAction (star (clutchingTransition g y))) {0}ᶜ := by
  have hk : ContDiffOn ℝ ∞ (fun y => star (clutchingTransition g y)) {0}ᶜ :=
    (starL' ℝ : SpinGaugeMonoid r s ≃L[ℝ] SpinGaugeMonoid r s).contDiff.comp_contDiffOn (isTransition_quaternionNegInv_clutchingTransition hg).contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun y => P.quaternionMul (star (clutchingTransition g y)).2.1) {0}ᶜ :=
    P.quaternionMul.contDiff.comp_contDiffOn ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hk)
  have h2 : ContDiffOn ℝ ∞ (fun y => P.groupAction (star (clutchingTransition g y)).2.2) {0}ᶜ :=
    hP.contDiff_groupAction.comp_contDiffOn ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hk)
  exact h1.mul h2

theorem eq_zero_of_continuous_of_forall_ne_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : RealFourSpace → W}
    (hf : Continuous f) (hz : ∀ y, y ≠ 0 → f y = 0) : f = 0 := by
  funext y
  by_cases hy : y = 0
  · subst hy
    have h1 : Tendsto f (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hz y hy).symm)
    exact tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h1
  · exact hz y hy

theorem eq_zero_of_chiralOperatorAdjoint_eq_zero_of_flat [Fact ConstantCurvatureModels] [Fact FieldEquationTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact GaugeConnectionIdentities] [Fact SpinorSecondOrderCurvatureIdentities]
    [Fact DecayingSubharmonicSectionVanishes] [Fact WeightedSectionCalculus] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary)
    {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) (hF : ∀ y, fieldStrength Frame.flat v.potential y = 0) (ψ : RealFourSpace → V) (hψ : v.IsNegativeSpinorSection P 3 ψ)
    (hD : ∀ y, P.chiralOperatorAdjoint Frame.flat v.potential ψ y = 0) : ψ = 0 := by
  obtain ⟨ψ1, h⟩ := hψ
  have hf := Frame.isSmoothOn_flat (U := univ) isOpen_univ
  have hT := isTransition_quaternionNegInv_clutchingTransition hv.isClutchingMap
  have hlap : ∀ y, divCovariantDeriv Frame.flat (P.negativeSpinorConnection Frame.flat v.potential) ψ y = 0 := by
    intro y
    have hW := (Fact.out : SpinorSecondOrderCurvatureIdentities).chiralOperator_comp_adjoint_eq hP hf (contDiffOn_univ.2 hv.contDiff_potential) (contDiffOn_univ.2 h.contDiff) y
      (mem_univ y)
    have h0 : P.chiralOperatorAdjoint Frame.flat v.potential ψ = fun _ => 0 := funext hD
    have hs : Frame.flat.scalarCurvature y = 0 := by
      have := ((Fact.out : ConstantCurvatureModels).curvatures_of_hasConstSectionalCurvature (Fact.out : ConstantCurvatureModels).flat_hasConstSectionalCurvature_zero y (mem_univ y)).1
      simpa using this
    have hm : antiSelfDualFieldStrength Frame.flat v.potential y = 0 := by simp [antiSelfDualFieldStrength, hF y]
    rw [h0, chiralOperator_zero, hs, hm] at hW
    have hW' := hW.symm
    simpa [QuaternionicRepresentation.imQuaternionTensorAction] using hW'
  have hρ : ∀ y, y ≠ 0 → (∀ w, ‖P.negativeAction (clutchingTransition v.clutchingMap y) w‖ = ‖w‖) ∧
      ∀ w, P.negativeAction (clutchingTransition v.clutchingMap y) (P.negativeAction (star (clutchingTransition v.clutchingMap y)) w) = w := by
    intro y hy
    have hu := hT.mem_unitary y hy
    refine ⟨((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hP hu).2.1, fun w => ?_⟩
    have hm := (Fact.out : TransitionGroupoidLaws).action_mul hP
    rw [← ContinuousLinearMap.mul_apply, ← (hm.2.2 _ _).2, Unitary.mul_star_self_of_mem hu, hm.2.1]
    rfl
  obtain ⟨C, hC⟩ := (((Fact.out : WeightedSectionCalculus) V (fun y => P.negativeAction (clutchingTransition v.clutchingMap y))
    (fun y => P.negativeAction (star (clutchingTransition v.clutchingMap y))) 3 (contDiffOn_negativeAction_star_clutchingTransition hP hv.isClutchingMap) hρ).1 ψ ψ1 h).1
  have hlim : Tendsto ψ (cocompact RealFourSpace) (𝓝 0) := by
    have h0 : Tendsto (fun y : RealFourSpace => (1 + ‖y‖ ^ 2)⁻¹) (cocompact RealFourSpace) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop))
    have h1 : Tendsto (fun y : RealFourSpace => C * (1 + ‖y‖ ^ 2)⁻¹ ^ 3) (cocompact RealFourSpace) (𝓝 0) := by
      simpa using (h0.pow 3).const_mul C
    have h2 : Tendsto (fun y => ‖ψ y‖ ^ 2) (cocompact RealFourSpace) (𝓝 0) :=
      squeeze_zero (fun y => by positivity) hC h1
    have h3 : Tendsto (fun y => ‖ψ y‖) (cocompact RealFourSpace) (𝓝 0) := by
      have := h2.sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    exact tendsto_zero_iff_norm_tendsto_zero.2 h3
  have hbd : ∃ C, ∀ y, y ≠ 0 → ‖y‖ < 1 → ‖ψ y‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : RealFourSpace) 1).exists_bound_of_continuousOn
      h.contDiff.continuous.continuousOn
    exact ⟨C, fun y _ hy => hC y (mem_closedBall_zero_iff.2 hy.le)⟩
  have hz := (Fact.out : DecayingSubharmonicSectionVanishes) V (P.negativeSpinorConnection Frame.flat v.potential) ψ
    (((Fact.out : GaugeConnectionIdentities).connections_isMetricOn hP hf (contDiffOn_univ.2 hv.contDiff_potential)).2.2.mono (subset_univ _))
    h.contDiff.contDiffOn (fun y _ => by rw [hlap y, inner_zero_left]) hbd hlim
  exact eq_zero_of_continuous_of_forall_ne_zero h.contDiff.continuous hz

theorem chiralAdjointL2Kernel_eq_zero_of_flat [Fact ChiralAdjointL2KernelEqKernel] [Fact ConstantCurvatureModels] [Fact FieldEquationTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact GaugeConnectionIdentities]
    [Fact SpinorSecondOrderCurvatureIdentities] [Fact DecayingSubharmonicSectionVanishes] [Fact WeightedSectionCalculus] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
    (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary) {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) (hF : ∀ y, fieldStrength Frame.flat v.potential y = 0) :
    v.chiralAdjointL2Kernel P = {0} := by
  ext ψ
  simp only [mem_singleton_iff]
  constructor
  · intro hψ
    have hZ : ψ ∈ v.chiralAdjointKernel P := by rw [← (Fact.out : ChiralAdjointL2KernelEqKernel) r s V P τ hP v hv]; exact hψ
    exact eq_zero_of_chiralOperatorAdjoint_eq_zero_of_flat hP hv hF ψ hZ.1 hZ.2
  · rintro rfl
    refine ⟨contDiff_const, fun y => chiralOperatorAdjoint_zero P v.potential y, ?_⟩
    simp

end FlatConnectionTriviality

theorem zeroEnergyConnectionTrivial_holds [Fact EnergyDensityProperties] [Fact RadialGaugeExistsUnique] [Fact ChiralAdjointL2KernelEqKernel] [Fact CotangentAdjointRepresentationProperties] : ZeroEnergyConnectionTrivial := by
  intro r s V _ _ _ P τ hP v hv hm
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, h11, -, -⟩ := (Fact.out : EnergyDensityProperties) r s V P τ hP v hv
  have h0F : ∀ y, fieldStrength Frame.flat v.potential y = 0 := h10.1 hm
  obtain ⟨hPv, -, -, -, -, hK⟩ := (Fact.out : CotangentAdjointRepresentationProperties) r s
  refine ⟨FlatConnectionTriviality.exists_basedIsomorphism_trivial_of_flat hv h0F (h11 hm), FlatConnectionTriviality.chiralAdjointL2Kernel_eq_zero_of_flat τ hP hv h0F, ?_⟩
  rw [hK v]
  exact FlatConnectionTriviality.chiralAdjointL2Kernel_eq_zero_of_flat τ hPv hv h0F

instance instFactZeroEnergyConnectionTrivial [Fact EnergyDensityProperties] [Fact RadialGaugeExistsUnique] [Fact ChiralAdjointL2KernelEqKernel]
    [Fact CotangentAdjointRepresentationProperties] : Fact ZeroEnergyConnectionTrivial := ⟨zeroEnergyConnectionTrivial_holds⟩

end MonopoleEquations
