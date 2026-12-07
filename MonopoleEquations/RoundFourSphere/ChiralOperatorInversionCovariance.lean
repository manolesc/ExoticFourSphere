import MonopoleEquations.RoundFourSphere.QuaternionInversionStereographic
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InversionCovariance
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem chiralOperatorAdjoint_zero (P : QuaternionicRepresentation r s V) (A : GaugePotential r s) (x : RealFourSpace) : P.chiralOperatorAdjoint Frame.flat A (fun _ => 0) x = 0 := by
  simp [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]

theorem starModule_quaternion : StarModule ℝ ℍ := ⟨fun c q => by ext <;> simp⟩
attribute [local instance] starModule_quaternion

theorem contDiffOn_positiveAction_star_clutchingTransition [Fact ConstantCurvatureModels] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (hg : IsClutchingMap g) : ContDiffOn ℝ ∞ (fun y => P.positiveAction (star (clutchingTransition g y))) {0}ᶜ := by
  have hk : ContDiffOn ℝ ∞ (fun y => star (clutchingTransition g y)) {0}ᶜ :=
    (starL' ℝ : SpinGaugeMonoid r s ≃L[ℝ] SpinGaugeMonoid r s).contDiff.comp_contDiffOn (isTransition_stereographicSphere_quaternionNegInv hg).contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun y => P.quaternionMul (star (clutchingTransition g y)).1) {0}ᶜ :=
    P.quaternionMul.contDiff.comp_contDiffOn (contDiff_fst.comp_contDiffOn hk)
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

theorem eq_zero_of_chiralOperator_eq_zero [Fact ConstantCurvatureModels] [Fact FieldEquationTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact GaugeConnectionIdentities] [Fact SpinorSecondOrderCurvatureIdentities]
    [Fact DecayingSubharmonicSectionVanishes] [Fact WeightedSectionCalculus] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary)
    {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) (χ : RealFourSpace → V) (hχ : v.IsPositiveSpinorSection P 3 χ) (hD : ∀ y, P.chiralOperator Frame.flat v.potential χ y = 0) :
    χ = 0 := by
  obtain ⟨χ1, h⟩ := hχ
  have hf := flat_isSmoothOn (U := univ) isOpen_univ
  have hT := isTransition_stereographicSphere_quaternionNegInv hv.isClutchingMap
  have hlap : ∀ y, divCovariantDeriv Frame.flat (P.positiveSpinorConnection Frame.flat v.potential) χ y = 0 := by
    intro y
    have hW := (Fact.out : SpinorSecondOrderCurvatureIdentities).chiralOperatorAdjoint_comp_eq hP hf (contDiffOn_univ.2 hv.contDiff_potential) (contDiffOn_univ.2 h.contDiff) y
      (mem_univ y)
    have h0 : P.chiralOperator Frame.flat v.potential χ = fun _ => 0 := funext hD
    have hs : Frame.flat.scalarCurvature y = 0 := by
      have := ((Fact.out : ConstantCurvatureModels).curvatures_of_hasConstSectionalCurvature (Fact.out : ConstantCurvatureModels).flat_hasConstSectionalCurvature_zero y (mem_univ y)).1
      simpa using this
    rw [h0, chiralOperatorAdjoint_zero, hs, hv.selfDualFieldStrength_eq_zero y] at hW
    have hW' := hW.symm
    simpa [QuaternionicRepresentation.imQuaternionTensorAction] using hW'
  have hρ : ∀ y, y ≠ 0 → (∀ w, ‖P.positiveAction (clutchingTransition v.clutchingMap y) w‖ = ‖w‖) ∧
      ∀ w, P.positiveAction (clutchingTransition v.clutchingMap y) (P.positiveAction (star (clutchingTransition v.clutchingMap y)) w) = w := by
    intro y hy
    have hu := hT.mem_unitary y hy
    refine ⟨((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hP hu).1, fun w => ?_⟩
    have hm := (Fact.out : TransitionGroupoidLaws).action_mul hP
    rw [← ContinuousLinearMap.mul_apply, ← (hm.2.2 _ _).1, Unitary.mul_star_self_of_mem hu, hm.1]
    rfl
  obtain ⟨C, hC⟩ := (((Fact.out : WeightedSectionCalculus) V (fun y => P.positiveAction (clutchingTransition v.clutchingMap y))
    (fun y => P.positiveAction (star (clutchingTransition v.clutchingMap y))) 3 (contDiffOn_positiveAction_star_clutchingTransition hP hv.isClutchingMap) hρ).1 χ χ1 h).1
  have hlim : Tendsto χ (cocompact RealFourSpace) (𝓝 0) := by
    have h0 : Tendsto (fun y : RealFourSpace => (1 + ‖y‖ ^ 2)⁻¹) (cocompact RealFourSpace) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop))
    have h1 : Tendsto (fun y : RealFourSpace => C * (1 + ‖y‖ ^ 2)⁻¹ ^ 3) (cocompact RealFourSpace) (𝓝 0) := by
      simpa using (h0.pow 3).const_mul C
    have h2 : Tendsto (fun y => ‖χ y‖ ^ 2) (cocompact RealFourSpace) (𝓝 0) :=
      squeeze_zero (fun y => by positivity) hC h1
    have h3 : Tendsto (fun y => ‖χ y‖) (cocompact RealFourSpace) (𝓝 0) := by
      have := h2.sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    exact tendsto_zero_iff_norm_tendsto_zero.2 h3
  have hbd : ∃ C, ∀ y, y ≠ 0 → ‖y‖ < 1 → ‖χ y‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : RealFourSpace) 1).exists_bound_of_continuousOn
      h.contDiff.continuous.continuousOn
    exact ⟨C, fun y _ hy => hC y (mem_closedBall_zero_iff.2 hy.le)⟩
  have hz := (Fact.out : DecayingSubharmonicSectionVanishes) V (P.positiveSpinorConnection Frame.flat v.potential) χ
    (((Fact.out : GaugeConnectionIdentities).connections_isMetricOn hP hf (contDiffOn_univ.2 hv.contDiff_potential)).2.1.mono (subset_univ _))
    h.contDiff.contDiffOn (fun y _ => by rw [hlap y, inner_zero_left]) hbd hlim
  exact eq_zero_of_continuous_of_forall_ne_zero h.contDiff.continuous hz

end InversionCovariance
end MonopoleEquations
