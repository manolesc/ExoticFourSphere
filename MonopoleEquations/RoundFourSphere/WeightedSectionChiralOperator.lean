import MonopoleEquations.RoundFourSphere.QuaternionInversionStereographic
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InversionCovariance
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem roundConformalFactor_quaternionNegInv_rpow_half {y : RealFourSpace} (hy : y ≠ 0) (n : ℕ) :
    roundConformalFactor (quaternionNegInv y) ^ ((n : ℝ) / 2) = roundConformalFactor y ^ ((n : ℝ) / 2) * ‖y‖⁻¹ ^ n := by
  rw [roundConformalFactor_quaternionNegInv hy, Real.mul_rpow (roundConformalFactor_pos y).le (by positivity)]
  congr 1
  rw [← Real.rpow_natCast (‖y‖⁻¹) 2, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
  congr 1; push_cast; ring

theorem roundConformalFactor_quaternionNegInv_rpow_five_halves {y : RealFourSpace} (hy : y ≠ 0) :
    roundConformalFactor (quaternionNegInv y) ^ (5 / 2 : ℝ) = roundConformalFactor y ^ (5 / 2 : ℝ) * ‖y‖⁻¹ ^ 5 := by
  convert roundConformalFactor_quaternionNegInv_rpow_half hy 5 using 2 <;> norm_num

theorem contDiff_roundConformalFactor_rpow (p : ℝ) : ContDiff ℝ ∞ fun y => roundConformalFactor y ^ p :=
  contDiff_roundConformalFactor.rpow_const_of_ne fun x => (roundConformalFactor_pos x).ne'

theorem smul_potential_eq_transitionPotential {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) : ∀ x ∈ ({0}ᶜ : Set RealFourSpace),
    (fun w => roundConformalFactor w • v.potential w) x = transitionPotential Frame.stereographicSphere quaternionNegInv (clutchingTransition v.clutchingMap) (fun w => roundConformalFactor w • v.potentialAtInfinity w) x :=
  fun x hx => smul_eq_transitionPotential_of_eq_gaugeTransform hx (hv.potential_eq_gaugeTransform_pullback_of_ne_zero x hx)

theorem rpow_smul_eq_of_isWeightedSection (L : SpinGaugeMonoid r s → V →L[ℝ] V) {v : TwoChartConnection r s} {n : ℕ} {p : ℝ} {ψ ψ1 : RealFourSpace → V}
    (h : IsWeightedSection n (fun y => L (clutchingTransition v.clutchingMap y)) ψ ψ1) (hn : ((n : ℝ) / 2) = p) :
    ∀ x ∈ ({0}ᶜ : Set RealFourSpace), (fun w => roundConformalFactor w ^ p • ψ w) x = L (clutchingTransition v.clutchingMap x) ((fun w => roundConformalFactor w ^ p • ψ1 w) (quaternionNegInv x)) := by
  intro x hx
  subst hn
  simp only [map_smul]
  rw [h.eq_norm_inv_pow_smul x hx, roundConformalFactor_quaternionNegInv_rpow_half hx, smul_smul]

theorem isWeightedSection_chiralOperator [Fact ConstantCurvatureModels] [Fact GaugeConformalChange] [Fact FieldEquationTransitionCovariance] [Fact GaugeConnectionIdentities]
    {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) (χ χ1 : RealFourSpace → V)
    (h : IsWeightedSection 3 (fun y => P.positiveAction (clutchingTransition v.clutchingMap y)) χ χ1) :
    IsWeightedSection 5 (fun y => P.negativeAction (clutchingTransition v.clutchingMap y)) (P.chiralOperator Frame.flat v.potential χ) (P.chiralOperator Frame.flat v.potentialAtInfinity χ1) := by
  have hT := isTransition_stereographicSphere_quaternionNegInv hv.isClutchingMap
  have hf := flat_isSmoothOn (U := univ) isOpen_univ
  refine ⟨?_, ?_, ?_⟩
  · exact contDiffOn_univ.1 (contDiffOn_firstOrderOperator_of_frame hf ((Fact.out : GaugeConnectionIdentities).connections_isMetricOn hP hf
      (contDiffOn_univ.2 hv.contDiff_potential)).2.1.contDiffOn (contDiffOn_univ.2 h.contDiff) P.symbol)
  · exact contDiffOn_univ.1 (contDiffOn_firstOrderOperator_of_frame hf ((Fact.out : GaugeConnectionIdentities).connections_isMetricOn hP hf
      (contDiffOn_univ.2 hv.contDiff_potentialAtInfinity)).2.1.contDiffOn (contDiffOn_univ.2 h.contDiff_atInfinity) P.symbol)
  · intro y hy
    have hA' : ContDiffOn ℝ ∞ (fun w => roundConformalFactor w • v.potentialAtInfinity w) univ := (contDiff_roundConformalFactor.smul hv.contDiff_potentialAtInfinity).contDiffOn
    have hΦ' : ContDiffOn ℝ ∞ (fun w => roundConformalFactor w ^ (3 / 2 : ℝ) • χ1 w) univ :=
      ((contDiff_roundConformalFactor_rpow _).smul h.contDiff_atInfinity).contDiffOn
    obtain ⟨hE, -⟩ := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition (A := fun w => roundConformalFactor w • v.potential w)
      (Φ := fun w => roundConformalFactor w ^ (3 / 2 : ℝ) • χ w) hP hT hA' hΦ' (smul_potential_eq_transitionPotential hv)).1
      (rpow_smul_eq_of_isWeightedSection P.positiveAction h (by norm_num)) y hy
    have hC := fun (A : GaugePotential r s) (Φ : RealFourSpace → V) (hΦ : ContDiff ℝ ∞ Φ) (x : RealFourSpace) =>
      ((Fact.out : GaugeConformalChange).chiralOperator_conformalRescale (A := A) hP hf contDiff_roundConformalFactor.contDiffOn (fun x _ => roundConformalFactor_pos x) x
        (mem_univ x) (hΦ.differentiable (by simp) x)).1
    rw [← stereographicSphere_eq_conformalRescale_flat] at hC
    rw [hC _ _ h.contDiff, hC _ _ h.contDiff_atInfinity, roundConformalFactor_quaternionNegInv_rpow_five_halves hy, map_smul] at hE
    rw [mul_smul] at hE
    exact smul_right_injective V (Real.rpow_pos_of_pos (roundConformalFactor_pos y) _).ne' hE

theorem isWeightedSection_chiralOperatorAdjoint [Fact ConstantCurvatureModels] [Fact GaugeConformalChange] [Fact FieldEquationTransitionCovariance] [Fact GaugeConnectionIdentities]
    {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) (ψ ψ1 : RealFourSpace → V)
    (h : IsWeightedSection 3 (fun y => P.negativeAction (clutchingTransition v.clutchingMap y)) ψ ψ1) :
    IsWeightedSection 5 (fun y => P.positiveAction (clutchingTransition v.clutchingMap y)) (P.chiralOperatorAdjoint Frame.flat v.potential ψ) (P.chiralOperatorAdjoint Frame.flat v.potentialAtInfinity ψ1) := by
  have hT := isTransition_stereographicSphere_quaternionNegInv hv.isClutchingMap
  have hf := flat_isSmoothOn (U := univ) isOpen_univ
  refine ⟨?_, ?_, ?_⟩
  · exact contDiffOn_univ.1 (contDiffOn_firstOrderOperator_of_frame hf ((Fact.out : GaugeConnectionIdentities).connections_isMetricOn hP hf
      (contDiffOn_univ.2 hv.contDiff_potential)).2.2.contDiffOn (contDiffOn_univ.2 h.contDiff) P.adjointSymbol).neg
  · exact contDiffOn_univ.1 (contDiffOn_firstOrderOperator_of_frame hf ((Fact.out : GaugeConnectionIdentities).connections_isMetricOn hP hf
      (contDiffOn_univ.2 hv.contDiff_potentialAtInfinity)).2.2.contDiffOn (contDiffOn_univ.2 h.contDiff_atInfinity) P.adjointSymbol).neg
  · intro y hy
    have hA' : ContDiffOn ℝ ∞ (fun w => roundConformalFactor w • v.potentialAtInfinity w) univ := (contDiff_roundConformalFactor.smul hv.contDiff_potentialAtInfinity).contDiffOn
    have hΦ' : ContDiffOn ℝ ∞ (fun w => roundConformalFactor w ^ (3 / 2 : ℝ) • ψ1 w) univ :=
      ((contDiff_roundConformalFactor_rpow _).smul h.contDiff_atInfinity).contDiffOn
    obtain ⟨-, hE⟩ := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition (A := fun w => roundConformalFactor w • v.potential w)
      (Φ := fun w => roundConformalFactor w ^ (3 / 2 : ℝ) • ψ w) hP hT hA' hΦ' (smul_potential_eq_transitionPotential hv))
    have hE := hE (rpow_smul_eq_of_isWeightedSection P.negativeAction h (by norm_num)) y hy
    have hC := fun (A : GaugePotential r s) (Φ : RealFourSpace → V) (hΦ : ContDiff ℝ ∞ Φ) (x : RealFourSpace) =>
      ((Fact.out : GaugeConformalChange).chiralOperator_conformalRescale (A := A) hP hf contDiff_roundConformalFactor.contDiffOn (fun x _ => roundConformalFactor_pos x) x
        (mem_univ x) (hΦ.differentiable (by simp) x)).2
    rw [← stereographicSphere_eq_conformalRescale_flat] at hC
    rw [hC _ _ h.contDiff, hC _ _ h.contDiff_atInfinity, roundConformalFactor_quaternionNegInv_rpow_five_halves hy, map_smul] at hE
    rw [mul_smul] at hE
    exact smul_right_injective V (Real.rpow_pos_of_pos (roundConformalFactor_pos y) _).ne' hE

end InversionCovariance
end MonopoleEquations
