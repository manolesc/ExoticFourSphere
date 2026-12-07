import MonopoleEquations.CuspNeckDensities.PhaseFormLocalPrimitive
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing MonopoleEquations.LatticeFibreFactor

theorem angleRegular_of_potentialRegular [Fact CoordinateRegularityHolds] [Fact ModulusTransitionPropertiesHold] [Fact CuspDepthPropertiesHold] [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] [Fact NeckRescalingFamilyProperties] : AngleRegularOfPotentialRegular := by
  intro P hP hU
  have h : AdmissibilityHypotheses P := ⟨hP, (Fact.out : CoordinateRegularityHolds) P hP, (Fact.out : ModulusTransitionPropertiesHold) P hP, (Fact.out : CuspDepthPropertiesHold) P hP,
    Fact.out, Fact.out, Fact.out⟩
  refine ⟨contDiffOn_latticePhaseForm h, ?_, ?_, fun l hl x _ j k => latticePhaseForm_add_latticePoint h hl x j k, contDiffOn_phaseForm h,
    fun τ x hx => exists_local_primitive_phaseForm h τ hx, fun t τ B hB x _ j k => carriesHolomorphicallyAt_add_latticePoint h hU t τ B hB x j k⟩
  · intro l j hl x hr hne hlg
    have hl10 : 10 < l := by linarith [two_thousand_le_baseModulus h]
    refine ⟨?_, (contDiffAt_fibreFactorHorizontalDeck_prod_and_ne_zero h hl10 j hne).2, latticePhaseForm_eq_of_neg_lt_logNorm h hl j hr hne hlg⟩
    have hc : ContinuousAt (fun y => exp (P.twistedCoordinate l 1 y - j * l)) x :=
      ((contDiffAt_twistedCoordinate h hl10 x).continuousAt.sub continuousAt_const).cexp
    filter_upwards [hc.eventually_ne hne] with y hy
    exact contDiffAt_fibreFactorHorizontalDeck h hl10 j hy
  · intro l j k hl x hx hd
    refine ⟨?_, (contDiffAt_fibreFactorHorizontalNeg_and_ne_zero h j k hx (by linarith)).2, latticePhaseForm_eq_logDerivative_sub_of_near_latticePoint h hl hd⟩
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ offPunctures P.baseModulus := (isOpen_offPunctures h).mem_nhds hx
    have h2 : ∀ᶠ y in 𝓝 x, ‖y - rectangularLatticePoint P.baseModulus j k‖ < 2 :=
      (continuous_id.sub continuous_const).norm.continuousAt.eventually
        (gt_mem_nhds (show ‖x - rectangularLatticePoint P.baseModulus j k‖ < 2 by linarith))
    filter_upwards [h1, h2] with y a b
    exact (contDiffAt_fibreFactorHorizontalNeg_and_ne_zero h j k a b).1

instance instFactCombinedEstimates
    [Fact CoordinateRegularityHolds] [Fact ModulusTransitionPropertiesHold] [Fact CuspDepthPropertiesHold] [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] [Fact NeckRescalingFamilyProperties] : Fact AngleRegularOfPotentialRegular :=
  ⟨angleRegular_of_potentialRegular⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
