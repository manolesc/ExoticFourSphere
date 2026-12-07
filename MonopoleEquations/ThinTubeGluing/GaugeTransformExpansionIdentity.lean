import MonopoleEquations.ThinTubeGluing.GaugeExponentialRemainders
open scoped ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace GaugeExponentialExpansion

theorem fieldGaugeTransform_sub_infinitesimalGaugeAction_eq (h : NormalizedOneAddIsGaugeChart) (e : Frame) (c v : RealFourSpace → FieldSpace) (η : RealFourSpace → GaugeAlgebra) (x : RealFourSpace)
    (hη : DifferentiableAt ℝ η x) :
    fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) x - c x - v x - infinitesimalGaugeAction e c η x =
      WithLp.toLp 2 (mapComponentwise (adjointSecondOrderRemainder (η x)) (c x).fst + mapComponentwise (adjointFirstOrderRemainder (η x)) (v x).fst + mapComponentwise (oneSubRightLogDeriv (η x)) (frameDerivative e η x),
        actionSecondOrderRemainder (η x) (c x).snd + actionFirstOrderRemainder (η x) (v x).snd) := by
  have hNd : DifferentiableAt ℝ normalizedOneAdd (η x) := h.1.differentiable (by simp) _
  have hd : ∀ i, e.directionalDeriv i (normalizedOneAdd ∘ η) x = fderiv ℝ normalizedOneAdd (η x) (e.directionalDeriv i η x) := by
    intro i
    simp only [Frame.directionalDeriv]
    rw [fderiv_comp x hNd hη]
    rfl
  have hdT : ∀ i, frameDerivative e η x i = e.directionalDeriv i η x := fun i => frameComponents_apply _ _ _
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
  · refine PiLp.ext fun i => ?_
    change (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) x - c x - v x - infinitesimalGaugeAction e c η x).fst i = (mapComponentwise (adjointSecondOrderRemainder (η x)) (c x).fst +
      mapComponentwise (adjointFirstOrderRemainder (η x)) (v x).fst + mapComponentwise (oneSubRightLogDeriv (η x)) (frameDerivative e η x)) i
    simp only [WithLp.sub_fst, PiLp.sub_apply, PiLp.add_apply, mapComponentwise_apply, hdT, fieldGaugeTransform, infinitesimalGaugeAction, QuaternionicRepresentation.infinitesimalGaugeAction,
      potentialPart, gaugeTransform, covariantDeriv, covariantDerivAlong, adjointConnection, hd, Function.comp_apply, Pi.add_apply, WithLp.add_fst, adjointSecondOrderRemainder, adjointFirstOrderRemainder, oneSubRightLogDeriv,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', map_add, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_neg, Pi.add_apply, Pi.neg_apply, WithLp.add_snd]
    rw [InfinitesimalGaugeAlgebra.bracket_anticomm (η x)]
    abel
  · change (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) x - c x - v x - infinitesimalGaugeAction e c η x).snd = actionSecondOrderRemainder (η x) (c x).snd + actionFirstOrderRemainder (η x) (v x).snd
    simp only [WithLp.sub_snd, fieldGaugeTransform, infinitesimalGaugeAction, QuaternionicRepresentation.infinitesimalGaugeAction, spinorPart, Function.comp_apply, Pi.add_apply, WithLp.add_snd,
      actionSecondOrderRemainder, actionFirstOrderRemainder, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_add, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_neg, Pi.add_apply, Pi.neg_apply, WithLp.add_snd]
    abel

end GaugeExponentialExpansion
end MonopoleEquations
