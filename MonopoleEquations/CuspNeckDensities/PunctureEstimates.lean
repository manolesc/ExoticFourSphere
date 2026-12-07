import MonopoleEquations.CuspNeckDensities.LogNormNearPunctureBounds
import MonopoleEquations.CuspNeckDensities.ShiftedLatticePoints
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.PunctureLocalCoordinates

theorem punctureEstimatesHold_of_twoArtanhHalfProperties [Fact TwoArtanhHalfProperties] : PunctureEstimatesHold := by
  intro l hl
  have h : TwoArtanhHalfProperties := Fact.out
  refine
    { puncturePos_bounds := puncturePos_le_exp_and_exp_div_four_le l hl
      localCoordAtOne_exp_puncturePos := ⟨localCoordAtOne_exp_puncturePos h l hl, ?_⟩
      analyticAt_twistCoordOfLog := fun W hW hp => ⟨(analyticAt_twistCoordOfLog_and_deriv_ne_zero h l hl W hW hp).1, (analyticAt_twistCoordOfLog_and_deriv_ne_zero h l hl W hW hp).2,
        twistCoordOfLog_properties_of_norm_lt_two h l hl W hW hp⟩
      twistCoordOfLog_injOn := injOn_twistCoordOfLog h l hl
      twistCoordOfLog_neg_and_conj := fun W _ _ _ => twistCoordOfLog_neg_and_conj h l W
      abs_logNorm_le_two_of_between := fun W hW hc => abs_logNorm_twistCoordOfLog_le_two h l hl W hW hc
      abs_logNorm_sub_le_three := fun W hW hp hm => ⟨abs_logNorm_twistCoordOfLog_sub_logNorm_sub_le h l hl W hW hp, abs_logNorm_twistCoordOfLog_add_logNorm_add_le h l hl W hW hm⟩
      exists_twistCoordOfLog_eq := fun v hv h1 => exists_twistCoordOfLog_eq h l hl v hv h1
      isOpen_offPunctures_and_invariant := isOpen_offPunctures_and_invariant h l hl }
  rw [localCoordAtOne_exp_neg_puncturePos h l hl]

instance instFactPunctureEstimatesHold [Fact TwoArtanhHalfProperties] : Fact PunctureEstimatesHold := ⟨punctureEstimatesHold_of_twoArtanhHalfProperties⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
