import MonopoleEquations.CuspNeckDensities.LocalCoordExpNormBounds
import MonopoleEquations.CuspNeckDensities.TwoArtanhHalfNormBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.LocalCoordExpInverse

theorem twoArtanhHalfProperties_holds : TwoArtanhHalfProperties where
  twoArtanhHalf_localCoord_exp z hz := ⟨twoArtanhHalf_localCoordAtOne_exp z hz, (analyticAt_localCoordAtOne_exp_and_deriv_ne_zero z hz).1, (analyticAt_localCoordAtOne_exp_and_deriv_ne_zero z hz).2⟩
  localCoord_exp_twoArtanhHalf ζ h := ⟨localCoordAtOne_exp_twoArtanhHalf ζ h, (analyticAt_twoArtanhHalf_and_deriv_eq ζ h).1, (analyticAt_twoArtanhHalf_and_deriv_eq ζ h).2⟩
  norm_localCoord_exp_bounds := norm_localCoordAtOne_exp_bounds
  norm_twoArtanhHalf_bounds := norm_twoArtanhHalf_bounds
  localCoord_exp_neg_and_conj z := ⟨localCoordAtOne_exp_neg z, localCoordAtOne_exp_conj z⟩
  map_neg_map_conj_re_pos_iff ζ h := ⟨twoArtanhHalf_neg ζ h, twoArtanhHalf_conj ζ h, re_pos_iff_re_twoArtanhHalf_pos ζ h⟩
  exists_pos_le_norm_localCoordAtOne_exp := exists_pos_le_norm_localCoordAtOne_exp
  abs_re_le_abs_im_le_reduce := latticeReduce_bounds_and_latticeIndex_add

instance instFactTwoArtanhHalfProperties : Fact TwoArtanhHalfProperties := ⟨twoArtanhHalfProperties_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
