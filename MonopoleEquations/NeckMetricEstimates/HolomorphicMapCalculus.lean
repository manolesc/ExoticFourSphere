import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivCompLinearMap

noncomputable section

namespace MonopoleEquations

open HolomorphicMapRealForm

theorem holomorphicMapCalculus_of_complexSecondDerivCalculus [Fact ComplexSecondDerivCalculus] : HolomorphicMapCalculus where
  smooth_complexLinear_realMap_of_analyticAt := realMapOfComplexPairMap_spec_of_analyticAt
  exists_clm_realMapOfConj_anticomm := exists_clm_eq_realMap_conjComplexPair
  smooth_antilinear_conjComp_of_analyticAt := realMap_conj_comp_spec_of_analyticAt
  complexSecondDeriv_of_analyticAt := complexSecondDeriv_spec_of_analyticAt
  inner_complexSecondDeriv_log_sum_sq := inner_complexSecondDeriv_log_sum_norm_sq
  complexSecondDeriv_toric := inner_complexSecondDeriv_comp_re_re
  inner_complexSecondDeriv_coord_eq_traceSecondDeriv := ⟨fun hg v => inner_complexSecondDeriv_comp_fst hg v, fun hg v => inner_complexSecondDeriv_comp_snd hg v⟩

instance instFactHolomorphicMapCalculus [Fact ComplexSecondDerivCalculus] : Fact HolomorphicMapCalculus := ⟨holomorphicMapCalculus_of_complexSecondDerivCalculus⟩

end MonopoleEquations
