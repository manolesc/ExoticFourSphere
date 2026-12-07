import MonopoleEquations.ConnectionsAndCurvature.TensorPowerRebracketingCovariantDeriv
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations

theorem cotangentTensorPowRebracketing_holds : CotangentTensorPowRebracketing where
  norm_eq_and_surjective k l := TensorPowerRebracketing.norm_eq_and_surjective_rebracketing k l
  isParallel e U Γ k l := TensorPowerRebracketing.isParallel_rebracketing e U Γ k l
  cons_iteratedCovariantDerivTensor_succ e Γ u k x := TensorPowerRebracketing.cotangentTensorPowCons_iteratedCovariantDerivTensor e Γ u k x
  iteratedCovariantDeriv_snoc_and_append he hΓ hu x hx k l :=
    ⟨TensorPowerRebracketing.cotangentTensorPowSnoc_iteratedCovariantDerivTensor he hΓ hu k x hx, TensorPowerRebracketing.cotangentTensorPowAppend_iteratedCovariantDerivTensor he hΓ hu l k x hx⟩

instance instFactCotangentTensorPowRebracketing : Fact CotangentTensorPowRebracketing := ⟨cotangentTensorPowRebracketing_holds⟩

end MonopoleEquations
