import MonopoleEquations.APrioriEstimates.PulledBackConfiguration
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.QuasiChartPullback
open MonopoleEquations LeftRightQuaternionMul SelfDualCurrentCovariance

variable {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2}

theorem positiveAction_apply_eq_quaternionMul_act (k : SpinGaugeMonoid 2 2) (v : RepresentationSpace) : bifundamentalDoubletFirstRep.positiveAction k v = bifundamentalDoubletFirstRep.quaternionMul k.1 (bifundamentalDoubletFirstRep.groupAction k.2.2 v) := rfl

theorem cotangentTensorMap_directionalDeriv_of_isTransition [Fact LocalIsometryNaturality] {f f' : RealFourSpace → ℝ} (hT : IsTransition e U e' U' ψ k) (hf' : ContDiffOn ℝ ∞ f' U')
    (hfe : ∀ x ∈ U, f x = f' (ψ x)) {x : RealFourSpace} (hx : x ∈ U) (v : RepresentationSpace) :
    pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (bifundamentalDoubletFirstRep.positiveAction (k x)) (WithLp.toLp 2 fun j => e'.directionalDeriv j f' (ψ x) • v) =
      WithLp.toLp 2 fun j => e.directionalDeriv j f x • bifundamentalDoubletFirstRep.positiveAction (k x) v := by
  have hc := covariantDeriv_zero_of_isTransition hT hf' hfe hx
  refine PiLp.ext fun i => ?_
  have hi := congrArg (fun w : CotangentTensor ℝ => w i) hc
  simp only [cotangentTensorMap_apply, covariantDeriv_apply, covariantDerivAlong, Pi.zero_apply, ContinuousLinearMap.zero_apply, add_zero,
    ContinuousLinearMap.one_apply] at hi
  simp only [cotangentTensorMap_apply, map_smul, hi, Finset.sum_smul, smul_smul, smul_eq_mul]

theorem sum_directionalDeriv_symbol_eq_negativeAction [Fact LocalIsometryNaturality] [Fact PrincipalSymbolEquivariance] {f f' : RealFourSpace → ℝ} (hT : IsTransition e U e' U' ψ k)
    (hf' : ContDiffOn ℝ ∞ f' U') (hfe : ∀ x ∈ U, f x = f' (ψ x)) {x : RealFourSpace} (hx : x ∈ U) (v : RepresentationSpace) :
    ∑ j, e.directionalDeriv j f x • bifundamentalDoubletFirstRep.symbol j (bifundamentalDoubletFirstRep.positiveAction (k x) v) =
      bifundamentalDoubletFirstRep.negativeAction (k x) (∑ j, e'.directionalDeriv j f' (ψ x) • bifundamentalDoubletFirstRep.symbol j v) := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hS := congrArg (fun L : CotangentTensor RepresentationSpace →L[ℝ] RepresentationSpace => L (WithLp.toLp 2 fun j => e'.directionalDeriv j f' (ψ x) • v : CotangentTensor RepresentationSpace))
    ((Fact.out : PrincipalSymbolEquivariance).symbol_equivariant hV (hT.mem_unitary x hx)).1
  simp only [ContinuousLinearMap.comp_apply] at hS
  have e1 : pullbackTensorMap (leftRightMulCLM (star (k x).1) (star (k x).2.1)) (bifundamentalDoubletFirstRep.positiveAction (k x))
      (WithLp.toLp 2 fun j => e'.directionalDeriv j f' (ψ x) • v) = WithLp.toLp 2 fun j => e.directionalDeriv j f x • bifundamentalDoubletFirstRep.positiveAction (k x) v :=
    cotangentTensorMap_directionalDeriv_of_isTransition hT hf' hfe hx v
  rw [e1] at hS
  simpa [principalSymbol_apply, map_smul, map_sum] using hS

theorem cotangentTensorMap_connectionFormJKPart_of_isTransition [Fact ConnectionTransitionCovariance] (hT : IsTransition e U e' U' ψ k) (hN : ∀ x ∈ U, NormalizesImagI (k x).1) {x : RealFourSpace}
    (hx : x ∈ U) (v : RepresentationSpace) :
    pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (bifundamentalDoubletFirstRep.positiveAction (k x)) (WithLp.toLp 2 fun j => bifundamentalDoubletFirstRep.quaternionMul (e'.connectionFormJKPart (ψ x) j) v) =
      WithLp.toLp 2 fun j => bifundamentalDoubletFirstRep.quaternionMul (e.connectionFormJKPart x j) (bifundamentalDoubletFirstRep.positiveAction (k x) v) := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨hp, -, -⟩ := norm_eq_one_and_mem_unitary_of_isTransition hT hx
  have hk := connectionFormJKPart_eq_cotangentTensorMap_of_isTransition hT hN hx
  refine PiLp.ext fun i => ?_
  have hi := congrArg (fun w : CotangentTensor ℍ => w i) hk
  simp only [cotangentTensorMap_apply, ContinuousLinearMap.mulLeftRight_apply] at hi
  simp only [cotangentTensorMap_apply, hi, map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, positiveAction_apply_eq_quaternionMul_act]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [hV.quaternionMul_mul, hV.quaternionMul_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply (bifundamentalDoubletFirstRep.quaternionMul (star (k x).1)), ← hV.quaternionMul_mul, (star_mul_self_eq_one_and_mul_star_self_eq_one hp).1, hV.quaternionMul_one,
    ContinuousLinearMap.one_apply, ← ContinuousLinearMap.mul_apply (bifundamentalDoubletFirstRep.groupAction _), hV.groupAction_commute_quaternionMul]
  rfl

theorem sum_symbol_connectionFormJKPart_eq_negativeAction [Fact ConnectionTransitionCovariance] [Fact PrincipalSymbolEquivariance] (hT : IsTransition e U e' U' ψ k)
    (hN : ∀ x ∈ U, NormalizesImagI (k x).1) {x : RealFourSpace} (hx : x ∈ U) (v : RepresentationSpace) :
    ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.quaternionMul (e.connectionFormJKPart x i) (bifundamentalDoubletFirstRep.positiveAction (k x) v)) =
      bifundamentalDoubletFirstRep.negativeAction (k x) (∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.quaternionMul (e'.connectionFormJKPart (ψ x) i) v)) := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hS := congrArg (fun L : CotangentTensor RepresentationSpace →L[ℝ] RepresentationSpace => L (WithLp.toLp 2 fun j => bifundamentalDoubletFirstRep.quaternionMul (e'.connectionFormJKPart (ψ x) j) v : CotangentTensor RepresentationSpace))
    ((Fact.out : PrincipalSymbolEquivariance).symbol_equivariant hV (hT.mem_unitary x hx)).1
  simp only [ContinuousLinearMap.comp_apply] at hS
  have e1 : pullbackTensorMap (leftRightMulCLM (star (k x).1) (star (k x).2.1)) (bifundamentalDoubletFirstRep.positiveAction (k x))
      (WithLp.toLp 2 fun j => bifundamentalDoubletFirstRep.quaternionMul (e'.connectionFormJKPart (ψ x) j) v) =
      WithLp.toLp 2 fun j => bifundamentalDoubletFirstRep.quaternionMul (e.connectionFormJKPart x j) (bifundamentalDoubletFirstRep.positiveAction (k x) v) := cotangentTensorMap_connectionFormJKPart_of_isTransition hT hN hx v
  rw [e1] at hS
  simpa [principalSymbol_apply, map_sum] using hS

end MonopoleEquations.QuasiChartPullback
