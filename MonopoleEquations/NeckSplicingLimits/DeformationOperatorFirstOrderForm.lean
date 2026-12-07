import MonopoleEquations.LinearizationLimits.LinearizedOperators
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorFirstOrderForm
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem principalSymbol_neg (γ : Fin 4 → (W →L[ℝ] W')) : principalSymbol (fun i => -γ i) = -principalSymbol γ := by
  simp [principalSymbol, Finset.sum_neg_distrib]

theorem hasParallelAnticommutingSymbol_neg {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'}
    {γ : Fin 4 → (W →L[ℝ] W')} {γs : Fin 4 → (W' →L[ℝ] W)} (h : HasParallelAnticommutingSymbol e U Γ Γ' γ γs) :
    HasParallelAnticommutingSymbol e U Γ Γ' (fun i => -γ i) (fun i => -γs i) := by
  refine ⟨fun i v w => ?_, fun i j v => ?_, fun i j w => ?_, ⟨contDiffOn_const, fun x hx i => ?_⟩⟩
  · simp [h.inner_apply_eq_inner_adjoint]
  · simpa using h.adjoint_comp_add_adjoint_comp i j v
  · simpa using h.comp_adjoint_add_comp_adjoint i j w
  · have := h.symbol_isParallel.frameDeriv_add_comp_eq_comp x hx i
    simp only [Frame.directionalDeriv_const, zero_add] at this
    simp only [Frame.directionalDeriv_const, zero_add, principalSymbol_neg, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.neg_comp, this]

theorem isAnticommutingSymbol_of_hasParallelAnticommutingSymbol {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'}
    {γ : Fin 4 → (W →L[ℝ] W')} {γs : Fin 4 → (W' →L[ℝ] W)} (h : HasParallelAnticommutingSymbol e U Γ Γ' γ γs) :
    IsAnticommutingSymbol γ ∧ IsAnticommutingSymbol γs := by
  refine ⟨⟨fun i j v w => ?_⟩, ⟨fun i j v w => ?_⟩⟩
  · rw [h.inner_apply_eq_inner_adjoint i, h.inner_apply_eq_inner_adjoint j, ← inner_add_right, h.adjoint_comp_add_adjoint_comp i j w]
    split_ifs <;> simp [real_inner_smul_right]
  · rw [← h.inner_apply_eq_inner_adjoint j, ← h.inner_apply_eq_inner_adjoint i, ← inner_add_left, h.comp_adjoint_add_comp_adjoint j i v]
    by_cases hij : i = j
    · subst hij; simp [real_inner_smul_left]
    · rw [if_neg (Ne.symm hij), if_neg hij, inner_zero_left]

theorem directionalDeriv_fst {u : RealFourSpace → OrthogonalSum W W'} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x) (e : Frame) (i : Fin 4) :
    e.directionalDeriv i (fun y => (u y).fst) x = (e.directionalDeriv i u x).fst := by
  have : (fun y => (u y).fst) = orthogonalSumFst W W' ∘ u := rfl
  unfold Frame.directionalDeriv
  rw [this, ((orthogonalSumFst W W').hasFDerivAt.comp x hu.hasFDerivAt).fderiv]; rfl

theorem directionalDeriv_snd {u : RealFourSpace → OrthogonalSum W W'} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x) (e : Frame) (i : Fin 4) :
    e.directionalDeriv i (fun y => (u y).snd) x = (e.directionalDeriv i u x).snd := by
  have : (fun y => (u y).snd) = orthogonalSumSnd W W' ∘ u := rfl
  unfold Frame.directionalDeriv
  rw [this, ((orthogonalSumSnd W W').hasFDerivAt.comp x hu.hasFDerivAt).fderiv]; rfl

theorem covariantDerivAlong_orthogonalSum_fst {Γ : Connection W} {Γ' : Connection W'} {u : RealFourSpace → OrthogonalSum W W'} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) (e : Frame) (i : Fin 4) :
    (covariantDerivAlong e (Γ.orthogonalSum Γ') i u x).fst = covariantDerivAlong e Γ i (fun y => (u y).fst) x := by
  simp [covariantDerivAlong, Connection.orthogonalSum, directionalDeriv_fst hu]

theorem covariantDerivAlong_orthogonalSum_snd {Γ : Connection W} {Γ' : Connection W'} {u : RealFourSpace → OrthogonalSum W W'} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) (e : Frame) (i : Fin 4) :
    (covariantDerivAlong e (Γ.orthogonalSum Γ') i u x).snd = covariantDerivAlong e Γ' i (fun y => (u y).snd) x := by
  simp [covariantDerivAlong, Connection.orthogonalSum, directionalDeriv_snd hu]

theorem fst_sum {ι : Type} (s : Finset ι) (p : ι → OrthogonalSum W W') :
    (∑ i ∈ s, p i).fst = ∑ i ∈ s, (p i).fst := map_sum (orthogonalSumFst W W') p s
theorem snd_sum {ι : Type} (s : Finset ι) (p : ι → OrthogonalSum W W') :
    (∑ i ∈ s, p i).snd = ∑ i ∈ s, (p i).snd := map_sum (orthogonalSumSnd W W') p s

theorem orthogonalSumMk_eq_of_fst_of_snd {a : W} {b : W'} {z : OrthogonalSum W W'} (h1 : z.fst = a) (h2 : z.snd = b) : orthogonalSumMk a b = z := by
  subst h1 h2; rfl

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem deformationOperator_eq_firstOrderOperator (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (u : RealFourSpace → DeformationDomainFiber r s V) (x : RealFourSpace)
    (hu : DifferentiableAt ℝ u x) : P.unperturbedDeformationOperator e A u x = covariantFirstOrderOperator e (P.domainFiberConnection e A) P.deformationSymbol u x := by
  apply orthogonalSumMk_eq_of_fst_of_snd
  · simp only [covariantFirstOrderOperator, fst_sum, QuaternionicRepresentation.deformationSymbol, QuaternionicRepresentation.domainFiberConnection, orthogonalSumProd_fst, ContinuousLinearMap.comp_apply,
      orthogonalSumFst_apply, covariantDerivAlong_orthogonalSum_fst hu, QuaternionicRepresentation.chiralOperator]
  · simp only [covariantFirstOrderOperator, snd_sum, QuaternionicRepresentation.deformationSymbol, QuaternionicRepresentation.domainFiberConnection, orthogonalSumProd_snd, ContinuousLinearMap.comp_apply,
      orthogonalSumSnd_apply, covariantDerivAlong_orthogonalSum_snd hu, QuaternionicRepresentation.codiffSelfDualAdjoint, ContinuousLinearMap.neg_apply, Finset.sum_neg_distrib,
      Pi.neg_apply]

theorem adjointChiralCodiffOperator_eq_neg_firstOrderOperator (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (χ : RealFourSpace → DeformationTargetFiber r s V) (x : RealFourSpace)
    (hχ : DifferentiableAt ℝ χ x) : P.adjointChiralCodiffOperator e A χ x = -covariantFirstOrderOperator e (P.targetFiberConnection e A) P.adjointDeformationSymbol χ x := by
  apply orthogonalSumMk_eq_of_fst_of_snd
  · simp only [covariantFirstOrderOperator, WithLp.neg_fst, fst_sum, QuaternionicRepresentation.adjointDeformationSymbol, QuaternionicRepresentation.targetFiberConnection, orthogonalSumProd_fst,
      ContinuousLinearMap.comp_apply, orthogonalSumFst_apply, covariantDerivAlong_orthogonalSum_fst hχ, QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply]
  · simp only [covariantFirstOrderOperator, WithLp.neg_snd, snd_sum, QuaternionicRepresentation.adjointDeformationSymbol, QuaternionicRepresentation.targetFiberConnection, orthogonalSumProd_snd,
      ContinuousLinearMap.comp_apply, orthogonalSumSnd_apply, covariantDerivAlong_orthogonalSum_snd hχ, codiffSelfDualOperator, ContinuousLinearMap.neg_apply,
      Finset.sum_neg_distrib, neg_neg]

theorem hasParallelAnticommutingSymbol_deformationSymbol [Fact FirstOrderOperatorIdentities] [Fact CodiffSelfDualIdentities] [Fact GaugeConnectionIdentities] (P : QuaternionicRepresentation r s V)
    (hP : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) :
    HasParallelAnticommutingSymbol e U (P.domainFiberConnection e A) (P.targetFiberConnection e A) P.deformationSymbol P.adjointDeformationSymbol ∧ (P.domainFiberConnection e A).IsMetricOn U ∧
      (P.targetFiberConnection e A).IsMetricOn U := by
  have G := (Fact.out : GaugeConnectionIdentities)
  have hAd := (G.adjointConnection_isMetricOn_and_curvature he hA).1
  have hm := G.connections_isMetricOn hP he hA
  have hSD : ((adjointConnection A).orthogonalSum ((adjointConnection A).selfDualTensor e)).IsMetricOn U := hAd.orthogonalSum (hAd.selfDualTensor he)
  have hT : ((adjointConnection A).cotangentTensor e).IsMetricOn U := hAd.cotangentTensor he
  have d1 := G.hasParallelAnticommutingSymbol e U A hP
  have d2 := hasParallelAnticommutingSymbol_neg ((Fact.out : FirstOrderOperatorIdentities).hasParallelAnticommutingSymbol_symm hT hSD ((Fact.out : CodiffSelfDualIdentities).selfDual_hasParallelAnticommutingSymbol e U (adjointConnection A)))
  exact ⟨(Fact.out : FirstOrderOperatorIdentities).hasParallelAnticommutingSymbol_orthogonalSum d1 d2, hm.2.1.orthogonalSum hSD, hm.2.2.orthogonalSum hT⟩

end DeformationOperatorFirstOrderForm
end MonopoleEquations
