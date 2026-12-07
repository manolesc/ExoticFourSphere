import MonopoleEquations.ConnectionsAndCurvature.DeformationOperatorDecomposition
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.DeformationComplexExpansion
open MonopoleEquations

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem covariantDeriv_neg (e : Frame) (Γ : Connection W) (w : RealFourSpace → W) (x : RealFourSpace) :
    covariantDeriv e Γ (fun y => -w y) x = -covariantDeriv e Γ w x := by
  refine PiLp.ext fun i => ?_
  simp only [covariantDeriv_apply, PiLp.neg_apply, covariantDerivAlong_neg]

theorem selfDualPart_map (κ : W →L[ℝ] W) (B : CotangentTensor (CotangentTensor W)) (a : Fin 3) :
    selfDualComponents W (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => κ (B i j)) a = κ (selfDualComponents W B a) := by
  fin_cases a <;> simp [selfDualComponents, cotangentTensorEntry, map_add]
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_infinitesimalActionDual (P : QuaternionicRepresentation r s V) (ξ : InfinitesimalGaugeAlgebra r s) (v w : V) : ⟪ξ, P.infinitesimalActionDual v w⟫ = ⟪P.infinitesimalAction ξ v, w⟫ := by
  conv_rhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ξ]
  simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, sum_inner, inner_smul_left, PiLp.inner_apply,
    QuaternionicRepresentation.infinitesimalActionDual, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [real_inner_eq_re_inner, mul_comm]

theorem deformationOperator_infinitesimalGaugeAction_fst_snd (P : QuaternionicRepresentation r s V) (h : P.IsQuaternionicUnitary) (hR : CurvatureIdentities) (hG : GaugeConnectionIdentities) (hD : CodiffSelfDualIdentities)
    (t : GaugeFactor r s → ℝ) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {Φ : RealFourSpace → V} {ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hξ : ContDiffOn ℝ ∞ ξ U) {x : RealFourSpace} (hx : x ∈ U)
    (a : Fin 3) :
    (P.deformationOperator t e A Φ (P.infinitesimalGaugeAction e A Φ ξ) x).fst.snd a = InfinitesimalGaugeAlgebra.bracket (ξ x) (P.curvatureResidual t e A Φ x a) := by
  have hi : (fun y => (P.infinitesimalGaugeAction e A Φ ξ y).fst) = fun y => -covariantDeriv e (adjointConnection A) ξ y := rfl
  have hAd := hG.adjointConnection_isMetricOn_and_curvature he hA
  have hsm : ContDiffOn ℝ ∞ (adjointConnection A) U := hAd.1.contDiffOn
  have halt : antisymmetrize _ (covariantDeriv e ((adjointConnection A).cotangentTensor e) (fun y => -covariantDeriv e (adjointConnection A) ξ y) x) =
      WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (ξ x) (fieldStrength e A x i j) := by
    refine PiLp.ext fun i => PiLp.ext fun j => ?_
    have hr := hR.secondCovariantDeriv_sub_swap_eq_curvature he hsm hξ x hx i j
    rw [hAd.2.2.1 x hx i j] at hr
    rw [covariantDeriv_neg, map_neg]
    show -(iteratedCovariantDerivTwo e (adjointConnection A) ξ x i j - iteratedCovariantDerivTwo e (adjointConnection A) ξ x j i) = _
    rw [hr, InfinitesimalGaugeAlgebra.bracket_anticomm, neg_neg]
  simp only [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst,
    WithLp.toLp_snd, hi, (hD.firstOrderOperator_eq_divergence_antisymmetrize _ _ _ x).2.1, halt]
  rw [PiLp.add_apply, selfDualPart_map (InfinitesimalGaugeAlgebra.bracket (ξ x)) (fieldStrength e A x) a]
  have hm := h.polarizedMomentMap_infinitesimalAction (ξ x) a (Φ x) (Φ x)
  rw [h.polarizedMomentMap_comm a (P.infinitesimalAction (ξ x) (Φ x)) (Φ x)] at hm
  simp only [QuaternionicRepresentation.curvatureResidual, selfDualFieldStrength, QuaternionicRepresentation.scaledMomentMap, PiLp.sub_apply, PiLp.smul_apply, map_sub, QuaternionicRepresentation.infinitesimalGaugeAction,
    WithLp.toLp_snd]
  rw [← InfinitesimalGaugeAlgebra.couplingScale_bracket, ← hm, map_add, neg_smul, two_smul]
  abel

theorem deformationOperator_infinitesimalGaugeAction_snd (P : QuaternionicRepresentation r s V) (h : P.IsQuaternionicUnitary) (hL : BilinearProductRule) (hG : GaugeConnectionIdentities)
    (t : GaugeFactor r s → ℝ) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {Φ : RealFourSpace → V} {ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s}
    (he : e.IsSmoothOn U) (hΦ : ContDiffOn ℝ ∞ Φ U) (hξ : ContDiffOn ℝ ∞ ξ U) {x : RealFourSpace} (hx : x ∈ U) :
    (P.deformationOperator t e A Φ (P.infinitesimalGaugeAction e A Φ ξ) x).snd = P.infinitesimalAction (ξ x) (P.chiralOperator e A Φ x) := by
  have hb := (hG.isParallelBilinear_maps e U A h).1
  have hξd : DifferentiableAt ℝ ξ x := he.differentiableAt hξ hx
  have hΦd : DifferentiableAt ℝ Φ x := he.differentiableAt hΦ hx
  have hc : ∀ i w, P.symbol i (P.infinitesimalAction (ξ x) w) = P.infinitesimalAction (ξ x) (P.symbol i w) := fun i w =>
    (QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h (ξ x) (star (quaternionBasis i)) w).symm
  have hl : ∀ i, covariantDerivAlong e (P.positiveSpinorConnection e A) i (fun y => P.infinitesimalAction (ξ y) (Φ y)) x =
      P.infinitesimalAction (covariantDerivAlong e (adjointConnection A) i ξ x) (Φ x) + P.infinitesimalAction (ξ x) (covariantDerivAlong e (P.positiveSpinorConnection e A) i Φ x) :=
    fun i => hL.covariantDerivAlong_bilinear hb x hx hξd hΦd i
  simp only [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, QuaternionicRepresentation.infinitesimalGaugeAction, WithLp.add_snd, WithLp.toLp_snd,
    WithLp.toLp_fst, QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, hl, map_add, Finset.sum_add_distrib, PiLp.neg_apply, covariantDeriv_apply,
    map_neg, ContinuousLinearMap.neg_apply, Finset.sum_neg_distrib, map_sum, hc]
  abel

theorem deformationOperator_infinitesimalGaugeAction_fst_fst (P : QuaternionicRepresentation r s V) (hD : CodiffSelfDualIdentities)
    (t : GaugeFactor r s → ℝ) {e : Frame} {A : GaugePotential r s} {Φ : RealFourSpace → V} {ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s} {x : RealFourSpace} :
    (P.deformationOperator t e A Φ (P.infinitesimalGaugeAction e A Φ ξ) x).fst.fst =
      divCovariantDeriv e (adjointConnection A) ξ x - P.infinitesimalActionDual (Φ x) (P.infinitesimalAction (ξ x) (Φ x)) := by
  have hi : (fun y => (P.infinitesimalGaugeAction e A Φ ξ y).fst) = fun y => -covariantDeriv e (adjointConnection A) ξ y := rfl
  simp only [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, WithLp.add_fst, WithLp.toLp_fst, hi, (hD.firstOrderOperator_eq_divergence_antisymmetrize _ _ _ x).1]
  have : divergence e (adjointConnection A) (fun y => -covariantDeriv e (adjointConnection A) ξ y) x = -divCovariantDeriv e (adjointConnection A) ξ x := by
    unfold divergence divCovariantDeriv divergence
    rw [covariantDeriv_neg, ← Finset.sum_neg_distrib]; rfl
  rw [this, neg_neg, sub_eq_add_neg]
  rfl

end MonopoleEquations.DeformationComplexExpansion
