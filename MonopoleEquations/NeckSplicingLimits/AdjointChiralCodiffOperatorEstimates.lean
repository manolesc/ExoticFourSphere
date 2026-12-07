import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleRescaling
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem adjointChiralCodiffOperator_eq_neg_firstOrderOperator [h : Fact DeformationOperatorIsCovariantFirstOrder] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s)
    {χ : RealFourSpace → DeformationTargetFiber r s V} {x : RealFourSpace} (hχ : DifferentiableAt ℝ χ x) :
    P.adjointChiralCodiffOperator e A χ x = -covariantFirstOrderOperator e (P.targetFiberConnection e A) P.adjointDeformationSymbol χ x :=
  ((h.out r s V P (fun _ => 0) hP).2.2.2 e univ A).2.2 χ x hχ

theorem covariantDeriv_smul {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    (i : Fin 4) {β : RealFourSpace → ℝ} {χ : RealFourSpace → W} {y : RealFourSpace} (hβ : DifferentiableAt ℝ β y)
    (hχ : DifferentiableAt ℝ χ y) :
    covariantDerivAlong e Γ i (fun x => β x • χ x) y = e.directionalDeriv i β y • χ y + β y • covariantDerivAlong e Γ i χ y := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_fun_smul hβ hχ, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, map_smul, smul_add]
  abel

theorem adjointChiralCodiffOperator_smul [Fact DeformationOperatorIsCovariantFirstOrder] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s)
    {β : RealFourSpace → ℝ} {χ : RealFourSpace → DeformationTargetFiber r s V} {y : RealFourSpace} (hβ : DifferentiableAt ℝ β y)
    (hχ : DifferentiableAt ℝ χ y) :
    P.adjointChiralCodiffOperator e A (fun x => β x • χ x) y = β y • P.adjointChiralCodiffOperator e A χ y - ∑ i, e.directionalDeriv i β y • P.adjointDeformationSymbol i (χ y) := by
  rw [adjointChiralCodiffOperator_eq_neg_firstOrderOperator P hP e A (χ := fun x => β x • χ x) (hβ.smul hχ), adjointChiralCodiffOperator_eq_neg_firstOrderOperator P hP e A hχ]
  simp only [covariantFirstOrderOperator, covariantDeriv_smul e _ _ hβ hχ, map_add, map_smul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_neg]
  abel

theorem norm_directionalDeriv_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (e : Frame) (i : Fin 4)
    (f : RealFourSpace → A) (y : RealFourSpace) : ‖e.directionalDeriv i f y‖ ≤ ‖fderiv ℝ f y‖ * ‖e y‖ := by
  unfold Frame.directionalDeriv Frame.basisVector
  calc ‖fderiv ℝ f y (e y (EuclideanSpace.single i 1))‖
      ≤ ‖fderiv ℝ f y‖ * ‖e y (EuclideanSpace.single i 1)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ f y‖ * (‖e y‖ * ‖(EuclideanSpace.single i (1 : ℝ) : RealFourSpace)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖fderiv ℝ f y‖ * ‖e y‖ := by simp

def symbolNormSum (P : QuaternionicRepresentation r s V) : ℝ := ∑ i, ‖P.adjointDeformationSymbol i‖

theorem symbolNormSum_nonneg (P : QuaternionicRepresentation r s V) : 0 ≤ symbolNormSum P := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_adjointChiralCodiffOperator_smul_le [Fact DeformationOperatorIsCovariantFirstOrder] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s)
    {β : RealFourSpace → ℝ} {χ : RealFourSpace → DeformationTargetFiber r s V} {y : RealFourSpace} (hβ : DifferentiableAt ℝ β y)
    (hχ : DifferentiableAt ℝ χ y) :
    ‖P.adjointChiralCodiffOperator e A (fun x => β x • χ x) y‖ ≤
      |β y| * ‖P.adjointChiralCodiffOperator e A χ y‖ + symbolNormSum P * (‖fderiv ℝ β y‖ * ‖e y‖) * ‖χ y‖ := by
  rw [adjointChiralCodiffOperator_smul P hP e A hβ hχ]
  refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs]) ?_)
  refine (norm_sum_le _ _).trans ?_
  unfold symbolNormSum
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul]
  calc ‖e.directionalDeriv i β y‖ * ‖P.adjointDeformationSymbol i (χ y)‖ ≤ (‖fderiv ℝ β y‖ * ‖e y‖) * (‖P.adjointDeformationSymbol i‖ * ‖χ y‖) :=
        mul_le_mul (norm_directionalDeriv_le e i β y) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem adjointChiralCodiffOperator_const_smul [Fact DeformationOperatorIsCovariantFirstOrder] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s)
    (c : ℝ) {χ : RealFourSpace → DeformationTargetFiber r s V} {y : RealFourSpace} (hχ : DifferentiableAt ℝ χ y) :
    P.adjointChiralCodiffOperator e A (fun x => c • χ x) y = c • P.adjointChiralCodiffOperator e A χ y := by
  have := adjointChiralCodiffOperator_smul P hP e A (β := fun _ => c) (differentiableAt_const c) hχ
  simp only [Frame.directionalDeriv, fderiv_const_apply, fderiv_fun_const, Pi.zero_apply,
    ContinuousLinearMap.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] at this
  exact this

theorem adjointChiralCodiffOperator_congr [Fact DeformationOperatorIsCovariantFirstOrder] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s)
    {χ χ' : RealFourSpace → DeformationTargetFiber r s V} {y : RealFourSpace} (hχ : DifferentiableAt ℝ χ y) (h : χ =ᶠ[𝓝 y] χ') :
    P.adjointChiralCodiffOperator e A χ y = P.adjointChiralCodiffOperator e A χ' y := by
  rw [adjointChiralCodiffOperator_eq_neg_firstOrderOperator P hP e A hχ, adjointChiralCodiffOperator_eq_neg_firstOrderOperator P hP e A (hχ.congr_of_eventuallyEq h.symm)]
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem adjointChiralCodiffOperator_zero [Fact DeformationOperatorIsCovariantFirstOrder] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) (y : RealFourSpace) :
    P.adjointChiralCodiffOperator e A (fun _ => (0 : DeformationTargetFiber r s V)) y = 0 := by
  rw [adjointChiralCodiffOperator_eq_neg_firstOrderOperator P hP e A (differentiableAt_const _)]
  simp [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]

theorem norm_adjointChiralCodiffOperator_sub_le [Fact DeformationOperatorIsCovariantFirstOrder] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (e e₀ : Frame) (A A₀ : GaugePotential r s)
    {χ : RealFourSpace → DeformationTargetFiber r s V} {y : RealFourSpace} (hχ : DifferentiableAt ℝ χ y) :
    ‖P.adjointChiralCodiffOperator e A χ y - P.adjointChiralCodiffOperator e₀ A₀ χ y‖ ≤
      symbolNormSum P * (‖fderiv ℝ χ y‖ * ‖e y - e₀ y‖ + ‖P.targetFiberConnection e A y - P.targetFiberConnection e₀ A₀ y‖ * ‖χ y‖) := by
  rw [adjointChiralCodiffOperator_eq_neg_firstOrderOperator P hP e A hχ, adjointChiralCodiffOperator_eq_neg_firstOrderOperator P hP e₀ A₀ hχ]
  simp only [covariantFirstOrderOperator, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  unfold symbolNormSum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have e1 : -P.adjointDeformationSymbol i (covariantDerivAlong e (P.targetFiberConnection e A) i χ y) - -P.adjointDeformationSymbol i (covariantDerivAlong e₀ (P.targetFiberConnection e₀ A₀) i χ y) =
      -P.adjointDeformationSymbol i (fderiv ℝ χ y ((e y - e₀ y) (EuclideanSpace.single i 1)) +
        (P.targetFiberConnection e A y i - P.targetFiberConnection e₀ A₀ y i) (χ y)) := by
    simp only [covariantDerivAlong, Frame.directionalDeriv, Frame.basisVector, ContinuousLinearMap.sub_apply, map_add, map_sub, map_neg]; abel
  rw [e1, norm_neg]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    simp
  · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact norm_le_pi_norm (P.targetFiberConnection e A y - P.targetFiberConnection e₀ A₀ y) i

section
variable [h : Fact FiberActionProperties] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary)
include h hP

theorem targetFiberAction_targetFiberAction_star {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (χ : DeformationTargetFiber r s V) :
    P.targetFiberAction k (P.targetFiberAction (star k) χ) = χ := by
  obtain ⟨h1, h2, -, -, -, -, -, h8, -⟩ := h.out r s V P (fun _ => 0) hP
  have e := (h8 k (star k)).2
  rw [Unitary.mul_star_self_of_mem hk, h2] at e
  have := congrArg (fun T : DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V => T χ) e
  simpa using this.symm

theorem norm_domainFiberAction {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (u : DeformationDomainFiber r s V) :
    ‖P.domainFiberAction k u‖ = ‖u‖ := by
  obtain ⟨-, -, -, -, -, -, -, -, h9⟩ := h.out r s V P (fun _ => 0) hP
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, (h9 k hk).1]

theorem inner_domainFiberAction {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (u v : DeformationDomainFiber r s V) :
    ⟪P.domainFiberAction k u, P.domainFiberAction k v⟫ = ⟪u, v⟫ := by
  obtain ⟨-, -, -, -, -, -, -, -, h9⟩ := h.out r s V P (fun _ => 0) hP
  exact (h9 k hk).1 u v

theorem inner_targetFiberAction_fst {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (χ χ' : DeformationTargetFiber r s V) :
    ⟪(P.targetFiberAction k χ).fst, (P.targetFiberAction k χ').fst⟫ = ⟪χ.fst, χ'.fst⟫ := by
  obtain ⟨-, -, -, -, -, -, -, -, h9⟩ := h.out r s V P (fun _ => 0) hP
  have := (h9 k hk).2.1 (orthogonalSumMk χ.fst 0) (orthogonalSumMk χ'.fst 0)
  simp only [QuaternionicRepresentation.targetFiberAction, orthogonalSumProd, orthogonalSumMk, orthogonalSumFst, orthogonalSumSnd, WithLp.prod_inner_apply, map_zero, inner_zero_left,
    add_zero, WithLp.fstL_apply, WithLp.sndL_apply] at this ⊢
  simpa using this

theorem inner_targetFiberAction_snd {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (χ χ' : DeformationTargetFiber r s V) :
    ⟪(P.targetFiberAction k χ).snd, (P.targetFiberAction k χ').snd⟫ = ⟪χ.snd, χ'.snd⟫ := by
  obtain ⟨-, -, -, -, -, -, -, -, h9⟩ := h.out r s V P (fun _ => 0) hP
  have := (h9 k hk).2.1 (orthogonalSumMk 0 χ.snd) (orthogonalSumMk 0 χ'.snd)
  simp only [QuaternionicRepresentation.targetFiberAction, orthogonalSumProd, orthogonalSumMk, orthogonalSumFst, orthogonalSumSnd, WithLp.prod_inner_apply, map_zero, inner_zero_left,
    zero_add, WithLp.fstL_apply, WithLp.sndL_apply] at this ⊢
  simpa using this

end
end BubbleRescaling
end MonopoleEquations
