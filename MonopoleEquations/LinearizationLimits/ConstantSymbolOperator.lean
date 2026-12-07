import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ShiftedInverseExistence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

def constantSymbolOperator (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (b : W →L[ℝ] W') (u : RealFourSpace → W) (x : RealFourSpace) : W' :=
  ∑ i, γ i (e.directionalDeriv i u x) + b (u x)

theorem firstOrderOperator_eq_constantSymbolOperator (e : Frame) (Γ : Connection W) (γ : Fin 4 → W →L[ℝ] W') (u : RealFourSpace → W) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ u x = constantSymbolOperator e γ (∑ i, γ i ∘L Γ x i) u x := by
  simp [covariantFirstOrderOperator, covariantDerivAlong, constantSymbolOperator, map_add, Finset.sum_add_distrib, ContinuousLinearMap.sum_apply]

theorem neg_firstOrderOperator_eq_constantSymbolOperator (e : Frame) (Γ : Connection W) (γ : Fin 4 → W →L[ℝ] W') (u : RealFourSpace → W) (x : RealFourSpace) :
    -covariantFirstOrderOperator e Γ γ u x = constantSymbolOperator e (fun i => -γ i) (∑ i, (-γ i) ∘L Γ x i) u x := by
  simp [covariantFirstOrderOperator, covariantDerivAlong, constantSymbolOperator, map_add, Finset.sum_add_distrib, ContinuousLinearMap.sum_apply]
  abel

theorem constantSymbolOperator_add (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (b : W →L[ℝ] W') {u v : RealFourSpace → W} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    constantSymbolOperator e γ b (fun y => u y + v y) x = constantSymbolOperator e γ b u x + constantSymbolOperator e γ b v x := by
  simp only [constantSymbolOperator, Frame.directionalDeriv, fderiv_fun_add hu hv, ContinuousLinearMap.add_apply, map_add,
    Finset.sum_add_distrib]
  abel

theorem constantSymbolOperator_smul (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (b : W →L[ℝ] W') {u : RealFourSpace → W} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) (c : ℝ) :
    constantSymbolOperator e γ b (fun y => c • u y) x = c • constantSymbolOperator e γ b u x := by
  simp only [constantSymbolOperator, Frame.directionalDeriv, fderiv_fun_const_smul hu c, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    map_smul, smul_add, Finset.smul_sum]

theorem constantSymbolOperator_congr_of_eventuallyEq (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (b : W →L[ℝ] W') {u v : RealFourSpace → W} {x : RealFourSpace}
    (h : u =ᶠ[𝓝 x] v) : constantSymbolOperator e γ b u x = constantSymbolOperator e γ b v x := by
  simp only [constantSymbolOperator, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

def deformationZeroOrderPart (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : DeformationDomainFiber r s V →L[ℝ] DeformationTargetFiber r s V :=
  ∑ i, P.deformationSymbol i ∘L P.domainFiberConnection e A x i
def adjointZeroOrderPart (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : DeformationTargetFiber r s V →L[ℝ] DeformationDomainFiber r s V :=
  ∑ i, (-P.adjointDeformationSymbol i) ∘L P.targetFiberConnection e A x i

section
variable [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary)
include hP

theorem deformationOperator_eq_constantSymbolOperator (e : Frame) (A : GaugePotential r s) {u : RealFourSpace → DeformationDomainFiber r s V} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x) :
    P.unperturbedDeformationOperator e A u x = constantSymbolOperator e P.deformationSymbol (deformationZeroOrderPart P e A x) u x := by
  rw [((Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP).1 e A u x hu, firstOrderOperator_eq_constantSymbolOperator]; rfl

theorem adjointChiralCodiffOperator_eq_constantSymbolOperator (e : Frame) (A : GaugePotential r s) {u : RealFourSpace → DeformationTargetFiber r s V} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x) :
    P.adjointChiralCodiffOperator e A u x = constantSymbolOperator e (fun i => -P.adjointDeformationSymbol i) (adjointZeroOrderPart P e A x) u x := by
  rw [((Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP).2.1 e A u x hu, neg_firstOrderOperator_eq_constantSymbolOperator]; rfl

theorem adjointChiralCodiffOperator_congr_of_eventuallyEq (e : Frame) (A : GaugePotential r s) {u v : RealFourSpace → DeformationTargetFiber r s V} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x)
    (h : u =ᶠ[𝓝 x] v) : P.adjointChiralCodiffOperator e A u x = P.adjointChiralCodiffOperator e A v x := by
  rw [adjointChiralCodiffOperator_eq_constantSymbolOperator hP e A hu, adjointChiralCodiffOperator_eq_constantSymbolOperator hP e A (hu.congr_of_eventuallyEq h.symm), constantSymbolOperator_congr_of_eventuallyEq _ _ _ h]

theorem deformationOperator_congr_of_potential_apply_eq (e : Frame) (A A' : GaugePotential r s) (u : RealFourSpace → DeformationDomainFiber r s V) {x : RealFourSpace} (h : A' x = A x) :
    P.unperturbedDeformationOperator e A' u x = P.unperturbedDeformationOperator e A u x := by
  obtain ⟨-, -, -, h4, ⟨Lp, Lm, Cp, Cm, -, hC⟩, -⟩ := (Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP
  have hA : A' = A + (A' - A) := by abel
  conv_lhs => rw [hA]
  rw [(h4 e A (A' - A) x).2.1 u]
  have h0 : (A' - A) x = 0 := by simp [h]
  rw [h0, ← (hC 0).1, map_zero]; simp

theorem adjointChiralCodiffOperator_congr_of_potential_apply_eq (e : Frame) (A A' : GaugePotential r s) (u : RealFourSpace → DeformationTargetFiber r s V) {x : RealFourSpace} (h : A' x = A x) :
    P.adjointChiralCodiffOperator e A' u x = P.adjointChiralCodiffOperator e A u x := by
  obtain ⟨-, -, -, h4, ⟨Lp, Lm, Cp, Cm, -, hC⟩, -⟩ := (Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP
  have hA : A' = A + (A' - A) := by abel
  conv_lhs => rw [hA]
  rw [(h4 e A (A' - A) x).2.2 u]
  have h0 : (A' - A) x = 0 := by simp [h]
  rw [h0, ← (hC 0).2, map_zero]; simp

theorem hasParallelAnticommutingSymbol_flat : HasParallelAnticommutingSymbol Frame.flat ∅ (P.domainFiberConnection Frame.flat 0) (P.targetFiberConnection Frame.flat 0) P.deformationSymbol P.adjointDeformationSymbol :=
  (((Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP).2.2.1 Frame.flat ∅ 0
    ⟨isOpen_empty, contDiffOn_empty, fun _ hx => hx.elim⟩ contDiffOn_empty).1

theorem inner_deformationSymbol_add_inner_swap : ∀ i j (v w : DeformationDomainFiber r s V), ⟪P.deformationSymbol i v, P.deformationSymbol j w⟫ + ⟪P.deformationSymbol j v, P.deformationSymbol i w⟫ =
    if i = j then 2 * ⟪v, w⟫ else 0 := by
  intro i j v w
  have hD := hasParallelAnticommutingSymbol_flat hP
  rw [hD.inner_apply_eq_inner_adjoint i v (P.deformationSymbol j w), hD.inner_apply_eq_inner_adjoint j v (P.deformationSymbol i w), ← inner_add_right, hD.adjoint_comp_add_adjoint_comp i j w]
  split_ifs
  · rw [real_inner_smul_right]
  · rw [inner_zero_right]

theorem inner_neg_adjointDeformationSymbol_add_inner_swap : ∀ i j (v w : DeformationTargetFiber r s V), ⟪-P.adjointDeformationSymbol i v, -P.adjointDeformationSymbol j w⟫ + ⟪-P.adjointDeformationSymbol j v, -P.adjointDeformationSymbol i w⟫ =
    if i = j then 2 * ⟪v, w⟫ else 0 := by
  intro i j v w
  have hD := hasParallelAnticommutingSymbol_flat hP
  rw [inner_neg_neg, inner_neg_neg, ← hD.inner_apply_eq_inner_adjoint j (P.adjointDeformationSymbol i v) w, ← hD.inner_apply_eq_inner_adjoint i (P.adjointDeformationSymbol j v) w,
    ← inner_add_left, hD.comp_adjoint_add_comp_adjoint j i v]
  by_cases h : i = j
  · subst h; rw [if_pos rfl, if_pos rfl, real_inner_smul_left]
  · rw [if_neg (Ne.symm h), if_neg h, inner_zero_left]

end

theorem deformationOperator_orthogonalSumMk_zero_snd (e : Frame) (A : GaugePotential r s) (u : RealFourSpace → DeformationDomainFiber r s V) (x : RealFourSpace) :
    P.unperturbedDeformationOperator e A (fun y => orthogonalSumMk 0 (u y).snd) x = orthogonalSumMk 0 (P.unperturbedDeformationOperator e A u x).snd := by
  simp [QuaternionicRepresentation.unperturbedDeformationOperator, orthogonalSumMk, QuaternionicRepresentation.chiralOperator, QuaternionicRepresentation.chiralOperatorAdjoint, QuaternionicRepresentation.codiffSelfDualAdjoint, codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]
theorem deformationOperator_orthogonalSumMk_fst_zero (e : Frame) (A : GaugePotential r s) (u : RealFourSpace → DeformationDomainFiber r s V) (x : RealFourSpace) :
    P.unperturbedDeformationOperator e A (fun y => orthogonalSumMk (u y).fst 0) x = orthogonalSumMk (P.unperturbedDeformationOperator e A u x).fst 0 := by
  simp [QuaternionicRepresentation.unperturbedDeformationOperator, orthogonalSumMk, QuaternionicRepresentation.chiralOperator, QuaternionicRepresentation.chiralOperatorAdjoint, QuaternionicRepresentation.codiffSelfDualAdjoint, codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]
theorem adjointChiralCodiffOperator_orthogonalSumMk_zero_snd (e : Frame) (A : GaugePotential r s) (u : RealFourSpace → DeformationTargetFiber r s V) (x : RealFourSpace) :
    P.adjointChiralCodiffOperator e A (fun y => orthogonalSumMk 0 (u y).snd) x = orthogonalSumMk 0 (P.adjointChiralCodiffOperator e A u x).snd := by
  simp [QuaternionicRepresentation.adjointChiralCodiffOperator, orthogonalSumMk, QuaternionicRepresentation.chiralOperator, QuaternionicRepresentation.chiralOperatorAdjoint, QuaternionicRepresentation.codiffSelfDualAdjoint, codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]
theorem adjointChiralCodiffOperator_orthogonalSumMk_fst_zero (e : Frame) (A : GaugePotential r s) (u : RealFourSpace → DeformationTargetFiber r s V) (x : RealFourSpace) :
    P.adjointChiralCodiffOperator e A (fun y => orthogonalSumMk (u y).fst 0) x = orthogonalSumMk (P.adjointChiralCodiffOperator e A u x).fst 0 := by
  simp [QuaternionicRepresentation.adjointChiralCodiffOperator, orthogonalSumMk, QuaternionicRepresentation.chiralOperator, QuaternionicRepresentation.chiralOperatorAdjoint, QuaternionicRepresentation.codiffSelfDualAdjoint, codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]

end ShiftedInverseExistence
end MonopoleEquations
