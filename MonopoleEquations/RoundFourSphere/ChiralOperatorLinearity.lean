import MonopoleEquations.RoundFourSphere.ModuliChartStatements
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralOperator
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def negSumAdjointSymbolAction (P : QuaternionicRepresentation r s V) : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] V →L[ℝ] V :=
  -∑ i : Fin 4, ContinuousLinearMap.compL ℝ V V V (P.adjointSymbol i) ∘L (P.infinitesimalAction ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i)

theorem negSumAdjointSymbolAction_apply (P : QuaternionicRepresentation r s V) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (v : V) :
    negSumAdjointSymbolAction P a v = -∑ i, P.adjointSymbol i (P.infinitesimalAction (a i) v) := by
  simp [negSumAdjointSymbolAction, ContinuousLinearMap.sum_apply]

theorem chiralOperatorAdjoint_potential_add (P : QuaternionicRepresentation r s V) (e : Frame) (A a : GaugePotential r s) (Ψ : RealFourSpace → V) (x : RealFourSpace) :
    P.chiralOperatorAdjoint e (fun y => A y + a y) Ψ x = P.chiralOperatorAdjoint e A Ψ x + negSumAdjointSymbolAction P (a x) (Ψ x) := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.negativeSpinorConnection, negSumAdjointSymbolAction_apply, Pi.neg_apply, PiLp.add_apply, map_add,
    ContinuousLinearMap.add_apply, Finset.sum_add_distrib]
  abel

theorem chiralOperatorAdjoint_eq (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (Ψ : RealFourSpace → V) (x : RealFourSpace) :
    P.chiralOperatorAdjoint e A Ψ x = ∑ i, (-P.adjointSymbol i) (e.directionalDeriv i Ψ x) + (-∑ i, P.adjointSymbol i ∘L P.negativeSpinorConnection e A x i) (Ψ x) := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, Pi.neg_apply, map_add, Finset.sum_add_distrib,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    Finset.sum_neg_distrib, neg_add]

theorem chiralOperator_eq (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) (x : RealFourSpace) :
    P.chiralOperator e A Φ x = ∑ i, P.symbol i (e.directionalDeriv i Φ x) + (∑ i, P.symbol i ∘L P.positiveSpinorConnection e A x i) (Φ x) := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, map_add, Finset.sum_add_distrib,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]

theorem directionalDeriv_add (e : Frame) (i : Fin 4) (f g : RealFourSpace → V) (x : RealFourSpace) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : e.directionalDeriv i (f + g) x = e.directionalDeriv i f x + e.directionalDeriv i g x := by
  simp only [Frame.directionalDeriv]
  rw [fderiv_add hf hg]
  rfl

theorem directionalDeriv_smul (e : Frame) (i : Fin 4) (c : ℝ) (f : RealFourSpace → V) (x : RealFourSpace) (hf : DifferentiableAt ℝ f x) :
    e.directionalDeriv i (c • f) x = c • e.directionalDeriv i f x := by
  simp only [Frame.directionalDeriv]
  rw [fderiv_const_smul hf]
  rfl

theorem chiralOperatorAdjoint_add (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (f g : RealFourSpace → V) (x : RealFourSpace)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    P.chiralOperatorAdjoint e A (f + g) x = P.chiralOperatorAdjoint e A f x + P.chiralOperatorAdjoint e A g x := by
  simp only [chiralOperatorAdjoint_eq, directionalDeriv_add e _ f g x hf hg, map_add, Finset.sum_add_distrib, Pi.add_apply]
  abel

theorem chiralOperatorAdjoint_smul (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (c : ℝ) (f : RealFourSpace → V) (x : RealFourSpace)
    (hf : DifferentiableAt ℝ f x) : P.chiralOperatorAdjoint e A (c • f) x = c • P.chiralOperatorAdjoint e A f x := by
  simp only [chiralOperatorAdjoint_eq, directionalDeriv_smul e _ c f x hf, map_smul, Finset.smul_sum, Pi.smul_apply, smul_add]

theorem chiralOperator_add (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (f g : RealFourSpace → V) (x : RealFourSpace)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    P.chiralOperator e A (f + g) x = P.chiralOperator e A f x + P.chiralOperator e A g x := by
  simp only [chiralOperator_eq, directionalDeriv_add e _ f g x hf hg, map_add, Finset.sum_add_distrib, Pi.add_apply]
  abel

theorem chiralOperator_smul (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (c : ℝ) (f : RealFourSpace → V) (x : RealFourSpace)
    (hf : DifferentiableAt ℝ f x) : P.chiralOperator e A (c • f) x = c • P.chiralOperator e A f x := by
  simp only [chiralOperator_eq, directionalDeriv_smul e _ c f x hf, map_smul, Finset.smul_sum, Pi.smul_apply, smul_add]

end ChiralOperator
end MonopoleEquations

namespace MonopoleEquations
namespace ChiralOperator
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_symbol_add_inner_symbol_swap [Fact GaugeConnectionIdentities] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (i j : Fin 4) (v w : V) :
    ⟪P.symbol i v, P.symbol j w⟫ + ⟪P.symbol j v, P.symbol i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0 := by
  have hd := (Fact.out : GaugeConnectionIdentities).hasParallelAnticommutingSymbol (P := P) Frame.flat univ (0 : GaugePotential r s) hP
  rw [hd.inner_apply_eq_inner_adjoint i v, hd.inner_apply_eq_inner_adjoint j v, ← inner_add_right, hd.adjoint_comp_add_adjoint_comp i j w]
  split_ifs <;> simp [inner_smul_right]

theorem inner_neg_adjointSymbol_add_inner_swap [Fact GaugeConnectionIdentities] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (i j : Fin 4) (v w : V) :
    ⟪(-P.adjointSymbol i) v, (-P.adjointSymbol j) w⟫ + ⟪(-P.adjointSymbol j) v, (-P.adjointSymbol i) w⟫ = if i = j then 2 * ⟪v, w⟫ else 0 := by
  have hd := (Fact.out : GaugeConnectionIdentities).hasParallelAnticommutingSymbol (P := P) Frame.flat univ (0 : GaugePotential r s) hP
  simp only [ContinuousLinearMap.neg_apply, inner_neg_left, inner_neg_right, neg_neg]
  rw [← hd.inner_apply_eq_inner_adjoint j, ← hd.inner_apply_eq_inner_adjoint i, ← inner_add_left, hd.comp_adjoint_add_comp_adjoint j i v]
  by_cases h : i = j
  · subst h; simp [inner_smul_left]
  · rw [if_neg (Ne.symm h), if_neg h]; simp

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem differentiableAt_smoothSections {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}
    (u : κ.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) : DifferentiableAt ℝ (u.1 a) x :=
  ((u.2.1.1 a).contDiffAt ((𝒜.chart a).open_target.mem_nhds hx)).differentiableAt (by simp)

theorem compatibleMetric_smoothOperations [h : Fact HasSmoothOperations] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) : M.HasSmoothGaugeOperations 0 := h.out M 0 hP

theorem liftedPrincipalBundle_adjointCocycle_operations [h : Fact HasAssociatedBundleCocycles] (B : LiftedPrincipalBundle P 𝒜) (hP : P.IsQuaternionicUnitary) : B.HasOrthogonalAssociatedCocycles B.adjointCocycle := h.out B.adjointCocycle hP

theorem isAnticommutingSymbolOp_chiralOperatorAdjoint [Fact GaugeConnectionIdentities] [Fact HasSmoothOperations] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) {A : Fin 𝒜.numCharts → GaugePotential r s}
    (hA : M.IsConnection A) (Op : B.negativeActionCocycle.smoothSections →ₗ[ℝ] B.positiveActionCocycle.smoothSections)
    (hOp : ∀ u, 𝒜.EqOnTargets (Op u).1 fun a => P.chiralOperatorAdjoint (M.frame a) (A a) (u.1 a)) : IsAnticommutingSymbolOp M.frameGeometry Op := by
  refine ⟨fun i => -P.adjointSymbol i, fun a x => -∑ i, P.adjointSymbol i ∘L P.negativeSpinorConnection (M.frame a) (A a) x i, fun a => ?_,
    inner_neg_adjointSymbol_add_inner_swap hP, fun u a x hx => ?_⟩
  · have hc := (((compatibleMetric_smoothOperations M hP).negativeSpinorConnection_isMetricConnection hA).isMetricOn a).contDiffOn
    refine ContDiffOn.neg (ContDiffOn.sum fun i _ => ?_)
    exact (ContinuousLinearMap.compL ℝ V V V (P.adjointSymbol i)).contDiff.comp_contDiffOn (contDiffOn_pi.1 hc i)
  · rw [hOp u a hx]
    exact chiralOperatorAdjoint_eq P (M.frame a) (A a) (u.1 a) x

theorem isAnticommutingSymbolOp_chiralOperator [Fact GaugeConnectionIdentities] [Fact HasSmoothOperations] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) {A : Fin 𝒜.numCharts → GaugePotential r s}
    (hA : M.IsConnection A) (Op : B.positiveActionCocycle.smoothSections →ₗ[ℝ] B.negativeActionCocycle.smoothSections)
    (hOp : ∀ u, 𝒜.EqOnTargets (Op u).1 fun a => P.chiralOperator (M.frame a) (A a) (u.1 a)) : IsAnticommutingSymbolOp M.frameGeometry Op := by
  refine ⟨fun i => P.symbol i, fun a x => ∑ i, P.symbol i ∘L P.positiveSpinorConnection (M.frame a) (A a) x i, fun a => ?_,
    inner_symbol_add_inner_symbol_swap hP, fun u a x hx => ?_⟩
  · have hc := (((compatibleMetric_smoothOperations M hP).positiveSpinorConnection_isMetricConnection hA).isMetricOn a).contDiffOn
    refine ContDiffOn.sum fun i _ => ?_
    exact (ContinuousLinearMap.compL ℝ V V V (P.symbol i)).contDiff.comp_contDiffOn (contDiffOn_pi.1 hc i)
  · rw [hOp u a hx]
    exact chiralOperator_eq P (M.frame a) (A a) (u.1 a) x

theorem exists_chiralOperatorAdjoint_linearMap [Fact LocalOperatorsExist] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] [MeasurableSpace X] [BorelSpace X] (M : CompatibleMetric B)
    (hP : P.IsQuaternionicUnitary) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) :
    ∃ T : B.negativeActionCocycle.smoothSections →ₗ[ℝ] B.positiveActionCocycle.smoothSections, ∀ u, 𝒜.EqOnTargets (T u).1 fun a => P.chiralOperatorAdjoint (M.frame a) (A a) (u.1 a) := by
  have hB : B.HasOrthogonalAssociatedCocycles B.adjointCocycle := liftedPrincipalBundle_adjointCocycle_operations B hP
  refine ((Fact.out : LocalOperatorsExist) X 𝒜 V B.negativeActionCocycle hB.negativeActionCocycle_isOrthogonalCocycle V B.positiveActionCocycle hB.positiveActionCocycle_isOrthogonalCocycle).2.2.1 (fun u a => P.chiralOperatorAdjoint (M.frame a) (A a) (u a))
    (fun u => (compatibleMetric_smoothOperations M hP).isSmoothSection_chiralSpinorDeriv hA u.2.1) (fun u v a x hx => ?_) (fun c u a x hx => ?_)
  · simp only [Submodule.coe_add, Pi.add_apply]
    exact chiralOperatorAdjoint_add P _ _ _ _ x (differentiableAt_smoothSections u a x hx) (differentiableAt_smoothSections v a x hx)
  · simp only [Submodule.coe_smul, Pi.smul_apply]
    exact chiralOperatorAdjoint_smul P _ _ c _ x (differentiableAt_smoothSections u a x hx)

theorem exists_chiralOperator_linearMap [Fact LocalOperatorsExist] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] [MeasurableSpace X] [BorelSpace X] (M : CompatibleMetric B)
    (hP : P.IsQuaternionicUnitary) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) :
    ∃ T : B.positiveActionCocycle.smoothSections →ₗ[ℝ] B.negativeActionCocycle.smoothSections, ∀ u, 𝒜.EqOnTargets (T u).1 fun a => P.chiralOperator (M.frame a) (A a) (u.1 a) := by
  have hB : B.HasOrthogonalAssociatedCocycles B.adjointCocycle := liftedPrincipalBundle_adjointCocycle_operations B hP
  refine ((Fact.out : LocalOperatorsExist) X 𝒜 V B.positiveActionCocycle hB.positiveActionCocycle_isOrthogonalCocycle V B.negativeActionCocycle hB.negativeActionCocycle_isOrthogonalCocycle).2.2.1 (fun u a => P.chiralOperator (M.frame a) (A a) (u a))
    (fun u => (compatibleMetric_smoothOperations M hP).isSmoothSection_chiralOperator hA u.2.1) (fun u v a x hx => ?_) (fun c u a x hx => ?_)
  · simp only [Submodule.coe_add, Pi.add_apply]
    exact chiralOperator_add P _ _ _ _ x (differentiableAt_smoothSections u a x hx) (differentiableAt_smoothSections v a x hx)
  · simp only [Submodule.coe_smul, Pi.smul_apply]
    exact chiralOperator_smul P _ _ c _ x (differentiableAt_smoothSections u a x hx)
end

end ChiralOperator
end MonopoleEquations
