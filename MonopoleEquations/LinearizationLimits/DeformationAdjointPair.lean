import MonopoleEquations.LinearizationLimits.ConstantSymbolOperator
open scoped ContDiff Topology RealInnerProductSpace Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ShiftedInverseExistence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem isSmoothSection_and_eq_zero_of_not_mem {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (u : κ.smoothSections) :
    κ.IsSmoothSection u.1 ∧ ∀ a x, x ∉ 𝒜.chartTarget a → u.1 a x = 0 := u.2

theorem smoothSections_ext {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} {u v : κ.smoothSections}
    (h : 𝒜.EqOnTargets u.1 v.1) : u = v := by
  refine Subtype.ext (funext fun a => funext fun x => ?_)
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a hx
  · rw [(isSmoothSection_and_eq_zero_of_not_mem u).2 a x hx, (isSmoothSection_and_eq_zero_of_not_mem v).2 a x hx]

theorem isOpen_chartTarget (M : CompatibleMetric B) (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (M.frame_isSmoothOn a).isOpen

theorem differentiableAt_smoothSections_apply {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (M : CompatibleMetric B)
    (u : κ.smoothSections) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : DifferentiableAt ℝ (u.1 a) x :=
  (((isSmoothSection_and_eq_zero_of_not_mem u).1.1 a).differentiableOn (by simp)).differentiableAt ((isOpen_chartTarget M a).mem_nhds hx)

theorem eventuallyEq_of_eqOn_chartTarget (M : CompatibleMetric B) {W : Type} {f g : RealFourSpace → W} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a)
    (h : ∀ y ∈ 𝒜.chartTarget a, f y = g y) : f =ᶠ[𝓝 x] g :=
  Filter.eventually_of_mem ((isOpen_chartTarget M a).mem_nhds hx) h

theorem shiftedCompositeOperatorInverse_eq_of_unique (M : CompatibleMetric B) {m : ℝ} {A : Fin 𝒜.numCharts → GaugePotential r s} {f' u : 𝒜.LocalFamily (DeformationDomainFiber r s V)}
    (h : ∀ v, M.IsShiftedCompositeOperatorSolution m A f' v ↔ v = u) : M.shiftedCompositeOperatorInverse m A f' = u :=
  (h _).1 (Classical.epsilon_spec ⟨u, (h u).2 rfl⟩)

section
variable [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact LocalOperatorsExist] [Fact FirstOrderSymmetricIsElliptic] [Fact ExistsEllipticResolvent] [Fact ExistsCoordinateScale] [Fact IntegralPropertiesHold]
  (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary)
include hP

theorem isSmooth_deformationZeroOrderPart {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) : 𝒜.IsSmooth fun a x => deformationZeroOrderPart P (M.frame a) (A a) x := by
  intro a
  have hΓ := (((Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP).2.2.1 (M.frame a) (𝒜.chartTarget a) (A a) (M.frame_isSmoothOn a)
    (hA.smooth a)).2.1.contDiffOn
  exact ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_pi.1 hΓ i)

theorem isSmooth_adjointZeroOrderPart {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) : 𝒜.IsSmooth fun a x => adjointZeroOrderPart P (M.frame a) (A a) x := by
  intro a
  have hΓ := (((Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP).2.2.1 (M.frame a) (𝒜.chartTarget a) (A a) (M.frame_isSmoothOn a)
    (hA.smooth a)).2.2.contDiffOn
  exact ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_pi.1 hΓ i)

theorem exists_deformationOperator_adjoint_pair {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) :
    ∃ (Dp : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.negativeFieldCocycle.smoothSections) (Dm : B.negativeFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections),
      (∀ u, 𝒜.EqOnTargets (Dp u).1 (M.localDeformationOperator A u.1)) ∧ (∀ u, 𝒜.EqOnTargets (Dm u).1 (M.localDeformationAdjoint A u.1)) ∧
      IsAnticommutingSymbolOp M.frameGeometry Dp ∧ IsAnticommutingSymbolOp M.frameGeometry Dm ∧ ∀ u v, M.l2Inner (Dp u).1 v.1 = M.l2Inner u.1 (Dm v).1 := by
  obtain ⟨hvp, hvm, -, -, -, -, -, -, hG⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  obtain ⟨-, -, hsp, hsm, hadj⟩ := hG A hA
  have hMeas := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  obtain ⟨Dp, hDp⟩ := ((Fact.out : LocalOperatorsExist) X 𝒜 (DeformationDomainFiber r s V) B.positiveFieldCocycle hvp (DeformationTargetFiber r s V) B.negativeFieldCocycle hvm).2.2.1
    (M.localDeformationOperator A) (fun u => hsp u.1 (isSmoothSection_and_eq_zero_of_not_mem u).1) (fun u v a x hx => by
      show P.unperturbedDeformationOperator (M.frame a) (A a) (fun y => u.1 a y + v.1 a y) x =
        P.unperturbedDeformationOperator (M.frame a) (A a) (u.1 a) x + P.unperturbedDeformationOperator (M.frame a) (A a) (v.1 a) x
      have huv : DifferentiableAt ℝ (fun y => u.1 a y + v.1 a y) x := (differentiableAt_smoothSections_apply M u hx).add (differentiableAt_smoothSections_apply M v hx)
      rw [deformationOperator_eq_constantSymbolOperator hP _ _ huv, deformationOperator_eq_constantSymbolOperator hP _ _ (differentiableAt_smoothSections_apply M u hx),
        deformationOperator_eq_constantSymbolOperator hP _ _ (differentiableAt_smoothSections_apply M v hx), constantSymbolOperator_add _ _ _ (differentiableAt_smoothSections_apply M u hx) (differentiableAt_smoothSections_apply M v hx)])
    (fun c u a x hx => by
      show P.unperturbedDeformationOperator (M.frame a) (A a) (fun y => c • u.1 a y) x = c • P.unperturbedDeformationOperator (M.frame a) (A a) (u.1 a) x
      have hcu : DifferentiableAt ℝ (fun y => c • u.1 a y) x := (differentiableAt_smoothSections_apply M u hx).const_smul c
      rw [deformationOperator_eq_constantSymbolOperator hP _ _ hcu, deformationOperator_eq_constantSymbolOperator hP _ _ (differentiableAt_smoothSections_apply M u hx),
        constantSymbolOperator_smul _ _ _ (differentiableAt_smoothSections_apply M u hx)])
  obtain ⟨Dm, hDm⟩ := ((Fact.out : LocalOperatorsExist) X 𝒜 (DeformationTargetFiber r s V) B.negativeFieldCocycle hvm (DeformationDomainFiber r s V) B.positiveFieldCocycle hvp).2.2.1
    (M.localDeformationAdjoint A) (fun u => hsm u.1 (isSmoothSection_and_eq_zero_of_not_mem u).1) (fun u v a x hx => by
      show P.adjointChiralCodiffOperator (M.frame a) (A a) (fun y => u.1 a y + v.1 a y) x =
        P.adjointChiralCodiffOperator (M.frame a) (A a) (u.1 a) x + P.adjointChiralCodiffOperator (M.frame a) (A a) (v.1 a) x
      have huv : DifferentiableAt ℝ (fun y => u.1 a y + v.1 a y) x := (differentiableAt_smoothSections_apply M u hx).add (differentiableAt_smoothSections_apply M v hx)
      rw [adjointChiralCodiffOperator_eq_constantSymbolOperator hP _ _ huv, adjointChiralCodiffOperator_eq_constantSymbolOperator hP _ _ (differentiableAt_smoothSections_apply M u hx),
        adjointChiralCodiffOperator_eq_constantSymbolOperator hP _ _ (differentiableAt_smoothSections_apply M v hx), constantSymbolOperator_add _ _ _ (differentiableAt_smoothSections_apply M u hx) (differentiableAt_smoothSections_apply M v hx)])
    (fun c u a x hx => by
      show P.adjointChiralCodiffOperator (M.frame a) (A a) (fun y => c • u.1 a y) x = c • P.adjointChiralCodiffOperator (M.frame a) (A a) (u.1 a) x
      have hcu : DifferentiableAt ℝ (fun y => c • u.1 a y) x := (differentiableAt_smoothSections_apply M u hx).const_smul c
      rw [adjointChiralCodiffOperator_eq_constantSymbolOperator hP _ _ hcu, adjointChiralCodiffOperator_eq_constantSymbolOperator hP _ _ (differentiableAt_smoothSections_apply M u hx),
        constantSymbolOperator_smul _ _ _ (differentiableAt_smoothSections_apply M u hx)])
  refine ⟨Dp, Dm, hDp, hDm, ⟨P.deformationSymbol, fun a x => deformationZeroOrderPart P (M.frame a) (A a) x, isSmooth_deformationZeroOrderPart M hP hA, inner_deformationSymbol_add_inner_swap hP,
    fun u a x hx => ?_⟩, ⟨fun i => -P.adjointDeformationSymbol i, fun a x => adjointZeroOrderPart P (M.frame a) (A a) x, isSmooth_adjointZeroOrderPart M hP hA, inner_neg_adjointDeformationSymbol_add_inner_swap hP,
    fun u a x hx => ?_⟩, fun u v => ?_⟩
  · rw [hDp u a hx]; exact deformationOperator_eq_constantSymbolOperator hP _ _ (differentiableAt_smoothSections_apply M u hx)
  · rw [hDm u a hx]; exact adjointChiralCodiffOperator_eq_constantSymbolOperator hP _ _ (differentiableAt_smoothSections_apply M u hx)
  · have h1 : M.l2Inner (Dp u).1 v.1 = M.l2Inner (M.localDeformationOperator A u.1) v.1 :=
      hMeas.integral_congr fun a x hx => by simp only [hDp u a hx]
    have h2 : M.l2Inner u.1 (Dm v).1 = M.l2Inner u.1 (M.localDeformationAdjoint A v.1) :=
      hMeas.integral_congr fun a x hx => by simp only [hDm v a hx]
    rw [h1, h2, hadj u.1 v.1 (isSmoothSection_and_eq_zero_of_not_mem u).1 (isSmoothSection_and_eq_zero_of_not_mem v).1]

end
end ShiftedInverseExistence
end MonopoleEquations
