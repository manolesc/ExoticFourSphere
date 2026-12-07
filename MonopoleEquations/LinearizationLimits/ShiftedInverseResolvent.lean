import MonopoleEquations.LinearizationLimits.DeformationAdjointPair
open scoped ContDiff Topology RealInnerProductSpace Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ShiftedInverseExistence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

section
variable [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact LocalOperatorsExist] [Fact FirstOrderSymmetricIsElliptic] [Fact ExistsEllipticResolvent] [Fact ExistsCoordinateScale] [Fact IntegralPropertiesHold]
  (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary)
include hP

theorem adjoint_comp_deformationOperator_apply {A : Fin 𝒜.numCharts → GaugePotential r s} {Dp : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.negativeFieldCocycle.smoothSections} {Dm : B.negativeFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections}
    (hdp : ∀ u, 𝒜.EqOnTargets (Dp u).1 (M.localDeformationOperator A u.1)) (hdm : ∀ u, 𝒜.EqOnTargets (Dm u).1 (M.localDeformationAdjoint A u.1))
    (u : B.positiveFieldCocycle.smoothSections) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    (Dm (Dp u)).1 a x = P.adjointChiralCodiffOperator (M.frame a) (A a) (P.unperturbedDeformationOperator (M.frame a) (A a) (u.1 a)) x := by
  rw [hdm (Dp u) a hx]
  exact adjointChiralCodiffOperator_congr_of_eventuallyEq hP _ _ (differentiableAt_smoothSections_apply M (Dp u) hx) (eventuallyEq_of_eqOn_chartTarget M hx fun y hy => hdp u a hy)

theorem isShiftedCompositeOperatorSolution_iff_eq_resolvent {m : ℝ} {A : Fin 𝒜.numCharts → GaugePotential r s} {Dp : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.negativeFieldCocycle.smoothSections}
    {Dm : B.negativeFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections} {T : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections}
    (hdp : ∀ u, 𝒜.EqOnTargets (Dp u).1 (M.localDeformationOperator A u.1)) (hdm : ∀ u, 𝒜.EqOnTargets (Dm u).1 (M.localDeformationAdjoint A u.1))
    (hl : ∀ u, T (m • u + Dm (Dp u)) = u) (hr : ∀ f, m • T f + Dm (Dp (T f)) = f)
    (f : B.positiveFieldCocycle.smoothSections) (f' : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (hf : 𝒜.EqOnTargets f' f.1) (v : 𝒜.LocalFamily (DeformationDomainFiber r s V)) :
    M.IsShiftedCompositeOperatorSolution m A f' v ↔ v = (T f).1 := by
  constructor
  · rintro ⟨hv, heq⟩
    obtain ⟨w, rfl⟩ : ∃ w : B.positiveFieldCocycle.smoothSections, w.1 = v := ⟨⟨v, hv⟩, rfl⟩
    have h : m • w + Dm (Dp w) = f := smoothSections_ext fun a x hx => by
      simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply]
      rw [adjoint_comp_deformationOperator_apply M hP hdp hdm w a hx, ← hf a hx]
      exact heq a x hx
    have h2 := hl w
    rw [h] at h2
    rw [h2]
  · rintro rfl
    refine ⟨(T f).2, fun a x hx => ?_⟩
    rw [← adjoint_comp_deformationOperator_apply M hP hdp hdm (T f) a hx, hf a hx]
    have h := congrArg (fun w : B.positiveFieldCocycle.smoothSections => w.1 a x) (hr f)
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply] at h
    exact h

theorem exists_realizesOperatorsAndResolvent_elliptic {m : ℝ} (hm : 0 < m) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) :
    ∃ Dp Dm T, M.RealizesOperatorsAndResolvent m A Dp Dm T ∧ IsAnticommutingSymbolOp M.frameGeometry Dp ∧ IsAnticommutingSymbolOp M.frameGeometry Dm ∧
    ∀ (σ : InnerProductScale B.positiveFieldCocycle.smoothSections) (σ' : InnerProductScale B.negativeFieldCocycle.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → ZerothInnerEqIntegral M.frameGeometry σ → ZerothInnerEqIntegral M.frameGeometry σ' →
      σ.IsAdmissible ∧ σ'.IsAdmissible ∧ InnerProductScale.IsElliptic σ σ' Dp Dm ∧ (∀ k, σ.IsBoundedLinear σ k (k + 2) T) ∧ InnerProductScale.IsOrderZeroWithAdjoint σ σ T T ∧
      InnerProductScale.IsOrderZeroWithAdjoint σ' σ (T ∘ₗ Dm) (Dp ∘ₗ T) ∧
      ∀ f, m * σ.levelNorm 0 (T f) ≤ σ.levelNorm 0 f ∧ m * σ'.levelNorm 0 (Dp (T f)) ^ 2 ≤ σ.levelNorm 0 f ^ 2 := by
  obtain ⟨Dp, Dm, hdp, hdm, hDp, hDm, hadj⟩ := exists_deformationOperator_adjoint_pair M hP hA
  obtain ⟨hvp, hvm, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  have hres : ∀ (σ : InnerProductScale B.positiveFieldCocycle.smoothSections) (σ' : InnerProductScale B.negativeFieldCocycle.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → ZerothInnerEqIntegral M.frameGeometry σ →
      ZerothInnerEqIntegral M.frameGeometry σ' → σ.IsAdmissible ∧ σ'.IsAdmissible ∧ InnerProductScale.IsElliptic σ σ' Dp Dm ∧ ∃ T : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections,
        (∀ u, T (m • u + Dm (Dp u)) = u) ∧ (∀ f, m • T f + Dm (Dp (T f)) = f) ∧
        (∀ k, σ.IsBoundedLinear σ k (k + 2) T) ∧ InnerProductScale.IsOrderZeroWithAdjoint σ σ T T ∧ InnerProductScale.IsOrderZeroWithAdjoint σ' σ (T ∘ₗ Dm) (Dp ∘ₗ T) ∧
        ∀ f, m * σ.levelNorm 0 (T f) ≤ σ.levelNorm 0 f ∧ m * σ'.levelNorm 0 (Dp (T f)) ^ 2 ≤ σ.levelNorm 0 f ^ 2 := by
    intro σ σ' hc hc' hl hl'
    have hsc : ∀ u v, σ'.innerForm 0 (Dp u) v = σ.innerForm 0 u (Dm v) := fun u v => by
      rw [hl', hl]; exact hadj u v
    obtain ⟨g, g', ell, -⟩ := (Fact.out : FirstOrderSymmetricIsElliptic) X 𝒜 _ B.positiveFieldCocycle hvp _ B.negativeFieldCocycle hvm M.frameGeometry σ σ' hc hc' hl hl'
      Dp Dm hDp hDm hsc
    exact ⟨g, g', ell, ((Fact.out : ExistsEllipticResolvent) _ σ _ σ' Dp Dm m g g' ell hm).2⟩
  obtain ⟨σ0, hc0, hl0⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ B.positiveFieldCocycle hvp).1 M.frameGeometry
  obtain ⟨σ0', hc0', hl0'⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ B.negativeFieldCocycle hvm).1 M.frameGeometry
  obtain ⟨-, -, -, T, hl, hr, -⟩ := hres σ0 σ0' hc0 hc0' hl0 hl0'
  have huniq : ∀ T' : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections, (∀ f, m • T' f + Dm (Dp (T' f)) = f) → T' = T :=
    fun T' hr' => LinearMap.ext fun f => by
      have h := hl (T' f)
      rw [hr' f] at h
      exact h.symm
  refine ⟨Dp, Dm, T, ⟨hdp, hdm, fun f f' hf => shiftedCompositeOperatorInverse_eq_of_unique M (isShiftedCompositeOperatorSolution_iff_eq_resolvent M hP hdp hdm hl hr f f' hf), hl, hr⟩,
    hDp, hDm, fun σ σ' hc hc' hl1 hl1' => ?_⟩
  obtain ⟨g, g', ell, T1, -, hr1, h1, h2, h3, h4⟩ := hres σ σ' hc hc' hl1 hl1'
  obtain rfl := huniq T1 hr1
  exact ⟨g, g', ell, h1, h2, h3, h4⟩

end
end ShiftedInverseExistence
end MonopoleEquations
