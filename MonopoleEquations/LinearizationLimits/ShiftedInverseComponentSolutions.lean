import MonopoleEquations.LinearizationLimits.ShiftedInverseResolvent
open scoped ContDiff Topology RealInnerProductSpace Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ShiftedInverseExistence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem smul_orthogonalSumMk_zero_snd_add (w w' : DeformationDomainFiber r s V) (m : ℝ) :
    m • (orthogonalSumMk 0 w.snd : DeformationDomainFiber r s V) + orthogonalSumMk 0 w'.snd = orthogonalSumMk 0 (m • w + w').snd := by
  simp only [orthogonalSumMk, ← WithLp.toLp_smul, ← WithLp.toLp_add, Prod.smul_mk, Prod.mk_add_mk, smul_zero,
    add_zero]; rfl
theorem smul_orthogonalSumMk_fst_zero_add (w w' : DeformationDomainFiber r s V) (m : ℝ) :
    m • (orthogonalSumMk w.fst 0 : DeformationDomainFiber r s V) + orthogonalSumMk w'.fst 0 = orthogonalSumMk (m • w + w').fst 0 := by
  simp only [orthogonalSumMk, ← WithLp.toLp_smul, ← WithLp.toLp_add, Prod.smul_mk, Prod.mk_add_mk, smul_zero,
    add_zero]; rfl
theorem orthogonalSumMk_zero_snd_eq_of_fst_eq_zero (w : DeformationDomainFiber r s V) (h : w.fst = 0) : (orthogonalSumMk 0 w.snd : DeformationDomainFiber r s V) = w := by
  rw [← h]; rfl
theorem orthogonalSumMk_fst_zero_eq_of_snd_eq_zero (w : DeformationDomainFiber r s V) (h : w.snd = 0) : (orthogonalSumMk w.fst 0 : DeformationDomainFiber r s V) = w := by
  rw [← h]; rfl

theorem mul_levelNorm_sq_le_of_adjoint_bound {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    (σ : InnerProductScale S) (σ' : InnerProductScale S') (T : S →ₗ[ℝ] S) (Dm : S' →ₗ[ℝ] S) (Dp : S →ₗ[ℝ] S') {m : ℝ}
    (hm : 0 < m) (hadj : InnerProductScale.IsOrderZeroWithAdjoint σ' σ (T ∘ₗ Dm) (Dp ∘ₗ T))
    (hb : ∀ f, m * σ'.levelNorm 0 (Dp (T f)) ^ 2 ≤ σ.levelNorm 0 f ^ 2) (χ : S') :
    m * σ.levelNorm 0 (T (Dm χ)) ^ 2 ≤ σ'.levelNorm 0 χ ^ 2 := by
  have h1 : σ.innerForm 0 (T (Dm χ)) (T (Dm χ)) = σ'.innerForm 0 χ (Dp (T (T (Dm χ)))) := hadj.inner_apply_eq_inner_adjoint χ (T (Dm χ))
  have h2 : m * σ'.innerForm 0 (Dp (T (T (Dm χ)))) (Dp (T (T (Dm χ)))) ≤ σ.innerForm 0 (T (Dm χ)) (T (Dm χ)) := by
    have := hb (T (Dm χ))
    rwa [InnerProductScale.levelNorm, InnerProductScale.levelNorm, Real.sq_sqrt (σ'.inner_zero_self_nonneg _), Real.sq_sqrt (σ.inner_zero_self_nonneg _)] at this
  have h3 := σ'.inner_zero_self_nonneg (χ - m • Dp (T (T (Dm χ))))
  have h4 : σ'.innerForm 0 (χ - m • Dp (T (T (Dm χ)))) (χ - m • Dp (T (T (Dm χ)))) =
      σ'.innerForm 0 χ χ - 2 * m * σ'.innerForm 0 χ (Dp (T (T (Dm χ)))) +
        m ^ 2 * σ'.innerForm 0 (Dp (T (T (Dm χ)))) (Dp (T (T (Dm χ)))) := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [σ'.inner_symm 0 (Dp (T (T (Dm χ)))) χ]; ring
  have h5 := mul_le_mul_of_nonneg_left h2 hm.le
  rw [InnerProductScale.levelNorm, InnerProductScale.levelNorm, Real.sq_sqrt (σ.inner_zero_self_nonneg _), Real.sq_sqrt (σ'.inner_zero_self_nonneg _)]
  nlinarith [h1, h3, h4, h5]

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem l2NormSq_eq_levelNorm_zero_sq (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}
    {σ : InnerProductScale κ.smoothSections} (hl : ZerothInnerEqIntegral M.frameGeometry σ) (u : κ.smoothSections) : M.l2NormSq u.1 = σ.levelNorm 0 u ^ 2 := by
  unfold CompatibleMetric.l2NormSq InnerProductScale.levelNorm
  rw [Real.sq_sqrt (σ.inner_zero_self_nonneg u), hl u u]
  simp only [real_inner_self_eq_norm_sq]

section
variable [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact LocalOperatorsExist] [Fact FirstOrderSymmetricIsElliptic] [Fact ExistsEllipticResolvent] [Fact ExistsCoordinateScale] [Fact IntegralPropertiesHold]
  [Fact HasSmoothSectionCalculus] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary)
include hP

theorem eq_inverse_and_isSmoothSection_of_solution {m : ℝ} {A : Fin 𝒜.numCharts → GaugePotential r s} {Dp : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.negativeFieldCocycle.smoothSections}
    {Dm : B.negativeFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections} {T : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections} (hO : M.RealizesOperatorsAndResolvent m A Dp Dm T)
    {f u : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (h : M.IsShiftedCompositeOperatorSolution m A f u) : u = M.shiftedCompositeOperatorInverse m A f ∧ B.positiveFieldCocycle.IsSmoothSection f := by
  obtain ⟨hv, heq⟩ := h
  obtain ⟨w, rfl⟩ : ∃ w : B.positiveFieldCocycle.smoothSections, w.1 = u := ⟨⟨u, hv⟩, rfl⟩
  have hf : 𝒜.EqOnTargets f (m • w + Dm (Dp w)).1 := fun a x hx => by
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply]
    rw [adjoint_comp_deformationOperator_apply M hP hO.deformation_eqOn hO.adjoint_eqOn w a hx]
    exact (heq a x hx).symm
  refine ⟨?_, ((@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle).isSmoothSection_congr (isSmoothSection_and_eq_zero_of_not_mem _).1 hf⟩
  rw [hO.resolvent_eq _ f hf, hO.left_inv w]

theorem isShiftedCompositeOperatorSolution_congr {m : ℝ} {A A' : Fin 𝒜.numCharts → GaugePotential r s} {Dp : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.negativeFieldCocycle.smoothSections}
    (hdp : ∀ u, 𝒜.EqOnTargets (Dp u).1 (M.localDeformationOperator A u.1)) {f f' : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hA : 𝒜.EqOnTargets A' A)
    (hf : 𝒜.EqOnTargets f' f) : M.IsShiftedCompositeOperatorSolution m A' f' = M.IsShiftedCompositeOperatorSolution m A f := by
  have hloc : ∀ (w : B.positiveFieldCocycle.smoothSections) a, ∀ x ∈ 𝒜.chartTarget a, P.adjointChiralCodiffOperator (M.frame a) (A' a) (P.unperturbedDeformationOperator (M.frame a) (A' a) (w.1 a)) x =
      P.adjointChiralCodiffOperator (M.frame a) (A a) (P.unperturbedDeformationOperator (M.frame a) (A a) (w.1 a)) x := by
    intro w a x hx
    have e1 : P.unperturbedDeformationOperator (M.frame a) (A' a) (w.1 a) =ᶠ[𝓝 x] P.unperturbedDeformationOperator (M.frame a) (A a) (w.1 a) :=
      eventuallyEq_of_eqOn_chartTarget M hx fun y hy => deformationOperator_congr_of_potential_apply_eq hP _ _ _ _ (hA a hy)
    have e2 : P.unperturbedDeformationOperator (M.frame a) (A a) (w.1 a) =ᶠ[𝓝 x] (Dp w).1 a := eventuallyEq_of_eqOn_chartTarget M hx fun y hy => (hdp w a hy).symm
    have hd := ((differentiableAt_smoothSections_apply M (Dp w) hx).congr_of_eventuallyEq e2).congr_of_eventuallyEq e1
    rw [adjointChiralCodiffOperator_congr_of_potential_apply_eq hP (M.frame a) (A a) (A' a) _ (hA a hx)]
    exact adjointChiralCodiffOperator_congr_of_eventuallyEq hP _ _ hd e1
  funext v
  apply propext
  constructor
  · rintro ⟨hv, h⟩
    obtain ⟨w, rfl⟩ : ∃ w : B.positiveFieldCocycle.smoothSections, w.1 = v := ⟨⟨v, hv⟩, rfl⟩
    exact ⟨hv, fun a x hx => by rw [← hloc w a x hx, ← hf a hx]; exact h a x hx⟩
  · rintro ⟨hv, h⟩
    obtain ⟨w, rfl⟩ : ∃ w : B.positiveFieldCocycle.smoothSections, w.1 = v := ⟨⟨v, hv⟩, rfl⟩
    exact ⟨hv, fun a x hx => by rw [hloc w a x hx, hf a hx]; exact h a x hx⟩

theorem isShiftedCompositeOperatorSolution_snd_of_fst_eq_zero {m : ℝ} {A : Fin 𝒜.numCharts → GaugePotential r s} {Dp : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.negativeFieldCocycle.smoothSections}
    {Dm : B.negativeFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections} {T : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections} (hO : M.RealizesOperatorsAndResolvent m A Dp Dm T)
    (f₀ : B.positiveFieldCocycle.smoothSections) (f : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (hf : 𝒜.EqOnTargets f f₀.1)
    (h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (f a x).fst = 0) :
    M.IsShiftedCompositeOperatorSolution m A f (fun a x => orthogonalSumMk 0 ((T f₀).1 a x).snd) := by
  obtain ⟨-, -, -, -, hiffp, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  have hu := (hiffp (T f₀).1).1 (isSmoothSection_and_eq_zero_of_not_mem (T f₀)).1
  have hgr := (isShiftedCompositeOperatorSolution_iff_eq_resolvent M hP hO.deformation_eqOn hO.adjoint_eqOn hO.left_inv hO.right_inv f₀ f hf _).2 rfl
  refine ⟨⟨(hiffp _).2 ⟨((@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle).isSmoothSection_zero, hu.2.1, hu.2.2⟩,
    fun a x hx => ?_⟩, fun a x hx => ?_⟩
  · show orthogonalSumMk 0 ((T f₀).1 a x).snd = 0
    rw [(isSmoothSection_and_eq_zero_of_not_mem (T f₀)).2 a x hx]; rfl
  · have e : P.unperturbedDeformationOperator (M.frame a) (A a) (fun y => orthogonalSumMk 0 ((T f₀).1 a y).snd) =
        fun y => orthogonalSumMk 0 (P.unperturbedDeformationOperator (M.frame a) (A a) ((T f₀).1 a) y).snd := funext fun y => deformationOperator_orthogonalSumMk_zero_snd _ _ _ y
    rw [e, adjointChiralCodiffOperator_orthogonalSumMk_zero_snd, smul_orthogonalSumMk_zero_snd_add, hgr.2 a x hx]
    exact orthogonalSumMk_zero_snd_eq_of_fst_eq_zero _ (h0 a x hx)

theorem isShiftedCompositeOperatorSolution_fst_of_snd_eq_zero {m : ℝ} {A : Fin 𝒜.numCharts → GaugePotential r s} {Dp : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.negativeFieldCocycle.smoothSections}
    {Dm : B.negativeFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections} {T : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections} (hO : M.RealizesOperatorsAndResolvent m A Dp Dm T)
    (f₀ : B.positiveFieldCocycle.smoothSections) (f : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (hf : 𝒜.EqOnTargets f f₀.1)
    (h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (f a x).snd = 0) :
    M.IsShiftedCompositeOperatorSolution m A f (fun a x => orthogonalSumMk ((T f₀).1 a x).fst 0) := by
  obtain ⟨-, -, -, -, hiffp, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  have hu := (hiffp (T f₀).1).1 (isSmoothSection_and_eq_zero_of_not_mem (T f₀)).1
  have hgr := (isShiftedCompositeOperatorSolution_iff_eq_resolvent M hP hO.deformation_eqOn hO.adjoint_eqOn hO.left_inv hO.right_inv f₀ f hf _).2 rfl
  refine ⟨⟨(hiffp _).2 ⟨hu.1, ((@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.adjointCocycle B.adjointCocycle).isSmoothSection_zero,
    ((@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (B.selfDualCocycle B.adjointCocycle) (B.selfDualCocycle B.adjointCocycle)).isSmoothSection_zero⟩, fun a x hx => ?_⟩, fun a x hx => ?_⟩
  · show orthogonalSumMk ((T f₀).1 a x).fst 0 = 0
    rw [(isSmoothSection_and_eq_zero_of_not_mem (T f₀)).2 a x hx]; rfl
  · have e : P.unperturbedDeformationOperator (M.frame a) (A a) (fun y => orthogonalSumMk ((T f₀).1 a y).fst 0) =
        fun y => orthogonalSumMk (P.unperturbedDeformationOperator (M.frame a) (A a) ((T f₀).1 a) y).fst 0 := funext fun y => deformationOperator_orthogonalSumMk_fst_zero _ _ _ y
    rw [e, adjointChiralCodiffOperator_orthogonalSumMk_fst_zero, smul_orthogonalSumMk_fst_zero_add, hgr.2 a x hx]
    exact orthogonalSumMk_fst_zero_eq_of_snd_eq_zero _ (h0 a x hx)

end
end ShiftedInverseExistence
end MonopoleEquations
