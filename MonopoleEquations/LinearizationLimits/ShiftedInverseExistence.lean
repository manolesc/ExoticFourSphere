import MonopoleEquations.LinearizationLimits.ShiftedInverseComponentSolutions
open scoped ContDiff Topology RealInnerProductSpace Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open ShiftedInverseExistence

theorem existsResolventOnSections [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact LocalOperatorsExist] [Fact FirstOrderSymmetricIsElliptic] [Fact ExistsEllipticResolvent] [Fact ExistsCoordinateScale]
    [Fact IntegralPropertiesHold] : ExistsResolventOnSections := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP m A hm hA
  exact exists_realizesOperatorsAndResolvent_elliptic M hP hm hA

instance instFactExistsResolventOnSections
    [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact LocalOperatorsExist] [Fact FirstOrderSymmetricIsElliptic] [Fact ExistsEllipticResolvent] [Fact ExistsCoordinateScale]
    [Fact IntegralPropertiesHold] : Fact ExistsResolventOnSections := ⟨existsResolventOnSections⟩

theorem shiftedInverseCharacterization [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact LocalOperatorsExist] [Fact FirstOrderSymmetricIsElliptic] [Fact ExistsEllipticResolvent] [Fact ExistsCoordinateScale]
    [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] : ShiftedInverseCharacterization := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP m A hm hA
  obtain ⟨Dp, Dm, T, hO, -, -, hall⟩ := exists_realizesOperatorsAndResolvent_elliptic M hP hm hA
  obtain ⟨hvp, hvm, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  have hMeas := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  obtain ⟨σ, hc, hl⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ B.positiveFieldCocycle hvp).1 M.frameGeometry
  obtain ⟨σ', hc', hl'⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ B.negativeFieldCocycle hvm).1 M.frameGeometry
  obtain ⟨-, -, -, -, hT0, hTD, hbd⟩ := hall σ σ' hc hc' hl hl'
  have hsec : ∀ f, B.positiveFieldCocycle.IsSmoothSection f → ∃ f₀ : B.positiveFieldCocycle.smoothSections, 𝒜.EqOnTargets f f₀.1 := fun f hf => by
    obtain ⟨u, hu⟩ := ((Fact.out : LocalOperatorsExist) X 𝒜 _ B.positiveFieldCocycle hvp _ B.positiveFieldCocycle hvp).2.1 f hf
    exact ⟨u, fun a x hx => (hu a hx).symm⟩
  have hsec' : ∀ χ, B.negativeFieldCocycle.IsSmoothSection χ → ∃ χ₀ : B.negativeFieldCocycle.smoothSections, 𝒜.EqOnTargets χ χ₀.1 := fun χ hχ => by
    obtain ⟨u, hu⟩ := ((Fact.out : LocalOperatorsExist) X 𝒜 _ B.negativeFieldCocycle hvm _ B.negativeFieldCocycle hvm).2.1 χ hχ
    exact ⟨u, fun a x hx => (hu a hx).symm⟩
  refine ⟨fun f u hu => eq_inverse_and_isSmoothSection_of_solution M hP hO hu, fun f hf => ?_⟩
  obtain ⟨f₀, hf₀⟩ := hsec f hf
  have hG0 : M.shiftedCompositeOperatorInverse m A f = (T f₀).1 := hO.resolvent_eq f₀ f hf₀
  have hn2f : M.l2NormSq f = σ.levelNorm 0 f₀ ^ 2 := by
    rw [← l2NormSq_eq_levelNorm_zero_sq M hl f₀]; exact hMeas.integral_congr fun a x hx => by simp only [hf₀ a hx]
  refine ⟨?_, fun A' f' hA' hf' => ?_, fun f' c hf' => ?_, ?_, ?_, fun χ hχ => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · rw [hG0]; exact (isShiftedCompositeOperatorSolution_iff_eq_resolvent M hP hO.deformation_eqOn hO.adjoint_eqOn hO.left_inv hO.right_inv f₀ f hf₀ _).2 rfl
  · unfold CompatibleMetric.shiftedCompositeOperatorInverse
    rw [isShiftedCompositeOperatorSolution_congr M hP hO.deformation_eqOn hA' hf']
  · obtain ⟨f₁, hf₁⟩ := hsec f' hf'
    have hG1 : M.shiftedCompositeOperatorInverse m A f' = (T f₁).1 := hO.resolvent_eq f₁ f' hf₁
    have hfc : 𝒜.EqOnTargets (f + c • f') (f₀ + c • f₁).1 := fun a x hx => by
      simp only [Pi.add_apply, Pi.smul_apply, Submodule.coe_add, Submodule.coe_smul]
      rw [hf₀ a hx, hf₁ a hx]
    refine ⟨?_, ?_⟩
    · rw [hO.resolvent_eq _ _ hfc, hG0, hG1, map_add, map_smul]; rfl
    · rw [hG0, hG1]
      have e1 : M.l2Inner (T f₀).1 f' = σ.innerForm 0 (T f₀) f₁ := by
        rw [hl]; exact hMeas.integral_congr fun a x hx => by simp only [hf₁ a hx]
      have e2 : M.l2Inner f (T f₁).1 = σ.innerForm 0 f₀ (T f₁) := by
        rw [hl]; exact hMeas.integral_congr fun a x hx => by simp only [hf₀ a hx]
      rw [e1, e2, hT0.inner_apply_eq_inner_adjoint]
  · rw [hG0, l2NormSq_eq_levelNorm_zero_sq M hl, hn2f, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hm.le (Real.sqrt_nonneg _)) (hbd f₀).1 2
  · rw [hG0, hn2f]
    have e : M.l2NormSq (M.localDeformationOperator A (T f₀).1) = M.l2NormSq (Dp (T f₀)).1 :=
      hMeas.integral_congr fun a x hx => by simp only [hO.deformation_eqOn (T f₀) a hx]
    rw [e, l2NormSq_eq_levelNorm_zero_sq M hl']
    exact (hbd f₀).2
  · obtain ⟨χ₀, hχ₀⟩ := hsec' χ hχ
    have hD : 𝒜.EqOnTargets (M.localDeformationAdjoint A χ) (Dm χ₀).1 := fun a x hx => by
      rw [hO.adjoint_eqOn χ₀ a hx]
      exact (adjointChiralCodiffOperator_congr_of_eventuallyEq hP _ _ (differentiableAt_smoothSections_apply M χ₀ hx) (eventuallyEq_of_eqOn_chartTarget M hx fun y hy => (hχ₀ a hy).symm)).symm
    rw [hO.resolvent_eq _ _ hD, l2NormSq_eq_levelNorm_zero_sq M hl, show M.l2NormSq χ = σ'.levelNorm 0 χ₀ ^ 2 by
      rw [← l2NormSq_eq_levelNorm_zero_sq M hl' χ₀]; exact hMeas.integral_congr fun a x hx => by simp only [hχ₀ a hx]]
    exact mul_levelNorm_sq_le_of_adjoint_bound σ σ' T Dm Dp hm hTD (fun f => (hbd f).2) χ₀
  · have h := (eq_inverse_and_isSmoothSection_of_solution M hP hO (isShiftedCompositeOperatorSolution_snd_of_fst_eq_zero M hP hO f₀ f hf₀ h0)).1
    intro a x
    rw [hG0, ← hG0, ← h]; rfl
  · have h := (eq_inverse_and_isSmoothSection_of_solution M hP hO (isShiftedCompositeOperatorSolution_fst_of_snd_eq_zero M hP hO f₀ f hf₀ h0)).1
    intro a x
    rw [hG0, ← hG0, ← h]; rfl

instance instFactShiftedInverseCharacterization
    [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact LocalOperatorsExist] [Fact FirstOrderSymmetricIsElliptic] [Fact ExistsEllipticResolvent] [Fact ExistsCoordinateScale]
    [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] : Fact ShiftedInverseCharacterization := ⟨shiftedInverseCharacterization⟩

end MonopoleEquations
