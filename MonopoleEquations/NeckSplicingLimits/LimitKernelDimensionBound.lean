import MonopoleEquations.NeckSplicingLimits.BubbleKernelOrthogonality
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open DeformationKernelSubmodules

theorem limitDimSumLe_holds [Fact LimitKernelApproximatedByKernel] [Fact SymmetricFormOrthonormalFamilies] [Fact ThickenedAdjointAlternative] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] :
    LimitDimSumLe := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hT d hd
  classical
  have hLA : SymmetricFormOrthonormalFamilies := Fact.out
  set M' := T.bundle.metric 𝒟.metric T.configuration.time with hM'
  have hD' := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 T.bundle.1 M' hSet.isAdmissible
  have hMA' : M'.frameGeometry.IntegralProperties := (@Fact.out IntegralPropertiesHold _) M'.frameGeometry
  have hCA' : TransitionCocycle.SmoothSectionCalculus M'.frameGeometry T.bundle.1.cotangentAdjointCocycle T.bundle.1.cotangentAdjointCocycle := (@Fact.out HasSmoothSectionCalculus _) M'.frameGeometry _ _
  obtain ⟨⟨w0, hw0K, hw0on⟩, -⟩ :=
    (hLA (AdjointFormsWithParameters 𝒜 r s p.numWords) (Submodule.span ℝ (p.gaugeDifferentialKernel M' T.configuration.configuration)) (ThickeningChoice.adjointFormParameterInner M')
      (adjointFormParameterInner_comm_add_smul_of_mem_span M' hMA' hCA' hD'.2.2.1 p T.configuration.configuration)).2 (adjointFormParameterInner_self_nonneg_of_mem_span M' hMA' hCA' hD'.2.2.1 p T.configuration.configuration)
  have hbub : ∀ v : Fin T.numVertices, ∃ w : Fin (T.bubble v).codiffSelfDualKernelDim → RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s),
      (∀ j, w j ∈ (T.bubble v).codiffSelfDualL2Kernel) ∧ ∀ i j, (∫ y, ⟪w i y, w j y⟫) = if i = j then 1 else 0 := by
    intro v
    have hbil : ∀ u ∈ Submodule.span ℝ (T.bubble v).codiffSelfDualL2Kernel, ∀ u' ∈ Submodule.span ℝ (T.bubble v).codiffSelfDualL2Kernel,
        (∫ y, ⟪u y, u' y⟫) = (∫ y, ⟪u' y, u y⟫) ∧ ∀ w ∈ Submodule.span ℝ (T.bubble v).codiffSelfDualL2Kernel, ∀ c : ℝ,
          (∫ y, ⟪(u + c • u') y, w y⟫) = (∫ y, ⟪u y, w y⟫) + c * ∫ y, ⟪u' y, w y⟫ := by
      intro u hu u' hu'
      rw [span_codiffSelfDualL2Kernel] at hu hu'
      refine ⟨by simp only [real_inner_comm], fun w hw c => ?_⟩
      rw [span_codiffSelfDualL2Kernel] at hw
      exact integral_inner_add_smul_left (codiffSelfDualL2Kernel_subset_smoothSqIntegrable _ hu) (codiffSelfDualL2Kernel_subset_smoothSqIntegrable _ hu') (codiffSelfDualL2Kernel_subset_smoothSqIntegrable _ hw) c
    have hpos : ∀ u ∈ Submodule.span ℝ (T.bubble v).codiffSelfDualL2Kernel,
        0 ≤ (∫ y, ⟪u y, u y⟫) ∧ ((∫ y, ⟪u y, u y⟫) = 0 → u = 0) := by
      intro u hu
      rw [span_codiffSelfDualL2Kernel] at hu
      exact integral_inner_self_nonneg_and_eq_zero (codiffSelfDualL2Kernel_subset_smoothSqIntegrable _ hu)
    obtain ⟨⟨w, hwK, hwon⟩, -⟩ := (hLA (RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) (Submodule.span ℝ (T.bubble v).codiffSelfDualL2Kernel)
      (fun u u' => ∫ y, ⟪u y, u' y⟫) hbil).2 hpos
    refine ⟨w, fun j => ?_, hwon⟩
    have := hwK j
    rw [span_codiffSelfDualL2Kernel] at this
    exact this
  choose wv hwvK hwvon using hbub
  let J := Fin (Module.finrank ℝ (Submodule.span ℝ (p.gaugeDifferentialKernel M' T.configuration.configuration))) ⊕ (Σ v : Fin T.numVertices, Fin (T.bubble v).codiffSelfDualKernelDim)
  let ϖ' : J → ThickenedDeformationTargetSpace 𝒜 r s V p.numWords := Sum.elim (fun i => embedAdjointForms (w0 i)) (fun _ => embedAdjointForms 0)
  let ψ : J → Fin T.numVertices → RealFourSpace → DeformationTargetFiber r s V := Sum.elim (fun _ _ => embedFibre 0) (bubblePart wv)
  have hTk0 : ∀ i, w0 i ∈ p.gaugeDifferentialKernel M' T.configuration.configuration := fun i => by
    have := hw0K i; rw [span_gaugeDifferentialKernel] at this; exact this
  have hϖ' : ∀ j, ϖ' j ∈ p.thickenedAdjointKernel M' T.configuration.configuration := by
    rintro (i | q)
    · exact embedAdjointForms_mem_thickenedAdjointKernel p M' T.configuration.configuration hD'.2.2.2.2.2.1 (hTk0 i)
    · exact embedAdjointForms_mem_thickenedAdjointKernel p M' T.configuration.configuration hD'.2.2.2.2.2.1 (zero_mem_gaugeDifferentialKernel p M' T.configuration.configuration)
  have hψ : ∀ j v, ψ j v ∈ (T.bubble v).l2AdjointKernel P := by
    rintro (i | q) v
    · exact embedFibre_mem_l2AdjointKernel _ (zero_mem_codiffSelfDualL2Kernel _)
    · simp only [ψ, Sum.elim_inr, bubblePart]
      split_ifs with h
      · subst h; exact embedFibre_mem_l2AdjointKernel _ (hwvK _ _)
      · exact embedFibre_mem_l2AdjointKernel _ (zero_mem_codiffSelfDualL2Kernel _)
  have hG : ∀ i j, M'.formBlockInner (ϖ' i) (ϖ' j) + ∑ v, (∫ y, ⟪(ψ i v y).snd, (ψ j v y).snd⟫) =
      if i = j then 1 else 0 := by
    rintro (i | q) (j | q')
    · simp only [ϖ', ψ, Sum.elim_inl, formBlockInner_embedAdjointForms, integral_inner_embedFibre_zero_left, Finset.sum_const_zero, add_zero]
      rw [hw0on i j]
      by_cases h : i = j
      · subst h; simp
      · simp only [h, if_false]
        rw [if_neg (fun h' => h (Sum.inl_injective h'))]
    · simp only [ϖ', ψ, Sum.elim_inl, Sum.elim_inr, formBlockInner_embedAdjointForms, adjointFormParameterInner_zero_right M' hMA', integral_inner_embedFibre_zero_left,
        Finset.sum_const_zero, add_zero, reduceCtorEq, if_false]
    · simp only [ϖ', ψ, Sum.elim_inl, Sum.elim_inr, formBlockInner_embedAdjointForms, adjointFormParameterInner_zero_left M' hMA', integral_inner_embedFibre_zero_right,
        Finset.sum_const_zero, add_zero, reduceCtorEq, if_false]
    · simp only [ϖ', ψ, Sum.elim_inr, formBlockInner_embedAdjointForms, adjointFormParameterInner_zero_left M' hMA', zero_add]
      rw [sum_integral_inner_bubblePart_eq_ite wv hwvon q q']
      by_cases h : q = q'
      · subst h; simp
      · simp only [h, if_false]
        rw [if_neg (fun h' => h (Sum.inr_injective h'))]
  set η : ℝ := 1 / (2 * ((Fintype.card J : ℝ) + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hηJ : η * Fintype.card J < 1 := by
    rw [hηdef, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
    linarith
  have hKL := (Fact.out : LimitKernelApproximatedByKernel) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hT J ϖ' ψ
    hϖ' hψ η hη
  obtain ⟨n, ⟨ϖ, hϖKW, hϖip⟩, hdn, hsol⟩ := (hKL.and (hd.and hT.isJetBoundedFamily)).exists
  set Mn := 𝒟.metric (z n).time with hMn
  have hDn := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B Mn hSet.isAdmissible
  have hMAn : Mn.frameGeometry.IntegralProperties := (@Fact.out IntegralPropertiesHold _) Mn.frameGeometry
  have hCAn : TransitionCocycle.SmoothSectionCalculus Mn.frameGeometry B.cotangentAdjointCocycle B.cotangentAdjointCocycle := (@Fact.out HasSmoothSectionCalculus _) Mn.frameGeometry _ _
  have hcfg : Mn.IsSmoothConfigurationSection (z n).configuration := ⟨hsol.1.isSmoothConfiguration, hsol.1.matterField_mem_smoothSections⟩
  have hFA := ((Fact.out : ThickenedAdjointAlternative) r s V X P 𝒜 B Mn hSet.isAdmissible p (z n).configuration hT.thickening_isAdmissible hcfg).2.1
  let β : J → AdjointFormsWithParameters 𝒜 r s p.numWords := fun j => ((fun a x => ((ϖ j).1 a x).snd), (ϖ j).2.2)
  have hβ : ∀ j, β j ∈ p.gaugeDifferentialKernel Mn (z n).configuration := fun j => snd_mem_gaugeDifferentialKernel_of_mem_thickenedAdjointKernel p Mn (z n).configuration hDn.2.2.2.2.2.1 (hϖKW j)
  have hli : LinearIndependent ℝ β :=
    (hLA (AdjointFormsWithParameters 𝒜 r s p.numWords) (Submodule.span ℝ (p.gaugeDifferentialKernel Mn (z n).configuration)) (ThickeningChoice.adjointFormParameterInner Mn)
      (adjointFormParameterInner_comm_add_smul_of_mem_span Mn hMAn hCAn hDn.2.2.1 p (z n).configuration)).1 J β η (fun j => Submodule.subset_span (hβ j))
      (fun i j => by rw [← hG i j]; exact (hϖip i j).2) hηJ
  let β' : J → Submodule.span ℝ (p.gaugeDifferentialKernel Mn (z n).configuration) := fun j => ⟨β j, Submodule.subset_span (hβ j)⟩
  have hli' : LinearIndependent ℝ β' :=
    LinearIndependent.of_comp (Submodule.span ℝ (p.gaugeDifferentialKernel Mn (z n).configuration)).subtype hli
  have hcard := hli'.fintype_card_le_finrank
  have hfr : Module.finrank ℝ (Submodule.span ℝ (p.gaugeDifferentialKernel Mn (z n).configuration)) = d := hdn
  rw [hfr] at hcard
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma] at hcard
  simp only [Fintype.card_fin] at hcard
  exact hcard

instance instFactLimitDimSumLe
    [Fact LimitKernelApproximatedByKernel] [Fact SymmetricFormOrthonormalFamilies] [Fact ThickenedAdjointAlternative] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] :
    Fact LimitDimSumLe := ⟨limitDimSumLe_holds⟩

end MonopoleEquations
