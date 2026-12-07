import MonopoleEquations.ProductDecompositionDegree.CutoffTransportedOperator
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem TransportedOperator

theorem existsCutoffEquivariantOperator_of_hasLocalSlices [Fact ApproximableIsClosedIdeal] [Fact HasLocalSlices] [Fact OperationsPreserveAdmissibility] [Fact ExistsInvariantCutoff] [Fact ProductStructureProperties]
    [Fact ProductInvertibleCoulombGauge] : ExistsCutoffEquivariantOperator := by
  intro X₁ _ _ _ Y₁ _ _ _ L₁ _ _ _ L₁' _ _ _ Xb _ _ _ Yb _ _ _ Lb _ _ _ Lb' _ _ _ Xs _ _ _ Ys _ _ _
    G₁ G _ _ D 𝒢₁ t₁ 𝒢 t R₁ R hG₁ hG hprod σ O hF z₀ hz₀ N₀ hN₀ l₀ hfin hJ
  have hI : ApproximableIsClosedIdeal := Fact.out
  have hPB := (Fact.out : ProductStructureProperties) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G D 𝒢₁ t₁ 𝒢 t R₁ R hG₁ hG hprod
  obtain ⟨_, _, ⟨hβ1, hS1, hT1, hact1, hmul⟩, hsmS, hsmT, hcptT, hdPβ⟩ := hPB
  have hz₀O : z₀.2 ∈ O := hz₀.1.2
  have hex : ∃ y ∈ D.zeroNeighborhood, (t₁, y) ∈ 𝒢₁.domain := ⟨z₀.2, (hF.subset_domain _ hz₀O).2, (hF.subset_domain _ hz₀O).1⟩
  obtain ⟨χP, hχP, -⟩ := ((Fact.out : ProductInvertibleCoulombGauge) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G D 𝒢₁ t₁ 𝒢 t R₁ R
    hG₁ hG hprod hex).2
  have H : NonlinearDataHypotheses D 𝒢₁ t₁ 𝒢.expMap :=
    { baseTranslation_one := hβ1, fiberAction_one := hS1, fiberEquationAction_one := hT1, action_groupProjection_one := hact1
      baseTranslation_mul := fun g h => (hmul g h).1, fiberAction_mul := fun g h => (hmul g h).2.1
      fiberEquationAction_mul := fun g h => (hmul g h).2.2.1, action_groupProjection_mul := fun g h => (hmul g h).2.2.2
      contDiff_fiberAction_comp_expMap := hsmS, contDiff_fiberEquationAction_comp_expMap := hsmT, isFiniteRankLimit_fderiv_fiberEquationAction := hcptT, circleSelfDualDiff_baseTranslation := hdPβ hex
      groupProjection_expMap := fun ξ f => (hprod.projection_expMap ξ f).1, baseTranslation_expMap := fun ξ f => (hprod.projection_expMap ξ f).2
      fiberActions_comm_complexStructure := fun g => ⟨(hprod.fiberAction_complex_isometric g).1, (hprod.fiberAction_complex_isometric g).2.1⟩
      fiberAction_eq_scalar_of_action_trivial := hprod.fiberAction_scalar_of_trivial, eq_zero_of_circleSelfDualDiff_codifferential := hprod.linearData_spec.eq_zero_of_circleSelfDualDiff_of_codifferential, groupProjection_surjective := hprod.groupProjection_surjective
      action_sub_action := fun g x y => hG₁.isAdmissible.act_sub_act t₁ g x y }
  have hsys := ((Fact.out : OperationsPreserveAdmissibility) X₁ Y₁ L₁ L₁' G₁ 𝒢₁ hG₁.isAdmissible).2.2.2.2 t₁ σ O hF.isOpen hF.action_mem
    (fun x hx => (hF.subset_domain x hx).1) hF.contDiffOn hF.equivariant hF.isFiniteRankLimit_fderiv
  have hVf : (𝒢₁.linearPerturbationAt t₁ σ O).IsAdmissible := hsys.1
  have hAf : (𝒢₁.linearPerturbationAt t₁ σ O).AdmitsCutoffPerturbation := hsys.2.1 hG₁.cutoffPerturbable
  obtain ⟨N, ξ, sl, hNN₀, hS⟩ := (Fact.out : HasLocalSlices) X₁ Y₁ L₁ L₁' G₁ _ hVf z₀ hz₀.1 N₀ hN₀
  have hSl : GaugeSlice 𝒢₁ t₁ z₀.2 N ξ sl :=
    ⟨hS.isOpen, hS.contDiffOn_generator, hS.slice_decomposition, fun t x g h1 h2 h3 h4 => (hS.triv_of_gaugeFixed_of_act_gaugeFixed t x g h1 h2 h3 h4).1 t⟩
  obtain ⟨χc, Uc, hUinv, hUΩ, hZU, hχsm, hχinv, hχ1, hχloc⟩ :=
    (Fact.out : ExistsInvariantCutoff) X₁ Y₁ L₁ L₁' G₁ _ hVf hAf z₀ hz₀ N (hS.isOpen.mem_nhds hS.basepoint_mem)
  refine ⟨Uc, fun s w => χc (s, w.1) • transportedOperator D 𝒢₁ t₁ z₀.2 N l₀ s w, ⟨hUinv, hUΩ, hZU, ?_, ?_⟩, ?_, ?_⟩
  · exact contDiffOn_cutoff_smul_transportedOperator H hSl hJ χP hχP hUinv.1 hχsm hχloc
  · intro s w hsw
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (χc (s, w.1) • transportedOperator D 𝒢₁ t₁ z₀.2 N l₀ s w) ∘L D.complexStructure = D.targetComplexStructure ∘L (χc (s, w.1) • transportedOperator D 𝒢₁ t₁ z₀.2 N l₀ s w)
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, transportedOperator_comp_complexStructure H hJ]
    · exact isFiniteRankLimit_smul hI _ _ (isFiniteRankLimit_transportedOperator hI hfin s w)
    · intro x
      exact isFiniteRankLimit_fderiv_cutoff_smul_transported_apply H hSl hJ χP hχP hUinv.1 hχsm hχloc hI hfin s w x hsw
    · intro g
      have hinv : χc (s, 𝒢₁.action t₁ (D.groupProjection g) w.1) = χc (s, w.1) := hχinv s w.1 (D.groupProjection g) hsw
      show (χc (s, 𝒢₁.action t₁ (D.groupProjection g) w.1) • transportedOperator D 𝒢₁ t₁ z₀.2 N l₀ s (𝒢₁.action t₁ (D.groupProjection g) w.1, w.2 + D.baseTranslation g))
        ∘L D.fiberAction g = D.fiberEquationAction g ∘L (χc (s, w.1) • transportedOperator D 𝒢₁ t₁ z₀.2 N l₀ s w)
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hinv, transportedOperator_action_comp_fiberAction H hSl hJ]
  · have hrep : SliceRepresentative D 𝒢₁ t₁ z₀.2 N z₀.1 (z₀.2, 0) 1 :=
      ⟨z₀.2, 0, hS.basepoint_mem, by simp, map_zero _, (hact1 _).symm, by simp [hβ1]⟩
    show χc (z₀.1, z₀.2) • transportedOperator D 𝒢₁ t₁ z₀.2 N l₀ z₀.1 (z₀.2, 0) = l₀
    rw [transportedOperator_eq_of_sliceRepresentative H hSl hJ hrep, hT1, inv_one, hS1, Prod.mk.eta, hχ1, one_smul]
    rfl
  · intro s w hsw hne
    by_cases h : ∃ γ, SliceRepresentative D 𝒢₁ t₁ z₀.2 N s w γ
    · obtain ⟨γ, y', b, hN, -, -, h1, -⟩ := h
      refine ⟨D.groupProjection γ⁻¹, hNN₀ ?_⟩
      rw [h1, action_inv_action H]
      exact hN
    · exfalso
      apply hne
      show χc (s, w.1) • transportedOperator D 𝒢₁ t₁ z₀.2 N l₀ s w = 0
      simp [transportedOperator, h]

instance instFactExistsCutoffEquivariantOperator
    [Fact ApproximableIsClosedIdeal] [Fact HasLocalSlices] [Fact OperationsPreserveAdmissibility] [Fact ExistsInvariantCutoff] [Fact ProductStructureProperties] [Fact ProductInvertibleCoulombGauge] :
    Fact ExistsCutoffEquivariantOperator := ⟨existsCutoffEquivariantOperator_of_hasLocalSlices⟩

end MonopoleEquations
