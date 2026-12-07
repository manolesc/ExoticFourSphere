import MonopoleEquations.ThickenedFiniteIndexSystems.StabilizedDeformationIndex
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ContinuousLinearMap ParametrizedGaugeSystem EquivariantKernelBundle StabilizedGaugeSystem

theorem thickeningIsAdmissible [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] : ThickeningIsAdmissible := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hG Λ H _ _ _ _ _ _ Θ r hΘ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
    { act_one := fun t z => by simp [EquivariantKernelBundle.toGaugeSystem, hG.act_one]; rfl
      act_mul := fun t g h z => by simp [EquivariantKernelBundle.toGaugeSystem, hG.act_mul]; rfl
      act_sub_act := fun t g z w => by
        simp only [EquivariantKernelBundle.toGaugeSystem, prodRepresentation_apply, ContinuousLinearEquiv.prodCongr_apply, Prod.mk_sub_mk,
          hG.act_sub_act, map_sub]
      contDiff_act_zero := fun g => by
        have : (fun t => (Θ.toGaugeSystem 𝒢).action t g 0) = fun t => (𝒢.action t g 0, (0 : Λ)) := by
          funext t; simp [EquivariantKernelBundle.toGaugeSystem]
        rw [this]; exact (hG.contDiff_act_zero g).prodMk contDiff_const
      exp_zero := hG.exp_zero
      contDiff_act_exp := (hG.contDiff_act_exp.comp (f := fun z : L × ℝ × X × Λ => (z.1, z.2.1, z.2.2.1)) (by fun_prop)).prodMk
        ((hΘ.contDiff_extensionAction_expMap.comp contDiff_fst).clm_apply (by fun_prop))
      contDiff_equationAction_exp := by
        have : (fun ξ => ((Θ.toGaugeSystem 𝒢).equationAction ((Θ.toGaugeSystem 𝒢).expMap ξ) : Y × H →L[ℝ] Y × H)) = fun ξ =>
            prodMapL ℝ Y Y H H ((𝒢.equationAction (𝒢.expMap ξ) : Y →L[ℝ] Y), (Θ.targetAction (𝒢.expMap ξ) : H →L[ℝ] H)) := by
          funext ξ
          refine ContinuousLinearMap.ext fun p => ?_
          simp [EquivariantKernelBundle.toGaugeSystem, prodRepresentation_apply]
        rw [this]
        exact (prodMapL ℝ Y Y H H).contDiff.comp (hG.contDiff_equationAction_exp.prodMk hΘ.contDiff_targetAction_expMap)
      isOpen_domain := isOpen_toGaugeSystem_domain hG hΘ
      act_mem_domain := fun t z g h => action_mem_toGaugeSystem_domain hG hΘ t z g h
      contDiffOn_equation := (contDiffOn_fieldEquation_extendedDomain hG hΘ).mono (fun w hw => hw.1)
      equation_act := fun t z g h => fieldEquation_action_eq hG hΘ h.1 g
      continuousOn_gaugeFixing := by
        show ContinuousOn (fun w : ℝ × X × Λ => 𝒢.gaugeFixing w.1 w.2.1 ∘L fst ℝ X Λ) _
        have hc : Continuous fun w : ℝ × X × Λ => (w.1, w.2.1) := by fun_prop
        exact (hG.continuousOn_gaugeFixing.comp hc.continuousOn (fun w hw => hΘ.domain_subset hw.1)).clm_comp continuousOn_const
      gaugeFixing_act := fun t z g v h => by
        simp only [EquivariantKernelBundle.toGaugeSystem, prodRepresentation_apply, comp_apply, coe_fst', ContinuousLinearEquiv.prodCongr_apply]
        exact hG.gaugeFixing_act t z.1 g v.1 (hΘ.domain_subset h.1)
      isInvertible_gaugeFixing_comp_infinitesimalAction := fun t z h => by
        rw [toGaugeSystem_gaugeFixing_comp_infinitesimalAction hG hΘ]; exact hG.isInvertible_gaugeFixing_comp_infinitesimalAction t z.1 (hΘ.domain_subset h.1)
      isFiniteIndex_deformationOperator := fun t z h => (isFiniteIndex_deformationOperator_and_index_eq_add hG hΘ h.1 z.2).1
      actsTrivially_of_act_eq_self := fun t z g h hfix => by
        have h1 : 𝒢.action t g z.1 = z.1 := congrArg Prod.fst hfix
        have hT := hG.actsTrivially_of_act_eq_self t z.1 g (hΘ.domain_subset h.1) h1
        obtain ⟨ha, hb⟩ := hΘ.actions_eq_one_of_actsTrivially g hT
        refine ⟨fun t' w => ?_, ?_, hT.2.2⟩
        · show (𝒢.action t' g w.1, Θ.extensionAction g w.2) = w
          rw [hT.1 t' w.1, ha]; rfl
        · show prodRepresentation 𝒢.equationAction Θ.targetAction g = 1
          rw [prodRepresentation_apply, hT.2.1, hb]; rfl
      exists_subseq_eq_mul_exp_of_tendsto_act := fun z g z₀ y hz₀ hz hy => by
        have hc : Continuous fun w : ℝ × X × Λ => (w.1, w.2.1) := by fun_prop
        exact hG.exists_subseq_eq_mul_exp_of_tendsto_act (fun n => ((z n).1, (z n).2.1)) g (z₀.1, z₀.2.1) y.1 (hΘ.domain_subset hz₀.1)
          ((hc.tendsto z₀).comp hz) ((continuous_fst.tendsto y).comp hy) }
  · intro w hw
    exact ⟨(isFiniteIndex_deformationOperator_and_index_eq_add hG hΘ hw.1 w.2.2).2, hw.2.2⟩
  · intro t x h hs
    refine ⟨h, ?_, surjective_linearizedEquation_zero_of_surjective hG hΘ h hs⟩
    show Θ.innerProduct t 0 0 < Θ.radius ^ 2
    simp [pow_pos hΘ.radius_pos]
  · intro t x h
    refine ⟨toGaugeSystem_infinitesimalAction_zero hG hΘ t x, fun v η => ?_⟩
    rw [linearizedEquation_toGaugeSystem_eq hG hΘ h]
    exact fderivStabilizedMap_zero_apply _ _ _ _ v η

instance instFactThickeningIsAdmissible [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus]
    [Fact IndexStability] : Fact ThickeningIsAdmissible := ⟨thickeningIsAdmissible⟩

end MonopoleEquations
