import MonopoleEquations.ThickenedFiniteIndexSystems.GaugeSliceStabilizers
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations

theorem admissibleOfProperFiniteIndex : AdmissibleOfProperFiniteIndex := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 J hP hPr hF hJ hΩ
  have mem : ∀ z : ℝ × X, z ∈ 𝒢.domain ↔ (z.1 ∈ J ∧ (𝒢.gaugeFixing z.1 z.2 ∘L 𝒢.infinitesimalAction z.1 z.2).IsInvertible ∧
      ∀ g, 𝒢.action z.1 g z.2 = z.2 → 𝒢.ActsTrivially g) := by
    intro z; rw [hΩ]; rfl
  refine
    { act_one := hP.action_one
      act_mul := hP.action_mul
      act_sub_act := hP.action_sub
      contDiff_act_zero := hP.contDiff_action_zero
      exp_zero := hP.expMap_zero
      contDiff_act_exp := hP.contDiff_action_expMap
      contDiff_equationAction_exp := hP.contDiff_equationAction_expMap
      isOpen_domain := ?_
      act_mem_domain := ?_
      contDiffOn_equation := hP.contDiff_fieldEquation.contDiffOn
      equation_act := fun t x g _ => hP.fieldEquation_action t x g
      continuousOn_gaugeFixing := hP.contDiff_gaugeFixing.continuous.continuousOn
      gaugeFixing_act := fun t x g v _ => hP.gaugeFixing_equivariant t x g v
      isInvertible_gaugeFixing_comp_infinitesimalAction := fun t x h => ((mem _).1 h).2.1
      isFiniteIndex_deformationOperator := fun t x _ => hF t x
      actsTrivially_of_act_eq_self := fun t x g h hg => ((mem _).1 h).2.2 g hg
      exists_subseq_eq_mul_exp_of_tendsto_act := fun z g z₀ y _ h1 h2 => hPr z g z₀ y h1 h2 }
  · rw [isOpen_iff_mem_nhds]
    intro z0 hz0
    obtain ⟨hJ0, hinv0, hfr0⟩ := (mem z0).1 hz0
    have a : ∀ᶠ z in 𝓝 z0, z.1 ∈ J :=
      continuous_fst.continuousAt.preimage_mem_nhds (hJ.mem_nhds hJ0)
    have b : ∀ᶠ z in 𝓝 z0, (𝒢.gaugeFixing z.1 z.2 ∘L 𝒢.infinitesimalAction z.1 z.2).IsInvertible :=
      (GaugeSliceProperties.isOpen_setOf_isInvertible _ (GaugeSliceProperties.continuous_gaugeFixing_comp_infinitesimalAction hP)).mem_nhds hinv0
    have c := GaugeSliceProperties.eventually_forall_actsTrivially_of_fixes hP hPr z0 hinv0 hfr0
    filter_upwards [a, b, c] with z h1 h2 h3
    exact (mem z).2 ⟨h1, h2, h3⟩
  · intro t x g h
    obtain ⟨h1, h2, h3⟩ := (mem _).1 h
    exact (mem _).2 ⟨h1, GaugeSliceProperties.isInvertible_gaugeFixing_comp_infinitesimalAction_action hP t x g h2, GaugeSliceProperties.forall_actsTrivially_of_fixes_action hP t x g h3⟩

instance instFactAdmissibleOfProperFiniteIndex : Fact AdmissibleOfProperFiniteIndex := ⟨admissibleOfProperFiniteIndex⟩

end MonopoleEquations
