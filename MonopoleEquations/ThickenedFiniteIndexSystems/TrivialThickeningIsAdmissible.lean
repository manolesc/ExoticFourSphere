import MonopoleEquations.ThickenedFiniteIndexSystems.TrivialThickeningSmoothness
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TrivialThickeningValidity
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G) {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (ε : ℝ)

theorem isWeaklyAdmissible_trivialThickening (hC : ApproximableIsClosedIdeal) (hI : IndexCalculus) (hS : IndexStability) (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain)
    (hP : ∀ i, 𝒢.IsEquivariantPerturbation O (σ i)) (hW : 𝒢.IsWeaklyAdmissible) : (𝒢.trivialThickening σ O ε).IsWeaklyAdmissible where
  action_one t x := Prod.ext (hW.action_one t x.1) rfl
  action_mul t g h x := Prod.ext (hW.action_mul t g h x.1) rfl
  action_sub_action := trivialThickening_action_sub_action 𝒢 σ O ε hW.action_sub_action
  contDiff_action_zero g := (hW.contDiff_action_zero g).prodMk contDiff_const
  expMap_zero := hW.expMap_zero
  contDiff_action_expMap := contDiff_trivialThickening_action_expMap 𝒢 σ O ε hW.contDiff_action_expMap
  contDiff_equationAction_expMap := hW.contDiff_equationAction_expMap
  isOpen_invariant_domain := ⟨isOpen_trivialThickening_domain 𝒢 σ O ε hO, fun t x g h => ⟨hO.2 t x.1 g h.1, h.2⟩⟩
  contDiffOn_fieldEquation := contDiffOn_trivialThickening_fieldEquation 𝒢 σ O ε hO hOΩ hP hW.contDiffOn_fieldEquation
  fieldEquation_action := trivialThickening_fieldEquation_action 𝒢 σ O ε hO hOΩ hP hW.fieldEquation_action
  finiteDimensional_ker_and_isCompl t x h := by
    have hw := hW.finiteDimensional_ker_and_isCompl t x.1 (hOΩ h.1)
    rw [infinitesimalAction_trivialThickening 𝒢 σ O ε t x (differentiableAt_action_expMap 𝒢 hW.contDiff_action_expMap t x.1)]
    have hk : ((𝒢.infinitesimalAction t x.1).prod (0 : L →L[ℝ] RealCoordinateSpace N)).ker = (𝒢.infinitesimalAction t x.1).ker := by
      ext ξ; simp
    have hr : ((𝒢.infinitesimalAction t x.1).prod (0 : L →L[ℝ] RealCoordinateSpace N)).range =
        (𝒢.infinitesimalAction t x.1).range.prod (⊥ : Submodule ℝ (RealCoordinateSpace N)) := by
      ext ⟨a, b⟩
      simp only [LinearMap.mem_range, Submodule.mem_prod, Submodule.mem_bot, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.prod_apply, zero_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨ξ, h1, h2⟩; exact ⟨⟨ξ, h1⟩, h2.symm⟩
      · rintro ⟨⟨ξ, h1⟩, h2⟩; exact ⟨ξ, h1, h2.symm⟩
    have hd : ((𝒢.trivialThickening σ O ε).gaugeFixing t x).ker = (𝒢.gaugeFixing t x.1).ker.prod (⊤ : Submodule ℝ (RealCoordinateSpace N)) := by
      ext ⟨a, b⟩; simp [ParametrizedGaugeSystem.trivialThickening]
    rw [hk, hr, hd]
    exact ⟨hw.1, isCompl_prod_of_isCompl hw.2⟩
  isFiniteIndex_deformationOperator t x h := (isFiniteIndex_trivialThickening_and_index_eq 𝒢 σ O ε hC hI hS hO hOΩ hP hW.isOpen_invariant_domain.1 hW.contDiffOn_fieldEquation hW.isFiniteIndex_deformationOperator h).1

theorem isAdmissible_trivialThickening (hC : ApproximableIsClosedIdeal) (hI : IndexCalculus) (hS : IndexStability) (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain)
    (hP : ∀ i, 𝒢.IsEquivariantPerturbation O (σ i)) (hV : 𝒢.IsAdmissible) : (𝒢.trivialThickening σ O ε).IsAdmissible where
  act_one t x := Prod.ext (hV.act_one t x.1) rfl
  act_mul t g h x := Prod.ext (hV.act_mul t g h x.1) rfl
  act_sub_act := trivialThickening_action_sub_action 𝒢 σ O ε hV.act_sub_act
  contDiff_act_zero g := (hV.contDiff_act_zero g).prodMk contDiff_const
  exp_zero := hV.exp_zero
  contDiff_act_exp := contDiff_trivialThickening_action_expMap 𝒢 σ O ε hV.contDiff_act_exp
  contDiff_equationAction_exp := hV.contDiff_equationAction_exp
  isOpen_domain := isOpen_trivialThickening_domain 𝒢 σ O ε hO
  act_mem_domain t x g h := ⟨hO.2 t x.1 g h.1, h.2⟩
  contDiffOn_equation := contDiffOn_trivialThickening_fieldEquation 𝒢 σ O ε hO hOΩ hP hV.contDiffOn_equation
  equation_act := trivialThickening_fieldEquation_action 𝒢 σ O ε hO hOΩ hP hV.equation_act
  continuousOn_gaugeFixing := by
    have hpr : Continuous (fun z : ℝ × X × RealCoordinateSpace N => (z.1, z.2.1)) := by fun_prop
    exact (hV.continuousOn_gaugeFixing.comp hpr.continuousOn (fun z hz => hOΩ hz.1)).clm_comp continuousOn_const
  gaugeFixing_act t x g v h := by
    simpa [ParametrizedGaugeSystem.trivialThickening] using hV.gaugeFixing_act t x.1 g v.1 (hOΩ h.1)
  isInvertible_gaugeFixing_comp_infinitesimalAction t x h := by
    rw [infinitesimalAction_trivialThickening 𝒢 σ O ε t x (differentiableAt_action_expMap 𝒢 hV.contDiff_act_exp t x.1)]
    have e : (𝒢.trivialThickening σ O ε).gaugeFixing t x ∘L (𝒢.infinitesimalAction t x.1).prod (0 : L →L[ℝ] RealCoordinateSpace N) = 𝒢.gaugeFixing t x.1 ∘L 𝒢.infinitesimalAction t x.1 := by
      ext ξ; simp [ParametrizedGaugeSystem.trivialThickening]
    rw [e]; exact hV.isInvertible_gaugeFixing_comp_infinitesimalAction t x.1 (hOΩ h.1)
  isFiniteIndex_deformationOperator t x h := (isFiniteIndex_trivialThickening_and_index_eq 𝒢 σ O ε hC hI hS hO hOΩ hP hV.isOpen_domain hV.contDiffOn_equation hV.isFiniteIndex_deformationOperator h).1
  actsTrivially_of_act_eq_self t x g h heq := by
    have h1 : 𝒢.action t g x.1 = x.1 := congrArg Prod.fst heq
    obtain ⟨ha, hY, hL⟩ := hV.actsTrivially_of_act_eq_self t x.1 g (hOΩ h.1) h1
    exact ⟨fun t x => Prod.ext (ha t x.1) rfl, hY, hL⟩
  exists_subseq_eq_mul_exp_of_tendsto_act z g z₀ y hz₀ hz hy := by
    have hpr : Continuous (fun w : ℝ × X × RealCoordinateSpace N => (w.1, w.2.1)) := by fun_prop
    exact hV.exists_subseq_eq_mul_exp_of_tendsto_act (fun n => ((z n).1, (z n).2.1)) g (z₀.1, z₀.2.1) y.1 (hOΩ hz₀.1)
      ((hpr.tendsto z₀).comp hz) ((continuous_fst.tendsto y).comp hy)

theorem index_deformationOperator_trivialThickening (hC : ApproximableIsClosedIdeal) (hI : IndexCalculus) (hS : IndexStability) (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain)
    (hP : ∀ i, 𝒢.IsEquivariantPerturbation O (σ i)) (hV : 𝒢.IsAdmissible) (t : ℝ) (x : X) (l : RealCoordinateSpace N)
    (h : (t, x, l) ∈ (𝒢.trivialThickening σ O ε).domain) :
    index ((𝒢.trivialThickening σ O ε).deformationOperator t (x, l)) = index (𝒢.deformationOperator t x) + N :=
  (isFiniteIndex_trivialThickening_and_index_eq 𝒢 σ O ε hC hI hS hO hOΩ hP hV.isOpen_domain hV.contDiffOn_equation hV.isFiniteIndex_deformationOperator h).2

end TrivialThickeningValidity
end MonopoleEquations
