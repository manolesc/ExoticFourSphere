import MonopoleEquations.ThickenedFiniteIndexSystems.RestrictDomainOperation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace EquationFamilyOperations
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem reparametrize_isAdmissible (h : 𝒢.IsAdmissible) (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) : (𝒢.reparametrize β).IsAdmissible := by
  have hψ : ContDiff ℝ ∞ (fun z : ℝ × X => (β z.1, z.2)) := (hβ.comp contDiff_fst).prodMk contDiff_snd
  exact
  { act_one := fun t x => h.act_one (β t) x
    act_mul := fun t g k x => h.act_mul (β t) g k x
    act_sub_act := fun t g x y => h.act_sub_act (β t) g x y
    contDiff_act_zero := fun g => (h.contDiff_act_zero g).comp hβ
    exp_zero := h.exp_zero
    contDiff_act_exp := h.contDiff_act_exp.comp (contDiff_fst.prodMk ((hβ.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)))
    contDiff_equationAction_exp := h.contDiff_equationAction_exp
    isOpen_domain := h.isOpen_domain.preimage hψ.continuous
    act_mem_domain := fun t x g hz => h.act_mem_domain (β t) x g hz
    contDiffOn_equation := h.contDiffOn_equation.comp hψ.contDiffOn (fun z hz => hz)
    equation_act := fun t x g hz => h.equation_act (β t) x g hz
    continuousOn_gaugeFixing := h.continuousOn_gaugeFixing.comp hψ.continuous.continuousOn (fun z hz => hz)
    gaugeFixing_act := fun t x g v hz => h.gaugeFixing_act (β t) x g v hz
    isInvertible_gaugeFixing_comp_infinitesimalAction := fun t x hz => h.isInvertible_gaugeFixing_comp_infinitesimalAction (β t) x hz
    isFiniteIndex_deformationOperator := fun t x hz => h.isFiniteIndex_deformationOperator (β t) x hz
    actsTrivially_of_act_eq_self := fun t x g hz hfix => by
      have hT := h.actsTrivially_of_act_eq_self (β t) x g hz hfix
      exact ⟨fun s y => hT.1 (β s) y, hT.2⟩
    exists_subseq_eq_mul_exp_of_tendsto_act := fun z g z₀ y hz₀ hz hy =>
      h.exists_subseq_eq_mul_exp_of_tendsto_act (fun n => (β (z n).1, (z n).2)) g (β z₀.1, z₀.2) y hz₀
        ((hψ.continuous.tendsto z₀).comp hz) hy }

theorem reparametrize_admitsCutoffPerturbation (h : 𝒢.AdmitsCutoffPerturbation) (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) : (𝒢.reparametrize β).AdmitsCutoffPerturbation := by
  have hψ : Continuous (fun z : ℝ × X => (β z.1, z.2)) :=
    (hβ.continuous.comp continuous_fst).prodMk continuous_snd
  exact
  { hasSmoothBumpFunction := h.hasSmoothBumpFunction
    isFiniteRankLimit_fderiv_equationAction := h.isFiniteRankLimit_fderiv_equationAction
    exists_norm_equationAction_le := fun z g z₀ C hz₀ hz hb =>
      h.exists_norm_equationAction_le (fun n => (β (z n).1, (z n).2)) g (β z₀.1, z₀.2) C hz₀ ((hψ.tendsto z₀).comp hz) hb }

theorem reparametrize_invariantOrientation (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (r : ℕ) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r)
    (h : 𝒢.InvariantOrientation r R) : (𝒢.reparametrize β).InvariantOrientation r fun s => R (β s) where
  continuousOn := h.continuousOn.comp hβ.continuous.continuousOn (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(β z.1, z.2), hz, rfl⟩)
  isInvertible_and_isFiniteRankLimit_sub t x hz := h.isInvertible_and_isFiniteRankLimit_sub (β t) x hz
  relativeSign_conjugate_eq_one t x g hz := h.relativeSign_conjugate_eq_one (β t) x g hz

theorem reparametrize_actsTrivially_iff (β : ℝ → ℝ) (hs : Function.Surjective β) (g : G) :
    (𝒢.reparametrize β).ActsTrivially g ↔ 𝒢.ActsTrivially g := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t x => ?_, h2⟩
    obtain ⟨s, rfl⟩ := hs t
    exact h1 s x
  · rintro ⟨h1, h2⟩
    exact ⟨fun s x => h1 (β s) x, h2⟩

end EquationFamilyOperations
end MonopoleEquations
