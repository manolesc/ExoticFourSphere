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

theorem deformationOperator_linearPerturbationAt (h : 𝒢.IsAdmissible) (t : ℝ) (σ : X → Y) (O : Set X) (hO : IsOpen O) (hΩ : ∀ x ∈ O, (t, x) ∈ 𝒢.domain)
    (hσ : ContDiffOn ℝ ∞ σ O) (s : ℝ) (x : X) (hx : x ∈ O) :
    (𝒢.linearPerturbationAt t σ O).deformationOperator s x = (𝒢.linearizedEquation t x + s • fderiv ℝ σ x).prod (𝒢.gaugeFixing t x) := by
  have hF : DifferentiableAt ℝ (𝒢.fieldEquation t) x := differentiableAt_apply_of_contDiffOn_uncurry 𝒢.fieldEquation 𝒢.domain h.isOpen_domain h.contDiffOn_equation (hΩ x hx)
  have hd : DifferentiableAt ℝ σ x :=
    (hσ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  show (fderiv ℝ (fun y => 𝒢.fieldEquation t y + s • σ y) x).prod (𝒢.gaugeFixing t x) = _
  rw [show (fun y => 𝒢.fieldEquation t y + s • σ y) = 𝒢.fieldEquation t + s • σ from rfl,
    fderiv_add hF (hd.const_smul s), fderiv_const_smul hd]
  rfl

variable (t : ℝ) (σ : X → Y) (O : Set X)

theorem linearPerturbationAt_isAdmissible [Fact ApproximableIsClosedIdeal] [Fact IndexStability] (h : 𝒢.IsAdmissible) (hO : IsOpen O)
    (hinv : ∀ x g, x ∈ O → 𝒢.action t g x ∈ O) (hΩ : ∀ x ∈ O, (t, x) ∈ 𝒢.domain) (hσ : ContDiffOn ℝ ∞ σ O)
    (heq : ∀ x g, x ∈ O → σ (𝒢.action t g x) = 𝒢.equationAction g (σ x)) (hc : ∀ x ∈ O, IsFiniteRankLimit (fderiv ℝ σ x)) :
    (𝒢.linearPerturbationAt t σ O).IsAdmissible := by
  have hι : ContDiff ℝ ∞ (fun z : ℝ × X => (t, z.2)) := contDiff_const.prodMk contDiff_snd
  exact
  { act_one := fun _ x => h.act_one t x
    act_mul := fun _ g k x => h.act_mul t g k x
    act_sub_act := fun _ g x y => h.act_sub_act t g x y
    contDiff_act_zero := fun _ => contDiff_const
    exp_zero := h.exp_zero
    contDiff_act_exp := h.contDiff_act_exp.comp (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)))
    contDiff_equationAction_exp := h.contDiff_equationAction_exp
    isOpen_domain := isOpen_univ.prod hO
    act_mem_domain := fun _ x g hz => ⟨trivial, hinv x g hz.2⟩
    contDiffOn_equation := (h.contDiffOn_equation.comp hι.contDiffOn (fun z hz => hΩ z.2 hz.2)).add
      (contDiffOn_fst.smul (hσ.comp contDiff_snd.contDiffOn (fun z hz => hz.2)))
    equation_act := fun s x g hz => by
      show 𝒢.fieldEquation t (𝒢.action t g x) + s • σ (𝒢.action t g x) = 𝒢.equationAction g (𝒢.fieldEquation t x + s • σ x)
      rw [h.equation_act t x g (hΩ x hz.2), heq x g hz.2, map_add, map_smul]
    continuousOn_gaugeFixing := h.continuousOn_gaugeFixing.comp hι.continuous.continuousOn (fun z hz => hΩ z.2 hz.2)
    gaugeFixing_act := fun _ x g v hz => h.gaugeFixing_act t x g v (hΩ x hz.2)
    isInvertible_gaugeFixing_comp_infinitesimalAction := fun _ x hz => h.isInvertible_gaugeFixing_comp_infinitesimalAction t x (hΩ x hz.2)
    isFiniteIndex_deformationOperator := fun s x hz => by
      rw [deformationOperator_linearPerturbationAt 𝒢 h t σ O hO hΩ hσ s x hz.2]
      exact isFiniteIndex_add_prod_of_isFiniteRankLimit _ _ _ (h.isFiniteIndex_deformationOperator t x (hΩ x hz.2)) (isFiniteRankLimit_smul s _ (hc x hz.2))
    actsTrivially_of_act_eq_self := fun _ x g hz hfix => by
      have hT := h.actsTrivially_of_act_eq_self t x g (hΩ x hz.2) hfix
      exact ⟨fun _ y => hT.1 t y, hT.2⟩
    exists_subseq_eq_mul_exp_of_tendsto_act := fun z g z₀ y hz₀ hz hy =>
      h.exists_subseq_eq_mul_exp_of_tendsto_act (fun n => (t, (z n).2)) g (t, z₀.2) y (hΩ _ hz₀.2)
        ((hι.continuous.tendsto z₀).comp hz) hy }

theorem linearPerturbationAt_admitsCutoffPerturbation (h : 𝒢.AdmitsCutoffPerturbation) (hΩ : ∀ x ∈ O, (t, x) ∈ 𝒢.domain) : (𝒢.linearPerturbationAt t σ O).AdmitsCutoffPerturbation := by
  have hι : Continuous (fun z : ℝ × X => (t, z.2)) := continuous_const.prodMk continuous_snd
  exact
  { hasSmoothBumpFunction := h.hasSmoothBumpFunction
    isFiniteRankLimit_fderiv_equationAction := h.isFiniteRankLimit_fderiv_equationAction
    exists_norm_equationAction_le := fun z g z₀ C hz₀ hz hb =>
      h.exists_norm_equationAction_le (fun n => (t, (z n).2)) g (t, z₀.2) C (hΩ _ hz₀.2) ((hι.tendsto z₀).comp hz) hb }

theorem linearPerturbationAt_invariantOrientation [Fact ApproximableIsClosedIdeal] (hv : 𝒢.IsAdmissible) (hO : IsOpen O) (hΩ : ∀ x ∈ O, (t, x) ∈ 𝒢.domain)
    (hσ : ContDiffOn ℝ ∞ σ O) (hc : ∀ x ∈ O, IsFiniteRankLimit (fderiv ℝ σ x))
    (r : ℕ) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r) (h : 𝒢.InvariantOrientation r R) :
    (𝒢.linearPerturbationAt t σ O).InvariantOrientation r fun _ => R t where
  continuousOn := continuousOn_const
  isInvertible_and_isFiniteRankLimit_sub s x hz := ⟨(h.isInvertible_and_isFiniteRankLimit_sub t x (hΩ x hz.2)).1, by
    rw [deformationOperator_linearPerturbationAt 𝒢 hv t σ O hO hΩ hσ s x hz.2]
    exact isFiniteRankLimit_add_prod_prod_zero_sub _ _ _ _ (h.isInvertible_and_isFiniteRankLimit_sub t x (hΩ x hz.2)).2 (isFiniteRankLimit_smul s _ (hc x hz.2))⟩
  relativeSign_conjugate_eq_one _ x g hz := h.relativeSign_conjugate_eq_one t x g (hΩ x hz.2)

theorem linearPerturbationAt_actsTrivially_iff (h : 𝒢.IsAdmissible) (hΩ : ∀ x ∈ O, (t, x) ∈ 𝒢.domain) (hne : O.Nonempty) (g : G) :
    (𝒢.linearPerturbationAt t σ O).ActsTrivially g ↔ 𝒢.ActsTrivially g := by
  constructor
  · rintro ⟨h1, -, -⟩
    obtain ⟨x₀, hx₀⟩ := hne
    exact h.actsTrivially_of_act_eq_self t x₀ g (hΩ x₀ hx₀) (h1 0 x₀)
  · rintro ⟨h1, h2⟩
    exact ⟨fun _ y => h1 t y, h2⟩

end EquationFamilyOperations
end MonopoleEquations
