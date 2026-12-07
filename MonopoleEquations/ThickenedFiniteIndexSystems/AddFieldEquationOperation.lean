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

theorem deformationOperator_withFieldEquation_add (O : Set (ℝ × X)) (σ : ℝ → X → Y) (hΩ : 𝒢.IsAdmissible) (hO : 𝒢.IsOpenInvariant O)
    (hsub : O ⊆ 𝒢.domain) (hP : 𝒢.IsEquivariantPerturbation O σ) (t : ℝ) (x : X) (hz : (t, x) ∈ O) :
    (𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x + σ t x) O).deformationOperator t x =
      (𝒢.linearizedEquation t x + fderiv ℝ (σ t) x).prod (𝒢.gaugeFixing t x) := by
  have hF : DifferentiableAt ℝ (𝒢.fieldEquation t) x := differentiableAt_apply_of_contDiffOn_uncurry 𝒢.fieldEquation 𝒢.domain hΩ.isOpen_domain hΩ.contDiffOn_equation (hsub hz)
  have hσ : DifferentiableAt ℝ (σ t) x := differentiableAt_apply_of_contDiffOn_uncurry σ O hO.1 hP.contDiffOn hz
  show (fderiv ℝ (fun y => 𝒢.fieldEquation t y + σ t y) x).prod (𝒢.gaugeFixing t x) = _
  rw [show (fun y => 𝒢.fieldEquation t y + σ t y) = 𝒢.fieldEquation t + σ t from rfl, fderiv_add hF hσ]; rfl

theorem withFieldEquation_add_isAdmissible [Fact ApproximableIsClosedIdeal] [Fact IndexStability] (h : 𝒢.IsAdmissible) (O : Set (ℝ × X)) (σ : ℝ → X → Y)
    (hO : 𝒢.IsOpenInvariant O) (hsub : O ⊆ 𝒢.domain) (hP : 𝒢.IsEquivariantPerturbation O σ) :
    (𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x + σ t x) O).IsAdmissible where
  act_one := h.act_one
  act_mul := h.act_mul
  act_sub_act := h.act_sub_act
  contDiff_act_zero := h.contDiff_act_zero
  exp_zero := h.exp_zero
  contDiff_act_exp := h.contDiff_act_exp
  contDiff_equationAction_exp := h.contDiff_equationAction_exp
  isOpen_domain := hO.1
  act_mem_domain t x g hz := hO.2 t x g hz
  contDiffOn_equation := (h.contDiffOn_equation.mono hsub).add hP.contDiffOn
  equation_act t x g hz := by
    show 𝒢.fieldEquation t (𝒢.action t g x) + σ t (𝒢.action t g x) = 𝒢.equationAction g (𝒢.fieldEquation t x + σ t x)
    rw [h.equation_act t x g (hsub hz), hP.apply_action_eq t x g hz, map_add]
  continuousOn_gaugeFixing := h.continuousOn_gaugeFixing.mono hsub
  gaugeFixing_act t x g v hz := h.gaugeFixing_act t x g v (hsub hz)
  isInvertible_gaugeFixing_comp_infinitesimalAction t x hz := h.isInvertible_gaugeFixing_comp_infinitesimalAction t x (hsub hz)
  isFiniteIndex_deformationOperator t x hz := by
    rw [deformationOperator_withFieldEquation_add 𝒢 O σ h hO hsub hP t x hz]
    exact isFiniteIndex_add_prod_of_isFiniteRankLimit _ _ _ (h.isFiniteIndex_deformationOperator t x (hsub hz)) (hP.isFiniteRankLimit_fderiv t x hz)
  actsTrivially_of_act_eq_self t x g hz := h.actsTrivially_of_act_eq_self t x g (hsub hz)
  exists_subseq_eq_mul_exp_of_tendsto_act z g z₀ y hz₀ := h.exists_subseq_eq_mul_exp_of_tendsto_act z g z₀ y (hsub hz₀)

theorem withFieldEquation_add_admitsCutoffPerturbation (h : 𝒢.AdmitsCutoffPerturbation) (O : Set (ℝ × X)) (σ : ℝ → X → Y) (hsub : O ⊆ 𝒢.domain) :
    (𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x + σ t x) O).AdmitsCutoffPerturbation where
  hasSmoothBumpFunction := h.hasSmoothBumpFunction
  isFiniteRankLimit_fderiv_equationAction := h.isFiniteRankLimit_fderiv_equationAction
  exists_norm_equationAction_le z g z₀ C hz := h.exists_norm_equationAction_le z g z₀ C (hsub hz)

theorem withFieldEquation_add_invariantOrientation [Fact ApproximableIsClosedIdeal] (hv : 𝒢.IsAdmissible) (O : Set (ℝ × X)) (σ : ℝ → X → Y) (hO : 𝒢.IsOpenInvariant O)
    (hsub : O ⊆ 𝒢.domain) (hP : 𝒢.IsEquivariantPerturbation O σ) (r : ℕ) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r) (h : 𝒢.InvariantOrientation r R) :
    (𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x + σ t x) O).InvariantOrientation r R where
  continuousOn := h.continuousOn.mono (image_mono hsub)
  isInvertible_and_isFiniteRankLimit_sub t x hz := ⟨(h.isInvertible_and_isFiniteRankLimit_sub t x (hsub hz)).1, by
    rw [deformationOperator_withFieldEquation_add 𝒢 O σ hv hO hsub hP t x hz]
    exact isFiniteRankLimit_add_prod_prod_zero_sub _ _ _ _ (h.isInvertible_and_isFiniteRankLimit_sub t x (hsub hz)).2 (hP.isFiniteRankLimit_fderiv t x hz)⟩
  relativeSign_conjugate_eq_one t x g hz := h.relativeSign_conjugate_eq_one t x g (hsub hz)

end EquationFamilyOperations
end MonopoleEquations
