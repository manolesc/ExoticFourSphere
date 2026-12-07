import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace EquationFamilyOperations

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem isFiniteRankLimit_prod_zero [Fact ApproximableIsClosedIdeal] (K : E →L[ℝ] F) (hK : IsFiniteRankLimit K) :
    IsFiniteRankLimit (K.prod (0 : E →L[ℝ] G)) := by
  have h := ((Fact.out : ApproximableIsClosedIdeal) E F (F × G)).2.2.2.2.1 K (ContinuousLinearMap.inl ℝ F G) hK
  have e : K.prod (0 : E →L[ℝ] G) = ContinuousLinearMap.inl ℝ F G ∘L K := by
    ext v <;> simp
  rw [e]; exact h

theorem isFiniteRankLimit_add [Fact ApproximableIsClosedIdeal] (K K' : E →L[ℝ] F) (hK : IsFiniteRankLimit K) (hK' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.1 K K' hK hK'

theorem isFiniteRankLimit_smul [Fact ApproximableIsClosedIdeal] (c : ℝ) (K : E →L[ℝ] F) (hK : IsFiniteRankLimit K) : IsFiniteRankLimit (c • K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.1 c K hK

theorem isFiniteIndex_add_of_isFiniteRankLimit [Fact ApproximableIsClosedIdeal] [Fact IndexStability] (T K : E →L[ℝ] F) (hT : IsFiniteIndex T) (hK : IsFiniteRankLimit K) :
    IsFiniteIndex (T + K) :=
  (((Fact.out : IndexStability) E F T hT).2.1 K (((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.1 K hK)).1

theorem add_prod_eq_prod_add_prod_zero (D K : E →L[ℝ] F) (δ : E →L[ℝ] G) :
    (D + K).prod δ = D.prod δ + K.prod (0 : E →L[ℝ] G) := by
  ext v <;> simp

theorem isFiniteIndex_add_prod_of_isFiniteRankLimit [Fact ApproximableIsClosedIdeal] [Fact IndexStability] (D K : E →L[ℝ] F) (δ : E →L[ℝ] G)
    (h : IsFiniteIndex (D.prod δ)) (hK : IsFiniteRankLimit K) : IsFiniteIndex ((D + K).prod δ) := by
  rw [add_prod_eq_prod_add_prod_zero]; exact isFiniteIndex_add_of_isFiniteRankLimit _ _ h (isFiniteRankLimit_prod_zero K hK)

theorem isFiniteRankLimit_add_prod_prod_zero_sub {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [Fact ApproximableIsClosedIdeal]
    (D K : E →L[ℝ] F) (δ : E →L[ℝ] G) (R : E →L[ℝ] (F × G) × H)
    (h : IsFiniteRankLimit ((D.prod δ).prod (0 : E →L[ℝ] H) - R)) (hK : IsFiniteRankLimit K) :
    IsFiniteRankLimit (((D + K).prod δ).prod (0 : E →L[ℝ] H) - R) := by
  have e : ((D + K).prod δ).prod (0 : E →L[ℝ] H) - R =
      ((D.prod δ).prod (0 : E →L[ℝ] H) - R) + (K.prod (0 : E →L[ℝ] G)).prod (0 : E →L[ℝ] H) := by
    ext v <;> simp <;> abel
  rw [e]; exact isFiniteRankLimit_add _ _ h (isFiniteRankLimit_prod_zero _ (isFiniteRankLimit_prod_zero K hK))
end

section
variable {L X L' : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup L'] [NormedSpace ℝ L']

theorem finiteDimensional_ker_isCompl_of_isInvertible_comp (d : L →L[ℝ] X) (δ : X →L[ℝ] L') (h : (δ ∘L d).IsInvertible) :
    FiniteDimensional ℝ d.ker ∧ IsCompl d.range δ.ker := by
  obtain ⟨e, he⟩ := h
  have key : ∀ ξ, e ξ = δ (d ξ) := fun ξ => by
    rw [show (e ξ) = (e : L →L[ℝ] L') ξ from rfl, he]; rfl
  have inj : Function.Injective d := fun a b hab => e.injective (by rw [key, key, hab])
  have hker : d.ker = ⊥ := LinearMap.ker_eq_bot.2 inj
  refine ⟨by rw [hker]; infer_instance, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x ⟨ξ, rfl⟩ hx
    have : ξ = 0 := e.injective (by rw [key, map_zero]; exact hx)
    simp [this]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    refine Submodule.mem_sup.2 ⟨d (e.symm (δ x)), ⟨_, rfl⟩, x - d (e.symm (δ x)), ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub]
    have h2 : δ (d (e.symm (δ x))) = δ x := by rw [← key]; simp
    change δ x - δ (d (e.symm (δ x))) = 0
    rw [h2, sub_self]
end

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem differentiableAt_apply_of_contDiffOn_uncurry (F : ℝ → X → Y) (Ω : Set (ℝ × X)) (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × X => F z.1 z.2) Ω) {t : ℝ} {x : X} (h : (t, x) ∈ Ω) :
    DifferentiableAt ℝ (F t) x := by
  have h1 : DifferentiableAt ℝ (fun z : ℝ × X => F z.1 z.2) (t, x) :=
    (hF.contDiffAt (hΩ.mem_nhds h)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun y : X => ((t, y) : ℝ × X)) x :=
    (differentiableAt_const t).prodMk differentiableAt_id
  exact h1.comp x h2
end

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem isWeaklyAdmissible_of_isAdmissible (h : 𝒢.IsAdmissible) : 𝒢.IsWeaklyAdmissible where
  action_one := h.act_one
  action_mul := h.act_mul
  action_sub_action := h.act_sub_act
  contDiff_action_zero := h.contDiff_act_zero
  expMap_zero := h.exp_zero
  contDiff_action_expMap := h.contDiff_act_exp
  contDiff_equationAction_expMap := h.contDiff_equationAction_exp
  isOpen_invariant_domain := ⟨h.isOpen_domain, h.act_mem_domain⟩
  contDiffOn_fieldEquation := h.contDiffOn_equation
  fieldEquation_action := h.equation_act
  finiteDimensional_ker_and_isCompl t x hz := finiteDimensional_ker_isCompl_of_isInvertible_comp _ _ (h.isInvertible_gaugeFixing_comp_infinitesimalAction t x hz)
  isFiniteIndex_deformationOperator := h.isFiniteIndex_deformationOperator

theorem restrictDomain_isAdmissible (h : 𝒢.IsAdmissible) (O : Set (ℝ × X)) (hO : 𝒢.IsOpenInvariant O) : (𝒢.restrictDomain O).IsAdmissible where
  act_one := h.act_one
  act_mul := h.act_mul
  act_sub_act := h.act_sub_act
  contDiff_act_zero := h.contDiff_act_zero
  exp_zero := h.exp_zero
  contDiff_act_exp := h.contDiff_act_exp
  contDiff_equationAction_exp := h.contDiff_equationAction_exp
  isOpen_domain := h.isOpen_domain.inter hO.1
  act_mem_domain t x g hz := ⟨h.act_mem_domain t x g hz.1, hO.2 t x g hz.2⟩
  contDiffOn_equation := h.contDiffOn_equation.mono inter_subset_left
  equation_act t x g hz := h.equation_act t x g hz.1
  continuousOn_gaugeFixing := h.continuousOn_gaugeFixing.mono inter_subset_left
  gaugeFixing_act t x g v hz := h.gaugeFixing_act t x g v hz.1
  isInvertible_gaugeFixing_comp_infinitesimalAction t x hz := h.isInvertible_gaugeFixing_comp_infinitesimalAction t x hz.1
  isFiniteIndex_deformationOperator t x hz := h.isFiniteIndex_deformationOperator t x hz.1
  actsTrivially_of_act_eq_self t x g hz := h.actsTrivially_of_act_eq_self t x g hz.1
  exists_subseq_eq_mul_exp_of_tendsto_act z g z₀ y hz₀ := h.exists_subseq_eq_mul_exp_of_tendsto_act z g z₀ y hz₀.1

theorem restrictDomain_admitsCutoffPerturbation (h : 𝒢.AdmitsCutoffPerturbation) (O : Set (ℝ × X)) : (𝒢.restrictDomain O).AdmitsCutoffPerturbation where
  hasSmoothBumpFunction := h.hasSmoothBumpFunction
  isFiniteRankLimit_fderiv_equationAction := h.isFiniteRankLimit_fderiv_equationAction
  exists_norm_equationAction_le z g z₀ C hz := h.exists_norm_equationAction_le z g z₀ C hz.1

theorem restrictDomain_invariantOrientation (O : Set (ℝ × X)) (r : ℕ) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r) (h : 𝒢.InvariantOrientation r R) :
    (𝒢.restrictDomain O).InvariantOrientation r R where
  continuousOn := h.continuousOn.mono (image_mono inter_subset_left)
  isInvertible_and_isFiniteRankLimit_sub t x hz := h.isInvertible_and_isFiniteRankLimit_sub t x hz.1
  relativeSign_conjugate_eq_one t x g hz := h.relativeSign_conjugate_eq_one t x g hz.1
end

end EquationFamilyOperations
end MonopoleEquations
