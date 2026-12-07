import MonopoleEquations.ProductDecompositionDegree.LiftGaugeToFibreAlgebra
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FactorRestrictionExtension
variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {Q : QuaternionicRepresentation r s W} {σ : Fin s₁ → Fin s}
  {ι : V₁ →L[ℝ] V} {ρ : V →L[ℝ] V₁} {ι' : W →L[ℝ] V} {ρ' : V →L[ℝ] W} {b₀ : Fin s}
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

section
variable (hW : FibreAlgebraOperationsContinuousLinear) (hpas : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀)
include hW hpas

theorem isConstantBundleMap_restrict (B : LiftedPrincipalBundle P 𝒜) (B₁ : LiftedPrincipalBundle P₁ 𝒜) (hres : IsRestriction σ B B₁) (L' : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s₁ V₁)
    (hL' : ∀ w, L' w = FibreAlgebra.restrict σ ι ρ w) : B.fibreAlgebraCocycle.IsConstantBundleMap B₁.fibreAlgebraCocycle L' := by
  have hP := hpas.isQuaternionicUnitary.1
  have hP₁ := hpas.isQuaternionicUnitary.2.1
  have hσ := hpas.isSubrepresentation_base.injective_factorIndex
  have hb := hpas.circleIndex_isCompl_range.1
  have hidx := hpas.circleIndex_isCompl_range.2
  have hres' : ∀ a b x, B₁.liftedTransition a b x = SpinGaugeMonoid.restrict σ (B.liftedTransition a b x) := hres
  intro a b x hx
  ext1 w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL', hL', fibreAlgebraCocycle_eq_conj hW hP₁ B₁,
    fibreAlgebraCocycle_eq_conj hW hP B]
  obtain ⟨r1, r2, r3, r4⟩ := parts_restrict (σ := σ) (ι := ι) (ρ := ρ) hW hP₁ w
  refine fibreAlgebra_ext hW hP₁ ?_ ?_ ?_ ?_
  · rw [r1, (fibreAlgebra_mk_parts hW hP₁ _ _ _ _).1, (parts_restrict hW hP₁ (FibreAlgebra.mk _ _ _ _)).1, (fibreAlgebra_mk_parts hW hP _ _ _ _).1]
    simp only [SpinGaugeMonoid.gaugePart, hres', SpinGaugeMonoid.restrict]; rfl
  · rw [r2, (fibreAlgebra_mk_parts hW hP₁ _ _ _ _).2.1, (parts_restrict hW hP₁ (FibreAlgebra.mk _ _ _ _)).2.1, (fibreAlgebra_mk_parts hW hP _ _ _ _).2.1]
    simp only [LiftedPrincipalBundle.adjointCocycle, SpinGaugeMonoid.gaugePart, hres', SpinGaugeMonoid.restrict]
    ext1 ξ
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply]
    rw [adjointAction_extendByZero hσ hb hidx, restrict_adjointAction]
  · rw [r3, (fibreAlgebra_mk_parts hW hP₁ _ _ _ _).2.2.1, (parts_restrict hW hP₁ (FibreAlgebra.mk _ _ _ _)).2.2.1, (fibreAlgebra_mk_parts hW hP _ _ _ _).2.2.1]
    simp only [LiftedPrincipalBundle.positiveActionCocycle, hres']
    ext1 v
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply]
    rw [positiveAction_inclusion hpas.isSubrepresentation_base, projection_positiveAction hpas.isSubrepresentation_base hpas.isSubrepresentation_complement hpas.incl_proj_add_incl_proj_eq hpas.proj_incl_complement_eq_zero]
  · rw [r4, (fibreAlgebra_mk_parts hW hP₁ _ _ _ _).2.2.2, (parts_restrict hW hP₁ (FibreAlgebra.mk _ _ _ _)).2.2.2, (fibreAlgebra_mk_parts hW hP _ _ _ _).2.2.2]
    simp only [LiftedPrincipalBundle.negativeActionCocycle, hres']
    ext1 v
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply]
    rw [negativeAction_inclusion hpas.isSubrepresentation_base, projection_negativeAction hpas.isSubrepresentation_base hpas.isSubrepresentation_complement hpas.incl_proj_add_incl_proj_eq hpas.proj_incl_complement_eq_zero]

theorem fibreAlgebraCocycle_liftConstPart (B : LiftedPrincipalBundle P 𝒜) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) :
    B.fibreAlgebraCocycle a b x (liftConstPart V b₀) = liftConstPart V b₀ := by
  have hP := hpas.isQuaternionicUnitary.1
  have hg := snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx)
  have hg' := snd_snd_mem_unitary (B.liftedTransition_mem_unitary b a (𝒜.transition a b x) (transition_mem_overlap_swap hx))
  obtain ⟨g0, a0, p0, m0⟩ := parts_liftConstPart (V := V) (b₀ := b₀) hW hP
  rw [fibreAlgebraCocycle_eq_conj hW hP B, g0, a0, p0, m0]
  unfold liftConstPart
  congr 1
  · refine Prod.ext (by simp) (funext fun b => ?_)
    simp only [Prod.snd_mul, Prod.snd_star, Pi.mul_apply, Pi.star_apply, SpinGaugeMonoid.gaugePart]
    by_cases h : b = b₀
    · subst h
      simp only [Pi.single_eq_same, mul_one]
      exact congrFun (congrArg Prod.snd (Unitary.mul_star_self_of_mem hg)) b
    · simp [h]
  · ext1 ξ
    simp only [LiftedPrincipalBundle.adjointCocycle, SpinGaugeMonoid.gaugePart, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smulRight_apply, map_smul]
    rw [adjointAction_basisVector_of_norm_eq_one (norm_snd_apply_eq_one hg b₀), circleFactorCoord_adjointAction, norm_snd_apply_eq_one hg' b₀, one_pow, one_mul]
  · simp
  · simp

variable {l : GaugeAmbientAlgebra r s₁ →L[ℝ] W →L[ℝ] W} (hl : ∀ g : GaugeAmbientAlgebra r s, g.2 b₀ = 1 → Q.groupAction g = l (GaugeAmbientAlgebra.restrict σ g))
include hl

theorem isConstantBundleMap_liftLinearPart (B : LiftedPrincipalBundle P 𝒜) (B₁ : LiftedPrincipalBundle P₁ 𝒜) (hres : IsRestriction σ B B₁) (L : FibreAlgebra r s₁ V₁ →L[ℝ] FibreAlgebra r s V)
    (hL : ∀ w, L w = liftLinearPart σ ι ρ ι' ρ' l w) : B₁.fibreAlgebraCocycle.IsConstantBundleMap B.fibreAlgebraCocycle L := by
  have hP := hpas.isQuaternionicUnitary.1
  have hP₁ := hpas.isQuaternionicUnitary.2.1
  have hQ := hpas.isQuaternionicUnitary.2.2
  have hσ := hpas.isSubrepresentation_base.injective_factorIndex
  have hb := hpas.circleIndex_isCompl_range.1
  have hidx := hpas.circleIndex_isCompl_range.2
  have hres' : ∀ a b x, B₁.liftedTransition a b x = SpinGaugeMonoid.restrict σ (B.liftedTransition a b x) := hres
  intro a b x hx
  ext1 w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL, hL, fibreAlgebraCocycle_eq_conj hW hP B,
    fibreAlgebraCocycle_eq_conj hW hP₁ B₁]
  have hg := snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx)
  obtain ⟨z₁, z₀, hz₁, hz₀, hkk⟩ := exists_ker_liftedTransition_mul_liftedTransition_swap B a b x hx
  have hQP : Q.positiveAction (B.liftedTransition a b x * B.liftedTransition b a (𝒜.transition a b x)) = 1 := by
    rw [hkk, positiveAction_mul hQ, positiveAction_eq_one_of_isSubrepresentation hpas.isSubrepresentation_complement hz₁.2.2.2.1, positiveAction_eq_one_of_isSubrepresentation hpas.isSubrepresentation_complement hz₀.2.2.2.1, one_mul]
  have hQM : Q.negativeAction (B.liftedTransition a b x * B.liftedTransition b a (𝒜.transition a b x)) = 1 := by
    rw [hkk, negativeAction_mul hQ, negativeAction_eq_one_of_isSubrepresentation hpas.isSubrepresentation_complement hz₁.2.2.2.2, negativeAction_eq_one_of_isSubrepresentation hpas.isSubrepresentation_complement hz₀.2.2.2.2, one_mul]
  have keyP : ∀ h u, Q.positiveAction (B.liftedTransition a b x) (l h (Q.positiveAction (B.liftedTransition b a (𝒜.transition a b x)) u)) =
      l (GaugeAmbientAlgebra.restrict σ (B.liftedTransition a b x).2.2 * h * star (GaugeAmbientAlgebra.restrict σ (B.liftedTransition a b x).2.2)) u := by
    intro h u
    obtain ⟨e1, e2⟩ := groupAction_conj_extendByConst hQ hσ hb hl (B.liftedTransition a b x).1 (B.liftedTransition a b x).2.2 hg h
    have : Q.positiveAction (B.liftedTransition a b x) * l h * Q.positiveAction (B.liftedTransition b a (𝒜.transition a b x)) =
        l (GaugeAmbientAlgebra.restrict σ (B.liftedTransition a b x).2.2 * h * star (GaugeAmbientAlgebra.restrict σ (B.liftedTransition a b x).2.2)) := by
      calc Q.positiveAction (B.liftedTransition a b x) * l h * Q.positiveAction (B.liftedTransition b a (𝒜.transition a b x))
          = Q.quaternionMul (B.liftedTransition a b x).1 * Q.groupAction (B.liftedTransition a b x).2.2 * l h * Q.positiveAction (B.liftedTransition b a (𝒜.transition a b x)) := rfl
        _ = Q.groupAction ((B.liftedTransition a b x).2.2 * extendByConst σ 1 h * star (B.liftedTransition a b x).2.2) *
            Q.positiveAction (B.liftedTransition a b x * B.liftedTransition b a (𝒜.transition a b x)) := by rw [e1, positiveAction_mul hQ, mul_assoc]; rfl
        _ = _ := by rw [hQP, mul_one, e2]
    exact congrArg (fun T : W →L[ℝ] W => T u) this
  have keyM : ∀ h u, Q.negativeAction (B.liftedTransition a b x) (l h (Q.negativeAction (B.liftedTransition b a (𝒜.transition a b x)) u)) =
      l (GaugeAmbientAlgebra.restrict σ (B.liftedTransition a b x).2.2 * h * star (GaugeAmbientAlgebra.restrict σ (B.liftedTransition a b x).2.2)) u := by
    intro h u
    obtain ⟨e1, e2⟩ := groupAction_conj_extendByConst hQ hσ hb hl (B.liftedTransition a b x).2.1 (B.liftedTransition a b x).2.2 hg h
    have : Q.negativeAction (B.liftedTransition a b x) * l h * Q.negativeAction (B.liftedTransition b a (𝒜.transition a b x)) =
        l (GaugeAmbientAlgebra.restrict σ (B.liftedTransition a b x).2.2 * h * star (GaugeAmbientAlgebra.restrict σ (B.liftedTransition a b x).2.2)) := by
      calc Q.negativeAction (B.liftedTransition a b x) * l h * Q.negativeAction (B.liftedTransition b a (𝒜.transition a b x))
          = Q.quaternionMul (B.liftedTransition a b x).2.1 * Q.groupAction (B.liftedTransition a b x).2.2 * l h * Q.negativeAction (B.liftedTransition b a (𝒜.transition a b x)) := rfl
        _ = Q.groupAction ((B.liftedTransition a b x).2.2 * extendByConst σ 1 h * star (B.liftedTransition a b x).2.2) *
            Q.negativeAction (B.liftedTransition a b x * B.liftedTransition b a (𝒜.transition a b x)) := by rw [e1, negativeAction_mul hQ, mul_assoc]; rfl
        _ = _ := by rw [hQM, mul_one, e2]
    exact congrArg (fun T : W →L[ℝ] W => T u) this
  refine fibreAlgebra_ext hW hP ?_ ?_ ?_ ?_
  · rw [(fibreAlgebra_mk_parts hW hP _ _ _ _).1, (parts_liftLinearPart hW hP l w).1, (parts_liftLinearPart hW hP l _).1,
      (fibreAlgebra_mk_parts hW hP₁ _ _ _ _).1]
    simp only [SpinGaugeMonoid.gaugePart, hres', SpinGaugeMonoid.restrict]
    exact (extendByConst_zero_restrict_conj hσ hb hidx _ _).symm
  · rw [(fibreAlgebra_mk_parts hW hP _ _ _ _).2.1, (parts_liftLinearPart hW hP l w).2.1, (parts_liftLinearPart hW hP l _).2.1,
      (fibreAlgebra_mk_parts hW hP₁ _ _ _ _).2.1]
    simp only [LiftedPrincipalBundle.adjointCocycle, SpinGaugeMonoid.gaugePart, hres', SpinGaugeMonoid.restrict]
    ext1 ξ
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply]
    rw [adjointAction_extendByZero hσ hb hidx, restrict_adjointAction]
  · rw [(fibreAlgebra_mk_parts hW hP _ _ _ _).2.2.1, (parts_liftLinearPart hW hP l w).2.2.1, (parts_liftLinearPart hW hP l _).2.2.1,
      (fibreAlgebra_mk_parts hW hP₁ _ _ _ _).2.2.1, (fibreAlgebra_mk_parts hW hP₁ _ _ _ _).1]
    simp only [LiftedPrincipalBundle.positiveActionCocycle, SpinGaugeMonoid.gaugePart, hres', SpinGaugeMonoid.restrict]
    ext1 v
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      map_add]
    rw [projection_positiveAction hpas.isSubrepresentation_base hpas.isSubrepresentation_complement hpas.incl_proj_add_incl_proj_eq hpas.proj_incl_complement_eq_zero, complementProjection_positiveAction hpas.isSubrepresentation_base hpas.isSubrepresentation_complement hpas.incl_proj_add_incl_proj_eq hpas.proj_incl_complement_eq_zero,
      positiveAction_inclusion hpas.isSubrepresentation_base, positiveAction_complementInclusion hpas.isSubrepresentation_complement, keyP]
    rfl
  · rw [(fibreAlgebra_mk_parts hW hP _ _ _ _).2.2.2, (parts_liftLinearPart hW hP l w).2.2.2, (parts_liftLinearPart hW hP l _).2.2.2,
      (fibreAlgebra_mk_parts hW hP₁ _ _ _ _).2.2.2, (fibreAlgebra_mk_parts hW hP₁ _ _ _ _).1]
    simp only [LiftedPrincipalBundle.negativeActionCocycle, SpinGaugeMonoid.gaugePart, hres', SpinGaugeMonoid.restrict]
    ext1 v
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      map_add]
    rw [projection_negativeAction hpas.isSubrepresentation_base hpas.isSubrepresentation_complement hpas.incl_proj_add_incl_proj_eq hpas.proj_incl_complement_eq_zero, complementProjection_negativeAction hpas.isSubrepresentation_base hpas.isSubrepresentation_complement hpas.incl_proj_add_incl_proj_eq hpas.proj_incl_complement_eq_zero,
      negativeAction_inclusion hpas.isSubrepresentation_base, negativeAction_complementInclusion hpas.isSubrepresentation_complement, keyM]
    rfl
end

end FactorRestrictionExtension
end MonopoleEquations
