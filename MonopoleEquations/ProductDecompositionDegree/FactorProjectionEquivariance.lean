import MonopoleEquations.ProductDecompositionDegree.FactorRestrictionExtension
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace FactorRestrictionExtension
variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {Q : QuaternionicRepresentation r s W} {σ : Fin s₁ → Fin s}
  {ι : V₁ →L[ℝ] V} {ρ : V →L[ℝ] V₁} {ι' : W →L[ℝ] V} {ρ' : V →L[ℝ] W}

theorem restrict_id (g : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra.restrict id g = g := rfl

theorem complementProjection_inclusion_eq_zero (sub : IsSubrepresentation P₁ P σ ι ρ) (sub' : IsSubrepresentation Q P id ι' ρ') (horth : ∀ w, ρ (ι' w) = 0)
    (v : V₁) : ρ' (ι v) = 0 := by
  refine ext_inner_left ℝ fun w => ?_
  rw [inner_zero_right, ← sub'.inner_incl_eq_inner_proj, real_inner_comm, sub.inner_incl_eq_inner_proj, horth, inner_zero_right]

theorem inner_eq_inner_projection_add_inner_complementProjection (sub : IsSubrepresentation P₁ P σ ι ρ) (sub' : IsSubrepresentation Q P id ι' ρ') (hsum : ∀ v, ι (ρ v) + ι' (ρ' v) = v)
    (x w : V) : ⟪x, w⟫ = ⟪ρ x, ρ w⟫ + ⟪ρ' x, ρ' w⟫ := by
  have h1 : ⟪x, ι (ρ w)⟫ = ⟪ρ x, ρ w⟫ := by rw [real_inner_comm, sub.inner_incl_eq_inner_proj, real_inner_comm]
  have h2 : ⟪x, ι' (ρ' w)⟫ = ⟪ρ' x, ρ' w⟫ := by rw [real_inner_comm, sub'.inner_incl_eq_inner_proj, real_inner_comm]
  conv_lhs => rw [← hsum w]
  rw [inner_add_right, h1, h2]

section
variable (sub : IsSubrepresentation P₁ P σ ι ρ) (sub' : IsSubrepresentation Q P id ι' ρ') (hsum : ∀ v, ι (ρ v) + ι' (ρ' v) = v)
  (horth : ∀ w, ρ (ι' w) = 0)
include sub sub' hsum horth

theorem projection_groupAction (g : GaugeAmbientAlgebra r s) (v : V) : ρ (P.groupAction g v) = P₁.groupAction (GaugeAmbientAlgebra.restrict σ g) (ρ v) := by
  conv_lhs => rw [← hsum v]
  rw [map_add, map_add, sub.groupAction_incl, sub'.groupAction_incl, sub.proj_incl, horth, add_zero]

theorem complementProjection_groupAction (g : GaugeAmbientAlgebra r s) (v : V) : ρ' (P.groupAction g v) = Q.groupAction g (ρ' v) := by
  conv_lhs => rw [← hsum v]
  rw [map_add, map_add, sub.groupAction_incl, sub'.groupAction_incl, complementProjection_inclusion_eq_zero sub sub' horth, sub'.proj_incl, zero_add]; rfl

theorem projection_quaternionMul (a : ℍ) (v : V) : ρ (P.quaternionMul a v) = P₁.quaternionMul a (ρ v) := by
  conv_lhs => rw [← hsum v]
  rw [map_add, map_add, sub.quaternionMul_incl, sub'.quaternionMul_incl, sub.proj_incl, horth, add_zero]

theorem complementProjection_quaternionMul (a : ℍ) (v : V) : ρ' (P.quaternionMul a v) = Q.quaternionMul a (ρ' v) := by
  conv_lhs => rw [← hsum v]
  rw [map_add, map_add, sub.quaternionMul_incl, sub'.quaternionMul_incl, complementProjection_inclusion_eq_zero sub sub' horth, sub'.proj_incl, zero_add]
end

theorem map_fderiv_groupAction_of_intertwining {s' : ℕ} {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    {P' : QuaternionicRepresentation r s' V'} (h : P.IsQuaternionicUnitary) (h' : P'.IsQuaternionicUnitary) (R : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s') (hR : R 1 = 1)
    (π : V →L[ℝ] V') (hact : ∀ g v, π (P.groupAction g v) = P'.groupAction (R g) (π v)) (x : GaugeAmbientAlgebra r s) (v : V) :
    π (fderiv ℝ P.groupAction 1 x v) = fderiv ℝ P'.groupAction 1 (R x) (π v) := by
  have hP := QuaternionicActionDerivative.hasFDerivAt_groupAction h 1
  have hP' := QuaternionicActionDerivative.hasFDerivAt_groupAction h' (R 1)
  have e1 : HasFDerivAt (fun g => (ContinuousLinearMap.compL ℝ V V V' π) (P.groupAction g))
      ((ContinuousLinearMap.compL ℝ V V V' π) ∘L fderiv ℝ P.groupAction 1) 1 :=
    (ContinuousLinearMap.compL ℝ V V V' π).hasFDerivAt.comp 1 hP
  have e2 : HasFDerivAt (fun g => ((ContinuousLinearMap.compL ℝ V V' V').flip π) (P'.groupAction (R g)))
      (((ContinuousLinearMap.compL ℝ V V' V').flip π) ∘L (fderiv ℝ P'.groupAction (R 1) ∘L R)) 1 :=
    ((ContinuousLinearMap.compL ℝ V V' V').flip π).hasFDerivAt.comp 1 (hP'.comp 1 R.hasFDerivAt)
  have heq : (fun g => (ContinuousLinearMap.compL ℝ V V V' π) (P.groupAction g)) =
      fun g => ((ContinuousLinearMap.compL ℝ V V' V').flip π) (P'.groupAction (R g)) := by
    funext g; ext v; simp [hact]
  rw [heq] at e1
  have := congrArg (fun T => T x v) (e1.unique e2)
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply] at this
  rw [hR] at this
  exact this

theorem inner_infinitesimalActionDual_eq_inner_infinitesimalAction (P : QuaternionicRepresentation r s V) (v w : V) (ξ : InfinitesimalGaugeAlgebra r s) : ⟪P.infinitesimalActionDual v w, ξ⟫ = ⟪P.infinitesimalAction ξ v, w⟫ := by
  conv_rhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ξ]
  conv_lhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ξ]
  simp only [inner_sum, inner_smul_right, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, sum_inner, inner_smul_left, GaugeAlgebraCoordinates.inner_basisVector]
  simp [QuaternionicRepresentation.infinitesimalActionDual, mul_comm]

end FactorRestrictionExtension
end MonopoleEquations
