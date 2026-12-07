import MonopoleEquations.ConnectionsAndCurvature.FactorRestrictionGaugeAlgebra
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace FactorRestriction

variable {r s s' : ℕ} {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {P : QuaternionicRepresentation r s V} {P' : QuaternionicRepresentation r s' V'}
  {σ : Fin s' → Fin s} {ι : V' →L[ℝ] V} {ρ : V →L[ℝ] V'}

theorem inner_projection_eq_inner_inclusion (h : IsSubrepresentation P' P σ ι ρ) (u : V) (w : V') : ⟪ρ u, w⟫ = ⟪u, ι w⟫ := by
  rw [real_inner_comm, ← h.inner_incl_eq_inner_proj, real_inner_comm]

theorem inclusion_injective (h : IsSubrepresentation P' P σ ι ρ) {v w : V'} (hvw : ι v = ι w) : v = w := by
  rw [← h.proj_incl v, hvw, h.proj_incl]

theorem projection_quaternionMul (hP : P.IsQuaternionicUnitary) (hP' : P'.IsQuaternionicUnitary) (h : IsSubrepresentation P' P σ ι ρ) (a : ℍ) (v : V) :
    ρ (P.quaternionMul a v) = P'.quaternionMul a (ρ v) := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_projection_eq_inner_inclusion h, hP.inner_quaternionMul_left, h.quaternionMul_incl, ← inner_projection_eq_inner_inclusion h, hP'.inner_quaternionMul_left]

theorem projection_groupAction (hP : P.IsQuaternionicUnitary) (hP' : P'.IsQuaternionicUnitary) (h : IsSubrepresentation P' P σ ι ρ) (g : GaugeAmbientAlgebra r s) (v : V) :
    ρ (P.groupAction g v) = P'.groupAction (GaugeAmbientAlgebra.restrict σ g) (ρ v) := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_projection_eq_inner_inclusion h, hP.inner_groupAction_left, h.groupAction_incl, ← inner_projection_eq_inner_inclusion h, hP'.inner_groupAction_left, FactorRestriction.restrict_star]

theorem infinitesimalAction_inclusion (hP : P.IsQuaternionicUnitary) (hP' : P'.IsQuaternionicUnitary) (h : IsSubrepresentation P' P σ ι ρ) (ξ : InfinitesimalGaugeAlgebra r s) (v : V') :
    P.infinitesimalAction ξ (ι v) = ι (P'.infinitesimalAction (InfinitesimalGaugeAlgebra.restrict σ ξ) v) := by
  have e1 : (fun g => P.groupAction g (ι v)) = fun g => ι (P'.groupAction (restrictCLM σ g) v) :=
    funext fun g => h.groupAction_incl g v
  have h1 : HasFDerivAt (fun g => P.groupAction g (ι v))
      ((ContinuousLinearMap.apply ℝ V (ι v)) ∘L fderiv ℝ P.groupAction 1) 1 :=
    (ContinuousLinearMap.apply ℝ V (ι v)).hasFDerivAt.comp 1 (QuaternionicActionDerivative.hasFDerivAt_groupAction hP 1)
  have h2 : HasFDerivAt (fun g => ι (P'.groupAction (restrictCLM σ g) v))
      (ι ∘L (ContinuousLinearMap.apply ℝ V' v) ∘L fderiv ℝ P'.groupAction (restrictCLM σ 1) ∘L restrictCLM σ) 1 :=
    ι.hasFDerivAt.comp 1 ((ContinuousLinearMap.apply ℝ V' v).hasFDerivAt.comp 1
      ((QuaternionicActionDerivative.hasFDerivAt_groupAction hP' (restrictCLM σ 1)).comp 1 (restrictCLM σ).hasFDerivAt))
  rw [← e1] at h2
  have := congrArg (fun L => L (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1.unique h2)
  exact this

theorem polarizedMomentMap_inclusion (hP : P.IsQuaternionicUnitary) (hP' : P'.IsQuaternionicUnitary) (h : IsSubrepresentation P' P σ ι ρ) (a : Fin 3) (v w : V')
    (α : GaugeAlgebraBasisIndex r s') : P.polarizedMomentMap a (ι v) (ι w) (Sum.map id σ α) = P'.polarizedMomentMap a v w α := by
  rw [QuaternionicRepresentation.polarizedMomentMap_apply, QuaternionicRepresentation.polarizedMomentMap_apply, infinitesimalAction_inclusion hP hP' h, FactorRestriction.restrict_basisVector_sumMap σ h.injective_factorIndex, h.quaternionMul_incl, h.inner_incl_eq_inner_proj, h.proj_incl]

theorem polarizedMomentMap_inclusion_of_not_mem_range (hP : P.IsQuaternionicUnitary) (hP' : P'.IsQuaternionicUnitary) (h : IsSubrepresentation P' P σ ι ρ) (a : Fin 3) (v w : V')
    {b : Fin s} (hb : b ∉ Set.range σ) : P.polarizedMomentMap a (ι v) (ι w) (.inr b) = 0 := by
  rw [QuaternionicRepresentation.polarizedMomentMap_apply, infinitesimalAction_inclusion hP hP' h, FactorRestriction.restrict_basisVector_eq_zero_of_not_mem_range σ hb]; simp

end FactorRestriction
end MonopoleEquations
