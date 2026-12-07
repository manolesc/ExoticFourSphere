import MonopoleEquations.ProductDecompositionDegree.FactorAdjointActionTransition
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FactorRestrictionExtension
variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {Q : QuaternionicRepresentation r s W} {σ : Fin s₁ → Fin s}
  {ι : V₁ →L[ℝ] V} {ρ : V →L[ℝ] V₁} {ι' : W →L[ℝ] V} {ρ' : V →L[ℝ] W} {b₀ : Fin s}

section
variable (hW : FibreAlgebraOperationsContinuousLinear) (hpas : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) {l : GaugeAmbientAlgebra r s₁ →L[ℝ] W →L[ℝ] W}
  (hl : ∀ g : GaugeAmbientAlgebra r s, g.2 b₀ = 1 → Q.groupAction g = l (GaugeAmbientAlgebra.restrict σ g))
include hW hpas hl

theorem liftLinearPart_gaugeToFibreAlgebra_add_liftConstPart (g : GaugeAmbientAlgebra r s) (hg1 : g.2 b₀ = 1) :
    liftLinearPart σ ι ρ ι' ρ' l (P₁.gaugeToFibreAlgebra (GaugeAmbientAlgebra.restrict σ g)) + liftConstPart V b₀ = P.gaugeToFibreAlgebra g := by
  have hP := hpas.isQuaternionicUnitary.1
  have hP₁ := hpas.isQuaternionicUnitary.2.1
  have hσ := hpas.isSubrepresentation_base.injective_factorIndex
  have hb := hpas.circleIndex_isCompl_range.1
  have hidx := hpas.circleIndex_isCompl_range.2
  obtain ⟨t1, t2, t3, t₄⟩ := parts_gaugeToFibreAlgebra hW hP₁ (GaugeAmbientAlgebra.restrict σ g)
  obtain ⟨u1, u2, u3, u4⟩ := parts_gaugeToFibreAlgebra hW hP g
  obtain ⟨g1, a1, p1, m1⟩ := parts_liftLinearPart (σ := σ) (ι := ι) (ρ := ρ) (ι' := ι') (ρ' := ρ') hW hP l
    (P₁.gaugeToFibreAlgebra (GaugeAmbientAlgebra.restrict σ g))
  obtain ⟨g0, a0, p0, m0⟩ := parts_liftConstPart (V := V) (b₀ := b₀) hW hP
  obtain ⟨ag, aa, ap, am⟩ := fibreAlgebra_add_parts hW hP (liftLinearPart σ ι ρ ι' ρ' l (P₁.gaugeToFibreAlgebra (GaugeAmbientAlgebra.restrict σ g))) (liftConstPart V b₀)
  refine fibreAlgebra_ext hW hP ?_ ?_ ?_ ?_
  · rw [ag, g1, g0, t1, u1]
    refine gaugeAmbientAlgebra_ext_of_cover hidx ?_ ?_ (fun b' => ?_)
    · simp [extendByConst, GaugeAmbientAlgebra.restrict]
    · rw [Prod.snd_add, Pi.add_apply, extendByConst_snd_apply_of_not_mem_range hb, hg1]; simp
    · have hne : σ b' ≠ b₀ := fun h => hb ⟨b', h⟩
      rw [Prod.snd_add, Pi.add_apply, extendByConst_snd_apply_image hσ]
      simp [Pi.single_apply, hne, GaugeAmbientAlgebra.restrict]
  · rw [aa, a1, a0, t2, u2]
    ext1 ξ
    conv_rhs => rw [← extendByZero_restrict_add_smul_basisVector hσ hb hidx (InfinitesimalGaugeAlgebra.adjointAction g ξ)]
    rw [restrict_adjointAction, circleFactorCoord_adjointAction, hg1]
    simp
  · rw [ap, p1, p0, t3, t1, u3, ← hl g hg1]
    ext1 v
    conv_rhs => rw [← hpas.incl_proj_add_incl_proj_eq v]
    simp [hpas.isSubrepresentation_base.groupAction_incl, hpas.isSubrepresentation_complement.groupAction_incl]; rfl
  · rw [am, m1, m0, t₄, t1, u4, ← hl g hg1]
    ext1 v
    conv_rhs => rw [← hpas.incl_proj_add_incl_proj_eq v]
    simp [hpas.isSubrepresentation_base.groupAction_incl, hpas.isSubrepresentation_complement.groupAction_incl]; rfl
end

end FactorRestrictionExtension
end MonopoleEquations
