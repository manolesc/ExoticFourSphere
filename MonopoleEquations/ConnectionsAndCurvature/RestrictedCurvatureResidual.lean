import MonopoleEquations.ConnectionsAndCurvature.RestrictedFieldStrength
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace FactorRestriction

variable {r s s' : ℕ} {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {P : QuaternionicRepresentation r s V} {P' : QuaternionicRepresentation r s' V'}
  {σ : Fin s' → Fin s} {ι : V' →L[ℝ] V} {ρ : V →L[ℝ] V'}

theorem chiralOperator_eq_inclusion (hP : P.IsQuaternionicUnitary) (hP' : P'.IsQuaternionicUnitary) (h : IsSubrepresentation P' P σ ι ρ) (e : Frame) (A : GaugePotential r s)
    {Φ : RealFourSpace → V} {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U)
    (hΦ : DifferentiableAt ℝ (fun y => ρ (Φ y)) x) (hfix : ∀ y ∈ U, ι (ρ (Φ y)) = Φ y) :
    P.chiralOperator e A Φ x = ι (P'.chiralOperator e (GaugePotential.restrict σ A) (fun y => ρ (Φ y)) x) := by
  have hd : ∀ i, e.directionalDeriv i Φ x = ι (e.directionalDeriv i (fun y => ρ (Φ y)) x) := by
    intro i
    rw [← Frame.directionalDeriv_continuousLinearMap ι hΦ i]
    exact Frame.directionalDeriv_congr (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (hfix y hy).symm) i
  unfold QuaternionicRepresentation.chiralOperator covariantFirstOrderOperator
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, QuaternionicRepresentation.symbol, ContinuousLinearMap.add_apply, hd i]
  conv_lhs => rw [← hfix x hx]
  rw [h.quaternionMul_incl, infinitesimalAction_inclusion hP hP' h, gaugePotential_restrict_apply, ← map_add, ← map_add, h.quaternionMul_incl]

theorem restrict_polarizedMomentMap_inclusion (hP : P.IsQuaternionicUnitary) (hP' : P'.IsQuaternionicUnitary) (h : IsSubrepresentation P' P σ ι ρ) (a : Fin 3) (w : V') :
    InfinitesimalGaugeAlgebra.restrict σ (P.polarizedMomentMap a (ι w) (ι w)) = P'.polarizedMomentMap a w w := by
  ext α; rw [infinitesimalGaugeAlgebra_restrict_apply, polarizedMomentMap_inclusion hP hP' h]

theorem restrict_curvatureResidual (hP : P.IsQuaternionicUnitary) (hP' : P'.IsQuaternionicUnitary) (h : IsSubrepresentation P' P σ ι ρ) (t : GaugeFactor r s → ℝ)
    (e : Frame) {A : GaugePotential r s} {Φ : RealFourSpace → V} {Φ' : RealFourSpace → V'} {x : RealFourSpace}
    (hA : DifferentiableAt ℝ A x) (hfix : ι (Φ' x) = Φ x) :
    selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) (P.curvatureResidual t e A Φ x) = P'.curvatureResidual (t ∘ GaugeFactor.inclusion σ) e (GaugePotential.restrict σ A) Φ' x := by
  unfold QuaternionicRepresentation.curvatureResidual
  rw [map_sub, selfDualFieldStrength_restrict σ e hA]
  congr 1
  refine PiLp.ext fun a => ?_
  rw [selfDualTensorMap_one_apply]
  simp only [QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply]
  rw [restrict_couplingScale, ← hfix, restrict_polarizedMomentMap_inclusion hP hP' h]

theorem scaledMomentMap_inclusion_of_not_mem_range (hP : P.IsQuaternionicUnitary) (hP' : P'.IsQuaternionicUnitary) (h : IsSubrepresentation P' P σ ι ρ) (t : GaugeFactor r s → ℝ)
    (w : V') (m : Fin 3) {b : Fin s} (hb : b ∉ Set.range σ) :
    P.scaledMomentMap t (ι w) (ι w) m (.inr b) = 0 := by
  simp [QuaternionicRepresentation.scaledMomentMap, InfinitesimalGaugeAlgebra.couplingScale_apply, polarizedMomentMap_inclusion_of_not_mem_range hP hP' h _ _ _ hb]

end FactorRestriction
end MonopoleEquations
