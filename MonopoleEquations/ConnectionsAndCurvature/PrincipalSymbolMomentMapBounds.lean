import MonopoleEquations.ConnectionsAndCurvature.ElementaryAbsorptionInequalities
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CutoffEnergyDensityEstimate

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem principalSymbol_covariantDeriv_twistedConnection_eq (hW : SelfDualCurrentIdentities) (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) (Ψ : RealFourSpace → V) (x : RealFourSpace)
    (f : RealFourSpace → ℝ) (hD : P.chiralOperator e A Ψ x = (1 / 4 : ℝ) • ∑ k, e.directionalDeriv k f x • P.symbol k (Ψ x)) :
    principalSymbol P.symbol (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient (1 / 4) f)) Ψ x) =
      -∑ i, P.symbol i (P.quaternionMul (e.connectionFormJKPart x i) (Ψ x)) := by
  rw [← firstOrderOperator_eq_principalSymbol, (hW.firstOrderOperator_twistedConnection_eq e A Ψ x hP).1, hD]
  have h2 := (hW.firstOrderOperator_twistedConnection_eq e A Ψ x hP).2 (1 / 4) f
  simp only [map_sub, ContinuousLinearMap.sub_apply, Finset.sum_sub_distrib]
  rw [h2, neg_smul]
  abel

theorem norm_principalSymbol_covariantDeriv_le (hW : SelfDualCurrentIdentities) (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) (Ψ : RealFourSpace → V) (x : RealFourSpace)
    (f : RealFourSpace → ℝ) (hD : P.chiralOperator e A Ψ x = (1 / 4 : ℝ) • ∑ k, e.directionalDeriv k f x • P.symbol k (Ψ x)) :
    ‖principalSymbol P.symbol (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient (1 / 4) f)) Ψ x)‖ ≤ 2 * ‖e.connectionFormJKPart x‖ * ‖Ψ x‖ := by
  rw [principalSymbol_covariantDeriv_twistedConnection_eq hW hP e A Ψ x f hD, norm_neg]
  exact (hW.algebraic_identities (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient (1 / 4) f)) Ψ x) (Ψ x) hP).2.2.2.2.2 (e.connectionFormJKPart x)

theorem inner_selfDualFieldStrength_momentMap {t : GaugeFactor r s → ℝ} {e : Frame} {A : GaugePotential r s} {v : V} {x : RealFourSpace}
    (h : selfDualFieldStrength e A x = P.scaledMomentMap t v v) (m : Fin 3) :
    ⟪selfDualFieldStrength e A x m, P.momentMap v m⟫ = ⟪InfinitesimalGaugeAlgebra.couplingScale t (P.momentMap v m), P.momentMap v m⟫ := by
  rw [h]; rfl

theorem inner_couplingScale_self_nonneg {t : GaugeFactor r s → ℝ} (ht : ∀ φ, 0 ≤ t φ) (ξ : InfinitesimalGaugeAlgebra r s) :
    0 ≤ ⟪InfinitesimalGaugeAlgebra.couplingScale t ξ, ξ⟫ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun α _ => ?_
  have : (InfinitesimalGaugeAlgebra.couplingScale t ξ) α = t α.factor * ξ α := rfl
  rw [this, real_inner_eq_re_inner, RCLike.inner_apply]
  simp only [conj_trivial, RCLike.re_to_real]
  nlinarith [ht α.factor, sq_nonneg (ξ α), mul_nonneg (ht α.factor) (sq_nonneg (ξ α))]

theorem sum_inner_selfDualFieldStrength_momentMap {t : GaugeFactor r s → ℝ} {e : Frame} {A : GaugePotential r s} {v : V} {x : RealFourSpace}
    (h : selfDualFieldStrength e A x = P.scaledMomentMap t v v) : ∑ m, ⟪selfDualFieldStrength e A x m, P.momentMap v m⟫ = P.weightedMomentMapNormSq t v := by
  rw [QuaternionicRepresentation.weightedMomentMapNormSq_eq_sum_inner]
  exact Finset.sum_congr rfl fun m _ => inner_selfDualFieldStrength_momentMap h m

theorem antiholomorphicPartNormSq_nonneg (B : CotangentTensor V) : 0 ≤ P.antiholomorphicPartNormSq B := by unfold QuaternionicRepresentation.antiholomorphicPartNormSq; positivity

theorem norm_selfDualCurrent_add_le (hW : SelfDualCurrentIdentities) (hP : P.IsQuaternionicUnitary) (B : CotangentTensor V) (v : V) :
    ‖P.selfDualCurrent 1 B v + P.selfDualCurrent 2 B v‖ ≤ 2 * ‖B‖ * ‖v‖ := by
  have h := (hW.algebraic_identities B v hP).2.2.1
  have := norm_add_le (P.selfDualCurrent 1 B v) (P.selfDualCurrent 2 B v)
  linarith [h 1, h 2]

theorem abs_currentDivergenceError_add_le (hW : SelfDualCurrentIdentities) (hP : P.IsQuaternionicUnitary) (κ : CotangentTensor ℍ) (B : CotangentTensor V) (v : V) :
    |P.currentDivergenceError 1 κ B v + P.currentDivergenceError 2 κ B v| ≤ 16 * ‖κ‖ * ‖B‖ * ‖v‖ := by
  have h := (hW.algebraic_identities B v hP).2.2.2.2.1
  have := abs_add_le (P.currentDivergenceError 1 κ B v) (P.currentDivergenceError 2 κ B v)
  linarith [h 1 κ, h 2 κ]

end CutoffEnergyDensityEstimate
end MonopoleEquations
