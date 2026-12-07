import MonopoleEquations.LinearizationLimits.OrthogonalSumNorms
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CokernelEstimates

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_couplingScale_le (t : GaugeFactor r s → ℝ) (ξ : InfinitesimalGaugeAlgebra r s) : ‖InfinitesimalGaugeAlgebra.couplingScale t ξ‖ ≤ ‖t‖ * ‖ξ‖ := by
  have h1 : ‖InfinitesimalGaugeAlgebra.couplingScale t ξ‖ ^ 2 ≤ (‖t‖ * ‖ξ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    have e : (InfinitesimalGaugeAlgebra.couplingScale t ξ) α = t α.factor * ξ α := rfl
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    have := norm_le_pi_norm t α.factor
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg (t α.factor), sq_abs (t α.factor)])
      (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' h1 (by positivity)).2

def momentMapBoundConstant (P : QuaternionicRepresentation r s V) : ℝ := Real.sqrt (∑ a : Fin 3, ‖P.polarizedMomentMap a‖ ^ 2)

theorem norm_scaledMomentMap_le (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (v w : V) :
    ‖P.scaledMomentMap τ v w‖ ≤ momentMapBoundConstant P * (‖τ‖ * ‖v‖ * ‖w‖) := by
  have hy : 0 ≤ ‖τ‖ * ‖v‖ * ‖w‖ := by positivity
  have h1 : ‖P.scaledMomentMap τ v w‖ ^ 2 ≤ (∑ a : Fin 3, ‖P.polarizedMomentMap a‖ ^ 2) * (‖τ‖ * ‖v‖ * ‖w‖) ^ 2 := by
    rw [QuaternionicRepresentation.scaledMomentMap, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have h2 : ‖InfinitesimalGaugeAlgebra.couplingScale τ (P.polarizedMomentMap a v w)‖ ≤ ‖P.polarizedMomentMap a‖ * (‖τ‖ * ‖v‖ * ‖w‖) := by
      calc ‖InfinitesimalGaugeAlgebra.couplingScale τ (P.polarizedMomentMap a v w)‖ ≤ ‖τ‖ * ‖P.polarizedMomentMap a v w‖ := norm_couplingScale_le _ _
        _ ≤ ‖τ‖ * (‖P.polarizedMomentMap a‖ * ‖v‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm₂ _ _ _) (norm_nonneg _)
        _ = _ := by ring
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    simpa [mul_pow] using h3
  have h4 : ‖P.scaledMomentMap τ v w‖ ≤ Real.sqrt ((∑ a : Fin 3, ‖P.polarizedMomentMap a‖ ^ 2) * (‖τ‖ * ‖v‖ * ‖w‖) ^ 2) :=
    Real.le_sqrt_of_sq_le h1
  rwa [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hy] at h4

theorem norm_sum_apply_infinitesimalAction_le (P : QuaternionicRepresentation r s V) (g : Fin 4 → V →L[ℝ] V) (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (v : V) :
    ‖∑ i, g i (P.infinitesimalAction (α i) v)‖ ≤ ((∑ i, ‖g i‖) * ‖P.infinitesimalAction‖) * (‖α‖ * ‖v‖) := by
  calc ‖∑ i, g i (P.infinitesimalAction (α i) v)‖ ≤ ∑ i, ‖g i (P.infinitesimalAction (α i) v)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖g i‖ * (‖P.infinitesimalAction‖ * ‖α‖ * ‖v‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      calc ‖P.infinitesimalAction (α i) v‖ ≤ ‖P.infinitesimalAction‖ * ‖α i‖ * ‖v‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ ‖P.infinitesimalAction‖ * ‖α‖ * ‖v‖ := by
          gcongr
          exact PiLp.norm_apply_le α i
    _ = _ := by rw [← Finset.sum_mul]; ring
end

end CokernelEstimates
end MonopoleEquations
