import MonopoleEquations.APrioriEstimates.SymbolPairingCurrentDivergence
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedCurrentDivergence

theorem norm_le_mul_of_forall_norm_le_mul {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] (x : PiLp 2 fun _ : Fin 4 => W)
    (y : PiLp 2 fun _ : Fin 4 => W') (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, ‖x i‖ ≤ c * ‖y i‖) :
    ‖x‖ ≤ c * ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

theorem norm_infinitesimalActionTensor_le (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) : ‖infinitesimalActionTensor a v‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction (r := 2) (s := 2) (V := RepresentationSpace)‖ * ‖v‖ * ‖a‖ :=
  norm_le_mul_of_forall_norm_le_mul _ _ _ (by positivity) fun i => by
    calc ‖bifundamentalDoubletFirstRep.infinitesimalAction (a i) v‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction (a i)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction (r := 2) (s := 2) (V := RepresentationSpace)‖ * ‖a i‖ * ‖v‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = _ := by ring

theorem norm_le_two_mul_of_forall_abs_le (x : RealFourSpace) {K : ℝ} (hK : 0 ≤ K) (h : ∀ i, |x i| ≤ K) : ‖x‖ ≤ 2 * K := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √((2 * K) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have : ∀ i, ‖x i‖ ^ 2 ≤ K ^ 2 := fun i => by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
        rw [Fin.sum_univ_four]
        nlinarith [this 0, this 1, this 2, this 3]
    _ = 2 * K := Real.sqrt_sq (by positivity)

@[irreducible] def selfDualCoeffAbsSum : ℝ := ∑ p : Fin 3 × Fin 4 × Fin 4, |selfDualFormCoeff p.1 p.2.1 p.2.2|

theorem abs_selfDualFormCoeff_le_selfDualCoeffAbsSum (b : Fin 3) (i j : Fin 4) : |selfDualFormCoeff b i j| ≤ selfDualCoeffAbsSum := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun p : Fin 3 × Fin 4 × Fin 4 => |selfDualFormCoeff p.1 p.2.1 p.2.2|)
    (fun p _ => abs_nonneg _) (Finset.mem_univ (b, i, j))
  unfold selfDualCoeffAbsSum
  exact h

theorem selfDualCoeffAbsSum_nonneg : 0 ≤ selfDualCoeffAbsSum := by unfold selfDualCoeffAbsSum; exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem selfDualCurrent_infinitesimalActionTensor_swap (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (b : Fin 3) (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.selfDualCurrent b (infinitesimalActionTensor a v) firstRepBasePointAtOne = bifundamentalDoubletFirstRep.selfDualCurrent b (infinitesimalActionTensor a firstRepBasePointAtOne) v := by
  refine PiLp.ext fun i => ?_
  simp only [QuaternionicRepresentation.selfDualCurrent, PiLp.toLp_apply, infinitesimalActionTensor_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← QuaternionicRepresentation.inner_polarizedMomentMap, ← QuaternionicRepresentation.inner_polarizedMomentMap, hV.polarizedMomentMap_comm]

theorem norm_selfDualCurrent_le (b : Fin 3) (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) :
    ‖bifundamentalDoubletFirstRep.selfDualCurrent b (infinitesimalActionTensor a firstRepBasePointAtOne) v‖ ≤ 8 * selfDualCoeffAbsSum * ‖bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne v‖ * ‖a‖ := by
  have h : ∀ i, |bifundamentalDoubletFirstRep.selfDualCurrent b (infinitesimalActionTensor a firstRepBasePointAtOne) v i| ≤ 4 * selfDualCoeffAbsSum * ‖bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne v‖ * ‖a‖ := by
    intro i
    simp only [QuaternionicRepresentation.selfDualCurrent, PiLp.toLp_apply, infinitesimalActionTensor_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j, |selfDualFormCoeff b i j * ⟪bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits b) (bifundamentalDoubletFirstRep.infinitesimalAction (a j) firstRepBasePointAtOne), v⟫| ≤
        selfDualCoeffAbsSum * ‖bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne v‖ * ‖a‖ := by
      intro j
      rw [← QuaternionicRepresentation.inner_polarizedMomentMap, abs_mul, mul_assoc]
      refine mul_le_mul (abs_selfDualFormCoeff_le_selfDualCoeffAbsSum b i j) ?_ (abs_nonneg _) selfDualCoeffAbsSum_nonneg
      refine (abs_real_inner_le_norm _ _).trans ?_
      gcongr
      exact PiLp.norm_apply_le a j
    refine (Finset.sum_le_sum fun j _ => this j).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring_nf; rfl
  have := norm_le_two_mul_of_forall_abs_le _ (by have := selfDualCoeffAbsSum_nonneg; positivity) h
  linarith

end PerturbedCurrentDivergence
end MonopoleEquations
