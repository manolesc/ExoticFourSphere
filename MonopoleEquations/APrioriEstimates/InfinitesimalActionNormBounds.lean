import MonopoleEquations.APrioriEstimates.PerturbedTwistedConnection
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace PerturbedConnectionInequality

def infinitesimalActionComponents (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) : CotangentTensor RepresentationSpace := WithLp.toLp 2 fun i => bifundamentalDoubletFirstRep.infinitesimalAction (a i) v

@[simp] theorem infinitesimalActionComponents_apply (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) (i : Fin 4) : infinitesimalActionComponents a v i = bifundamentalDoubletFirstRep.infinitesimalAction (a i) v := rfl

abbrev infinitesimalActionNorm : ℝ := ‖bifundamentalDoubletFirstRep.infinitesimalAction (r := 2) (s := 2) (V := RepresentationSpace)‖
abbrev polarizedMomentMapNormSum : ℝ := ∑ a : Fin 3, ‖bifundamentalDoubletFirstRep.polarizedMomentMap (r := 2) (s := 2) (V := RepresentationSpace) a‖
abbrev couplingScaleNorm : ℝ := ‖InfinitesimalGaugeAlgebra.couplingScale (r := 2) (s := 2) firstRepCouplings‖
abbrev momentMapBoundConstant : ℝ := couplingScaleNorm * polarizedMomentMapNormSum ^ 2 * (3 * ‖firstRepBasePointAtOne‖ + 1)
abbrev diagonalActionBoundConstant : ℝ := infinitesimalActionNorm * ‖diagonalImagUnit‖ + 1

theorem norm_le_mul_norm_of_forall_le {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W']
    (x : PiLp 2 fun _ : Fin 4 => W) (y : PiLp 2 fun _ : Fin 4 => W') (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, ‖x i‖ ≤ c * ‖y i‖) : ‖x‖ ≤ c * ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

theorem abs_apply_le_norm (w : SelfDualTensor ℝ) (a : Fin 3) : |w a| ≤ ‖w‖ := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) w
  have h2 : ‖w a‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ a)
  rw [← Real.norm_eq_abs]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h]; exact h2)

theorem norm_infinitesimalAction_le (ξ : RankTwoGaugeAlgebra) (v : RepresentationSpace) : ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ v‖ ≤ infinitesimalActionNorm * ‖ξ‖ * ‖v‖ :=
  ContinuousLinearMap.le_opNorm₂ _ _ _

theorem norm_polarizedMomentMap_le (a : Fin 3) (v w : RepresentationSpace) : ‖bifundamentalDoubletFirstRep.polarizedMomentMap a v w‖ ≤ polarizedMomentMapNormSum * ‖v‖ * ‖w‖ := by
  have h1 : ‖bifundamentalDoubletFirstRep.polarizedMomentMap (r := 2) (s := 2) (V := RepresentationSpace) a‖ ≤ polarizedMomentMapNormSum :=
    Finset.single_le_sum (f := fun b => ‖bifundamentalDoubletFirstRep.polarizedMomentMap (r := 2) (s := 2) (V := RepresentationSpace) b‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  calc ‖bifundamentalDoubletFirstRep.polarizedMomentMap a v w‖ ≤ ‖bifundamentalDoubletFirstRep.polarizedMomentMap (r := 2) (s := 2) (V := RepresentationSpace) a‖ * ‖v‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ polarizedMomentMapNormSum * ‖v‖ * ‖w‖ := by gcongr

theorem norm_couplingScale_le (ξ : RankTwoGaugeAlgebra) : ‖InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings ξ‖ ≤ couplingScaleNorm * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _

theorem norm_infinitesimalActionComponents_le (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) : ‖infinitesimalActionComponents a v‖ ≤ infinitesimalActionNorm * ‖v‖ * ‖a‖ :=
  norm_le_mul_norm_of_forall_le _ _ _ (by positivity) fun i => by
    calc ‖bifundamentalDoubletFirstRep.infinitesimalAction (a i) v‖ ≤ infinitesimalActionNorm * ‖a i‖ * ‖v‖ := norm_infinitesimalAction_le _ _
      _ = infinitesimalActionNorm * ‖v‖ * ‖a i‖ := by ring

theorem inner_infinitesimalActionComponents_basePoint_eq_zero (a : CotangentTensor RankTwoGaugeAlgebra) (B : CotangentTensor RepresentationSpace) (hB : ∀ i, B i ∈ normalSlice) : ⟪B, infinitesimalActionComponents a firstRepBasePointAtOne⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [infinitesimalActionComponents_apply, real_inner_comm]
  exact hB i (a i)

theorem sq_norm_sub_le_inner_cross (a' : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) (B : CotangentTensor RepresentationSpace) (hB : ∀ i, B i ∈ normalSlice) :
    ‖B‖ ^ 2 - infinitesimalActionNorm * ‖v‖ * ‖a'‖ * ‖B‖ - infinitesimalActionNorm * ‖v‖ * ‖a'‖ * ‖B + infinitesimalActionComponents a' firstRepBasePointAtOne + infinitesimalActionComponents a' v‖ ≤
      ⟪B + infinitesimalActionComponents a' v, B + infinitesimalActionComponents a' firstRepBasePointAtOne + infinitesimalActionComponents a' v⟫ := by
  set R := infinitesimalActionComponents a' v
  set B' := B + infinitesimalActionComponents a' firstRepBasePointAtOne + R
  have hR : ‖R‖ ≤ infinitesimalActionNorm * ‖v‖ * ‖a'‖ := norm_infinitesimalActionComponents_le a' v
  have e1 : ⟪B + R, B'⟫ = ‖B‖ ^ 2 + ⟪B, R⟫ + ⟪R, B'⟫ := by
    simp only [B', inner_add_left, inner_add_right, inner_infinitesimalActionComponents_basePoint_eq_zero a' B hB, real_inner_self_eq_norm_sq]; ring
  have i1 := abs_le.1 (abs_real_inner_le_norm B R)
  have i2 := abs_le.1 (abs_real_inner_le_norm R B')
  have j1 : ‖B‖ * ‖R‖ ≤ ‖B‖ * (infinitesimalActionNorm * ‖v‖ * ‖a'‖) := mul_le_mul_of_nonneg_left hR (norm_nonneg _)
  have j2 : ‖R‖ * ‖B'‖ ≤ (infinitesimalActionNorm * ‖v‖ * ‖a'‖) * ‖B'‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)
  rw [e1]
  nlinarith

end PerturbedConnectionInequality
end MonopoleEquations
