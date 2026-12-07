import MonopoleEquations.APrioriEstimates.NonlinearCurrentLinearity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace PerturbationNonlinearCurrent

def infinitesimalActionComponents (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) : CotangentTensor RepresentationSpace := WithLp.toLp 2 fun i => bifundamentalDoubletFirstRep.infinitesimalAction (a i) v
@[simp] theorem infinitesimalActionComponents_apply (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) (i : Fin 4) : infinitesimalActionComponents a v i = bifundamentalDoubletFirstRep.infinitesimalAction (a i) v := rfl

def polarizedMomentMapNormSum : ℝ := ‖bifundamentalDoubletFirstRep.polarizedMomentMap 1‖ + ‖bifundamentalDoubletFirstRep.polarizedMomentMap 2‖
def currentBoundConstant : ℝ := 2 + 16 * (polarizedMomentMapNormSum * (2 * ‖firstRepBasePointAtOne‖ + 1))
def errorBoundConstant : ℝ := 16 * (1 + ‖bifundamentalDoubletFirstRep.infinitesimalAction‖ * (‖firstRepBasePointAtOne‖ + 1) ^ 2)
def combinedBoundConstant : ℝ := polarizedMomentMapNormSum ^ 2 + ‖diagonalImagUnit‖ * polarizedMomentMapNormSum + errorBoundConstant + currentBoundConstant + 1

theorem polarizedMomentMapNormSum_nonneg : 0 ≤ polarizedMomentMapNormSum := by unfold polarizedMomentMapNormSum; positivity
theorem currentBoundConstant_pos : 0 < currentBoundConstant := by have := polarizedMomentMapNormSum_nonneg; unfold currentBoundConstant; positivity
theorem errorBoundConstant_lower_bounds : 16 ≤ errorBoundConstant ∧ 16 * (‖bifundamentalDoubletFirstRep.infinitesimalAction‖ * (‖firstRepBasePointAtOne‖ + 1) ^ 2) ≤ errorBoundConstant := by
  unfold errorBoundConstant; constructor <;> nlinarith [norm_nonneg bifundamentalDoubletFirstRep.infinitesimalAction, sq_nonneg (‖firstRepBasePointAtOne‖ + 1),
    mul_nonneg (norm_nonneg bifundamentalDoubletFirstRep.infinitesimalAction) (sq_nonneg (‖firstRepBasePointAtOne‖ + 1))]
theorem combinedBoundConstant_lower_bounds : polarizedMomentMapNormSum ^ 2 ≤ combinedBoundConstant ∧ ‖diagonalImagUnit‖ * polarizedMomentMapNormSum ≤ combinedBoundConstant ∧ errorBoundConstant ≤ combinedBoundConstant ∧ currentBoundConstant ≤ combinedBoundConstant ∧ 0 < combinedBoundConstant := by
  have h1 := polarizedMomentMapNormSum_nonneg
  have h2 : 0 ≤ ‖diagonalImagUnit‖ * polarizedMomentMapNormSum := by positivity
  have h3 : 0 ≤ errorBoundConstant := le_trans (by norm_num) errorBoundConstant_lower_bounds.1
  have h4 := currentBoundConstant_pos
  unfold combinedBoundConstant
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg polarizedMomentMapNormSum]

theorem norm_polarizedMomentMap_le (b : Fin 3) (hb : b ≠ 0) (v w : RepresentationSpace) : ‖bifundamentalDoubletFirstRep.polarizedMomentMap b v w‖ ≤ polarizedMomentMapNormSum * ‖v‖ * ‖w‖ := by
  have hC : ‖bifundamentalDoubletFirstRep.polarizedMomentMap b‖ ≤ polarizedMomentMapNormSum := by
    unfold polarizedMomentMapNormSum
    fin_cases b
    · exact absurd rfl hb
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  calc ‖bifundamentalDoubletFirstRep.polarizedMomentMap b v w‖ ≤ ‖bifundamentalDoubletFirstRep.polarizedMomentMap b‖ * ‖v‖ * ‖w‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ polarizedMomentMapNormSum * ‖v‖ * ‖w‖ := by gcongr

theorem unitSelfDualI_eq_zero_of_ne_zero (b : Fin 3) (hb : b ≠ 0) : unitSelfDualI b = 0 := by
  fin_cases b
  · exact absurd rfl hb
  · simp [unitSelfDualI]
  · simp [unitSelfDualI]

theorem polarizedMomentMap_basePoint_eq_zero (htm : ∀ b, bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne firstRepBasePointAtOne b = unitSelfDualI b • diagonalImagUnit) (b : Fin 3) (hb : b ≠ 0) :
    bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne firstRepBasePointAtOne = 0 := by
  have h := htm b
  simp only [QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply] at h
  rw [unitSelfDualI_eq_zero_of_ne_zero b hb, zero_smul] at h
  have := norm_sq_div_two_le_inner_couplingScale (bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne firstRepBasePointAtOne)
  rw [h, inner_zero_left] at this
  have h2 : ‖bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne firstRepBasePointAtOne‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem norm_infinitesimalActionComponents_le (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) : ‖infinitesimalActionComponents a v‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction‖ * ‖v‖ * ‖a‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [infinitesimalActionComponents_apply]
  have : ‖bifundamentalDoubletFirstRep.infinitesimalAction (a i) v‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction‖ * ‖v‖ * ‖a i‖ := by
    calc ‖bifundamentalDoubletFirstRep.infinitesimalAction (a i) v‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction‖ * ‖a i‖ * ‖v‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
      _ = _ := by ring
  calc ‖bifundamentalDoubletFirstRep.infinitesimalAction (a i) v‖ ^ 2 ≤ (‖bifundamentalDoubletFirstRep.infinitesimalAction‖ * ‖v‖ * ‖a i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = (‖bifundamentalDoubletFirstRep.infinitesimalAction‖ * ‖v‖) ^ 2 * ‖a i‖ ^ 2 := by ring

theorem norm_selfDualCurrent_infinitesimalAction_le (b : Fin 3) (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) :
    ‖bifundamentalDoubletFirstRep.selfDualCurrent b (infinitesimalActionComponents a v) v‖ ≤ 8 * (‖bifundamentalDoubletFirstRep.polarizedMomentMap b v v‖ * ‖a‖) := by
  have h4 : 0 ≤ 4 * (‖bifundamentalDoubletFirstRep.polarizedMomentMap b v v‖ * ‖a‖) := by positivity
  calc ‖bifundamentalDoubletFirstRep.selfDualCurrent b (infinitesimalActionComponents a v) v‖ ≤ 2 * (4 * (‖bifundamentalDoubletFirstRep.polarizedMomentMap b v v‖ * ‖a‖)) := norm_le_two_mul_of_forall_abs_le _ h4 fun i => by
        simp only [QuaternionicRepresentation.selfDualCurrent, PiLp.toLp_apply, infinitesimalActionComponents_apply, ← QuaternionicRepresentation.inner_polarizedMomentMap]
        calc |∑ j, selfDualFormCoeff b i j * ⟪bifundamentalDoubletFirstRep.polarizedMomentMap b v v, a j⟫| ≤ ∑ j, |selfDualFormCoeff b i j * ⟪bifundamentalDoubletFirstRep.polarizedMomentMap b v v, a j⟫| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin 4, ‖bifundamentalDoubletFirstRep.polarizedMomentMap b v v‖ * ‖a‖ := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              calc |selfDualFormCoeff b i j| * |⟪bifundamentalDoubletFirstRep.polarizedMomentMap b v v, a j⟫| ≤ 1 * (‖bifundamentalDoubletFirstRep.polarizedMomentMap b v v‖ * ‖a j‖) :=
                    mul_le_mul (abs_selfDualFormCoeff_le_one b i j) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
                _ ≤ ‖bifundamentalDoubletFirstRep.polarizedMomentMap b v v‖ * ‖a‖ := by
                    rw [one_mul]; gcongr; exact PiLp.norm_apply_le a j
          _ = 4 * (‖bifundamentalDoubletFirstRep.polarizedMomentMap b v v‖ * ‖a‖) := by simp
    _ = 8 * (‖bifundamentalDoubletFirstRep.polarizedMomentMap b v v‖ * ‖a‖) := by ring

end PerturbationNonlinearCurrent
end MonopoleEquations
