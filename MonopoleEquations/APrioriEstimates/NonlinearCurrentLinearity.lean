import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.WeightedMomentMapNormSq
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace PerturbationNonlinearCurrent

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)

theorem selfDualCurrent_add_right (a : Fin 3) (B : CotangentTensor V) (u v : V) :
    P.selfDualCurrent a B (u + v) = P.selfDualCurrent a B u + P.selfDualCurrent a B v := by
  ext i; simp [QuaternionicRepresentation.selfDualCurrent, inner_add_right, mul_add, Finset.sum_add_distrib]
theorem selfDualCurrent_sub_right (a : Fin 3) (B : CotangentTensor V) (u v : V) :
    P.selfDualCurrent a B (u - v) = P.selfDualCurrent a B u - P.selfDualCurrent a B v := by
  ext i; simp [QuaternionicRepresentation.selfDualCurrent, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
theorem selfDualCurrent_add_left (a : Fin 3) (B C : CotangentTensor V) (v : V) :
    P.selfDualCurrent a (B + C) v = P.selfDualCurrent a B v + P.selfDualCurrent a C v := by
  ext i; simp [QuaternionicRepresentation.selfDualCurrent, inner_add_left, mul_add, Finset.sum_add_distrib]
theorem selfDualCurrent_neg_left (a : Fin 3) (B : CotangentTensor V) (v : V) : P.selfDualCurrent a (-B) v = -P.selfDualCurrent a B v := by
  ext i; simp [QuaternionicRepresentation.selfDualCurrent, inner_neg_left, Finset.sum_neg_distrib]
theorem currentDivergenceError_add_right (a : Fin 3) (κ : CotangentTensor ℍ) (B : CotangentTensor V) (u v : V) :
    P.currentDivergenceError a κ B (u + v) = P.currentDivergenceError a κ B u + P.currentDivergenceError a κ B v := by
  simp [QuaternionicRepresentation.currentDivergenceError, inner_add_right, mul_add, Finset.sum_add_distrib]
theorem currentDivergenceError_sub_right (a : Fin 3) (κ : CotangentTensor ℍ) (B : CotangentTensor V) (u v : V) :
    P.currentDivergenceError a κ B (u - v) = P.currentDivergenceError a κ B u - P.currentDivergenceError a κ B v := by
  simp [QuaternionicRepresentation.currentDivergenceError, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
theorem currentDivergenceError_add_left (a : Fin 3) (κ : CotangentTensor ℍ) (B C : CotangentTensor V) (v : V) :
    P.currentDivergenceError a κ (B + C) v = P.currentDivergenceError a κ B v + P.currentDivergenceError a κ C v := by
  simp [QuaternionicRepresentation.currentDivergenceError, inner_add_left, mul_add, Finset.sum_add_distrib]
theorem currentDivergenceError_neg_left (a : Fin 3) (κ : CotangentTensor ℍ) (B : CotangentTensor V) (v : V) :
    P.currentDivergenceError a κ (-B) v = -P.currentDivergenceError a κ B v := by
  simp [QuaternionicRepresentation.currentDivergenceError, inner_neg_left, Finset.sum_neg_distrib]
theorem selfDualQuadraticForm_neg (a : Fin 3) (B : CotangentTensor V) : P.selfDualQuadraticForm a (-B) = P.selfDualQuadraticForm a B := by
  simp [QuaternionicRepresentation.selfDualQuadraticForm]
theorem antiholomorphicPartNormSq_nonneg (B : CotangentTensor V) : 0 ≤ P.antiholomorphicPartNormSq B := by
  unfold QuaternionicRepresentation.antiholomorphicPartNormSq; positivity

theorem contDiff_selfDualCurrent (a : Fin 3) : ContDiff ℝ ∞ (fun p : CotangentTensor V × V => P.selfDualCurrent a p.1 p.2) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  simp only [QuaternionicRepresentation.selfDualCurrent, PiLp.toLp_apply]
  refine ContDiff.sum fun j _ => contDiff_const.mul ?_
  exact ((P.quaternionMul (imaginaryUnits a)).contDiff.comp ((contDiff_piLp_apply (p := 2) (i := j)).comp contDiff_fst)).inner ℝ contDiff_snd

theorem contDiffOn_selfDualCurrent (a : Fin 3) {U : Set RealFourSpace} {B : RealFourSpace → CotangentTensor V} {v : RealFourSpace → V}
    (hB : ContDiffOn ℝ ∞ B U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun y => P.selfDualCurrent a (B y) (v y)) U :=
  (contDiff_selfDualCurrent P a).comp_contDiffOn (hB.prodMk hv)
end

theorem abs_selfDualFormCoeff_le_one (a : Fin 3) (i j : Fin 4) : |selfDualFormCoeff a i j| ≤ 1 := by
  unfold selfDualFormCoeff
  rw [abs_neg, QuaternionicConnectionTensor.imCoords_eq_inner]
  calc |⟪imaginaryUnits a, quaternionBasis i * star (quaternionBasis j)⟫| ≤ ‖imaginaryUnits a‖ * ‖quaternionBasis i * star (quaternionBasis j)‖ := abs_real_inner_le_norm _ _
    _ = 1 := by rw [norm_mul, norm_star, norm_imaginaryUnits, norm_quaternionBasis, norm_quaternionBasis]; norm_num

theorem norm_le_two_mul_of_forall_abs_le (v : RealFourSpace) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |v i| ≤ c) : ‖v‖ ≤ 2 * c := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have : ∀ i, ‖v i‖ ^ 2 ≤ c ^ 2 := fun i => by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin 4, c ^ 2 := Finset.sum_le_sum fun i _ => this i
    _ = (2 * c) ^ 2 := by simp; ring

theorem one_half_le_firstRepCouplings (i : GaugeFactor 2 2) : 1 / 2 ≤ firstRepCouplings i := by
  rcases i with i | i <;> fin_cases i <;> norm_num [firstRepCouplings, doubletCouplings]

theorem norm_sq_div_two_le_inner_couplingScale (ξ : RankTwoGaugeAlgebra) : ‖ξ‖ ^ 2 / 2 ≤ ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings ξ, ξ⟫ := by
  rw [InfinitesimalGaugeAlgebra.inner_couplingScale_self, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Finset.sum_div]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  have := one_half_le_firstRepCouplings α.factor
  nlinarith [sq_nonneg (ξ α)]

theorem two_mul_norm_sq_sub_norm_sq_le_norm_two_smul_add_sq (u v : RankTwoGaugeAlgebra) : 2 * ‖u‖ ^ 2 - ‖v‖ ^ 2 ≤ ‖(2 : ℝ) • u + v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, inner_smul_left]
  have h1 := abs_real_inner_le_norm u v
  have h2 := neg_abs_le (⟪u, v⟫)
  simp only [Real.norm_eq_abs, abs_two, RCLike.conj_to_real]
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ + ‖v‖), norm_nonneg u, norm_nonneg v]

end PerturbationNonlinearCurrent
end MonopoleEquations
