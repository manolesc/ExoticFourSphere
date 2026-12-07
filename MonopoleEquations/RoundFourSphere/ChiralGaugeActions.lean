import MonopoleEquations.RoundFourSphere.QuaternionInversionAdjointAction
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UnitaryGaugeActionCalculus
variable {r s : ℕ}

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
theorem negativeAction_mul (hV : P.IsQuaternionicUnitary) (k k' : SpinGaugeMonoid r s) : P.negativeAction k * P.negativeAction k' = P.negativeAction (k * k') := by
  simp only [QuaternionicRepresentation.negativeAction, Prod.fst_mul, Prod.snd_mul, hV.quaternionMul_mul, hV.groupAction_mul]
  calc P.quaternionMul k.2.1 * P.groupAction k.2.2 * (P.quaternionMul k'.2.1 * P.groupAction k'.2.2)
      = P.quaternionMul k.2.1 * (P.groupAction k.2.2 * P.quaternionMul k'.2.1) * P.groupAction k'.2.2 := by simp only [mul_assoc]
    _ = P.quaternionMul k.2.1 * (P.quaternionMul k'.2.1 * P.groupAction k.2.2) * P.groupAction k'.2.2 := by rw [hV.groupAction_commute_quaternionMul]
    _ = _ := by simp only [mul_assoc]
theorem positiveAction_mul (hV : P.IsQuaternionicUnitary) (k k' : SpinGaugeMonoid r s) : P.positiveAction k * P.positiveAction k' = P.positiveAction (k * k') := by
  simp only [QuaternionicRepresentation.positiveAction, Prod.fst_mul, Prod.snd_mul, hV.quaternionMul_mul, hV.groupAction_mul]
  calc P.quaternionMul k.1 * P.groupAction k.2.2 * (P.quaternionMul k'.1 * P.groupAction k'.2.2)
      = P.quaternionMul k.1 * (P.groupAction k.2.2 * P.quaternionMul k'.1) * P.groupAction k'.2.2 := by simp only [mul_assoc]
    _ = P.quaternionMul k.1 * (P.quaternionMul k'.1 * P.groupAction k.2.2) * P.groupAction k'.2.2 := by rw [hV.groupAction_commute_quaternionMul]
    _ = _ := by simp only [mul_assoc]
theorem negativeAction_one (hV : P.IsQuaternionicUnitary) : P.negativeAction 1 = 1 := by
  simp [QuaternionicRepresentation.negativeAction, hV.quaternionMul_one, hV.groupAction_one]
theorem positiveAction_one (hV : P.IsQuaternionicUnitary) : P.positiveAction 1 = 1 := by
  simp [QuaternionicRepresentation.positiveAction, hV.quaternionMul_one, hV.groupAction_one]
theorem negativeAction_negativeAction_star (hV : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (w : V) :
    P.negativeAction k (P.negativeAction (star k) w) = w := by
  rw [← ContinuousLinearMap.mul_apply, negativeAction_mul hV, Unitary.mul_star_self_of_mem hk, negativeAction_one hV]; rfl
theorem positiveAction_star_positiveAction (hV : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (w : V) :
    P.positiveAction (star k) (P.positiveAction k w) = w := by
  rw [← ContinuousLinearMap.mul_apply, positiveAction_mul hV, Unitary.star_mul_self_of_mem hk, positiveAction_one hV]; rfl
theorem norm_quaternionMul_of_star_mul_self (hV : P.IsQuaternionicUnitary) {a : ℍ} (ha : star a * a = 1) (w : V) : ‖P.quaternionMul a w‖ = ‖w‖ := by
  have h : ⟪P.quaternionMul a w, P.quaternionMul a w⟫ = ⟪w, w⟫ := by
    rw [hV.inner_quaternionMul_left, ← ContinuousLinearMap.mul_apply, ← hV.quaternionMul_mul, ha, hV.quaternionMul_one]; rfl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
theorem norm_groupAction_of_star_mul_self (hV : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : star g * g = 1) (w : V) : ‖P.groupAction g w‖ = ‖w‖ := by
  have h : ⟪P.groupAction g w, P.groupAction g w⟫ = ⟪w, w⟫ := by
    rw [hV.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hV.groupAction_mul, hg, hV.groupAction_one]; rfl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
theorem norm_negativeAction_of_mem_unitary (hV : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (w : V) :
    ‖P.negativeAction k w‖ = ‖w‖ := by
  have h := Unitary.star_mul_self_of_mem hk
  have h1 : star k.2.1 * k.2.1 = 1 := congrArg (fun z : SpinGaugeMonoid r s => z.2.1) h
  have h2 : star k.2.2 * k.2.2 = 1 := congrArg (fun z : SpinGaugeMonoid r s => z.2.2) h
  rw [QuaternionicRepresentation.negativeAction, ContinuousLinearMap.mul_apply, norm_quaternionMul_of_star_mul_self hV h1, norm_groupAction_of_star_mul_self hV h2]
theorem contDiff_negativeAction (hV : P.IsQuaternionicUnitary) : ContDiff ℝ ∞ (fun k : SpinGaugeMonoid r s => P.negativeAction k) := by
  have h1 : ContDiff ℝ ∞ (fun k : SpinGaugeMonoid r s => P.quaternionMul k.2.1) :=
    P.quaternionMul.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun k : SpinGaugeMonoid r s => P.groupAction k.2.2) :=
    hV.contDiff_groupAction.comp (contDiff_snd.comp contDiff_snd)
  exact h1.mul h2
end

theorem quaternionCoords_smul (c : ℝ) (p : ℍ) (j : Fin 4) : quaternionCoords (c • p) j = c * quaternionCoords p j := by
  fin_cases j <;> simp [quaternionCoords]
theorem sum_quaternionCoords_mul_eq_normSq_mul (q : ℍ) (m n : Fin 4) :
    ∑ j, quaternionCoords (star q * quaternionBasis m * star q) j * quaternionCoords (star q * quaternionBasis n) j =
      Quaternion.normSq q * quaternionCoords (quaternionBasis n * q) m := by
  fin_cases m <;> fin_cases n <;>
    simp [quaternionCoords, quaternionBasis, Fin.sum_univ_four, Quaternion.normSq_def'] <;> ring
theorem leftRightMulCLM_single (p q : ℍ) (m j : Fin 4) :
    leftRightMulCLM p q (EuclideanSpace.single m 1) j = leftRightMulMatrix p q j m := by
  simp [leftRightMulCLM, EuclideanSpace.single_apply]

end UnitaryGaugeActionCalculus
end MonopoleEquations
