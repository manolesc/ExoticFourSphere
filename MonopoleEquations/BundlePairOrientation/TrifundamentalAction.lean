import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.BundlePairOrientation.SpinorPairIsomorphismSign
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.SpinorPairIsomorphism
open UnitChargeBlockCriterion

theorem star_eq_neg_of_re_eq_zero {w : ℍ} (hw : w.re = 0) : star w = -w := by
  ext <;> simp [hw]

theorem mul_self_eq_neg_norm_sq_of_re_eq_zero {w : ℍ} (hw : w.re = 0) : w * w = ((-‖w‖ ^ 2 : ℝ) : ℍ) := by
  have h := Quaternion.self_mul_star w
  rw [star_eq_neg_of_re_eq_zero hw, mul_neg, Quaternion.normSq_eq_norm_mul_self] at h
  rw [neg_eq_iff_eq_neg] at h
  rw [h]; simp [sq]

theorem spComponent_single {r s : ℕ} (j : Fin r) (w : ℍ) (hw : star w = -w) (a : Fin r) :
    (InfinitesimalGaugeAlgebra.single j w : InfinitesimalGaugeAlgebra r s).spComponent a = (Pi.single j w : Fin r → ℍ) a := by
  have hs : star ((Pi.single j w : Fin r → ℍ) a) = -(Pi.single j w : Fin r → ℍ) a := by
    by_cases h : a = j
    · subst h; simpa using hw
    · simp [Pi.single_apply, h]
  exact imaginaryQuaternion_imCoords hs

theorem quaternionCoords_quaternionBasis (l m : Fin 4) : quaternionCoords (quaternionBasis l) m = if l = m then 1 else 0 := by
  fin_cases l <;> fin_cases m <;> simp [quaternionCoords, quaternionBasis]

theorem quaternionCoords_sum_smul (c : Fin 4 → ℝ) (f : Fin 4 → ℍ) (m : Fin 4) :
    quaternionCoords (∑ n, c n • f n) m = ∑ n, c n * quaternionCoords (f n) m := by
  rw [← RepresentationMatrixDeriv.quaternionCoordCLM_apply, map_sum]
  simp [RepresentationMatrixDeriv.quaternionCoordCLM_apply]

theorem quaternionCoords_smul (c : ℝ) (p : ℍ) (m : Fin 4) : quaternionCoords (c • p) m = c * quaternionCoords p m := by
  fin_cases m <;> simp [quaternionCoords]

theorem trifundamentalAction_first_apply (x : ℍ) (u : Fin 4 → ℍ) (m : Fin 4) : trifundamentalAction x 0 0 u m = -(u m * x) := by
  simp [trifundamentalAction]

theorem trifundamentalAction_second_apply (y : ℍ) (u : Fin 4 → ℍ) (m : Fin 4) : trifundamentalAction 0 y 0 u m = ∑ n, quaternionCoords (y * quaternionBasis n) m • u n := by
  simp [trifundamentalAction]

theorem trifundamentalAction_first_twice_of_re_eq_zero {w : ℍ} (hw : w.re = 0) (u : Fin 4 → ℍ) (m : Fin 4) :
    trifundamentalAction w 0 0 (fun n => trifundamentalAction w 0 0 u n) m = -(‖w‖ ^ 2 • u m) := by
  rw [trifundamentalAction_first_apply, trifundamentalAction_first_apply, neg_mul, neg_neg, mul_assoc, mul_self_eq_neg_norm_sq_of_re_eq_zero hw, Quaternion.mul_coe_eq_smul, neg_smul]

theorem sum_quaternionCoords_mul_quaternionBasis (w : ℍ) (l m : Fin 4) :
    ∑ n, quaternionCoords (w * quaternionBasis l) n * quaternionCoords (w * quaternionBasis n) m = quaternionCoords (w * (w * quaternionBasis l)) m := by
  conv_rhs => rw [eq_sum_quaternionCoords_smul_quaternionBasis (w * quaternionBasis l), Finset.mul_sum]
  simp only [mul_smul_comm]
  rw [quaternionCoords_sum_smul]

theorem trifundamentalAction_second_twice_of_re_eq_zero {w : ℍ} (hw : w.re = 0) (u : Fin 4 → ℍ) (m : Fin 4) :
    trifundamentalAction 0 w 0 (fun n => trifundamentalAction 0 w 0 u n) m = -(‖w‖ ^ 2 • u m) := by
  simp only [trifundamentalAction_second_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have key : ∀ l, ∑ n, quaternionCoords (w * quaternionBasis n) m * quaternionCoords (w * quaternionBasis l) n = -‖w‖ ^ 2 * (if l = m then 1 else 0) := by
    intro l
    rw [show (∑ n, quaternionCoords (w * quaternionBasis n) m * quaternionCoords (w * quaternionBasis l) n) = ∑ n, quaternionCoords (w * quaternionBasis l) n * quaternionCoords (w * quaternionBasis n) m from
      Finset.sum_congr rfl fun n _ => mul_comm _ _, sum_quaternionCoords_mul_quaternionBasis, ← mul_assoc, mul_self_eq_neg_norm_sq_of_re_eq_zero hw,
      Quaternion.coe_mul_eq_smul, quaternionCoords_smul, quaternionCoords_quaternionBasis]
  simp only [key, ite_smul, mul_ite, mul_one, mul_zero, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, neg_smul]

end MonopoleEquations.SpinorPairIsomorphism
