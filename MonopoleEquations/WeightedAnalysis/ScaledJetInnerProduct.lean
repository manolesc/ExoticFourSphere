import MonopoleEquations.WeightedAnalysis.CoordinateInnerProduct
open scoped Topology ContDiff RealInnerProductSpace
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace WeightedJetInnerProduct
open WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def scaledJetInner (i : ℕ) (f g : ℂ → W) (z : ℂ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), lengthScale z ^ (2 * j) * sumCoordInner (iteratedFDeriv ℝ j f z) (iteratedFDeriv ℝ j g z)

theorem lengthScale_nonneg (z : ℂ) : 0 ≤ lengthScale z := (Real.exp_pos _).le

theorem two_pow_le_of_mem_range {j i : ℕ} (hj : j ∈ Finset.range (i + 1)) : (2 : ℝ) ^ j ≤ 2 ^ i :=
  pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

theorem lengthScale_pow_mul_sq_eq_sq (z : ℂ) (j : ℕ) (x : ℝ) : lengthScale z ^ (2 * j) * x ^ 2 = (lengthScale z ^ j * x) ^ 2 := by
  rw [pow_mul']; ring

theorem scaledJetInner_comm (i : ℕ) (f g : ℂ → W) (z : ℂ) : scaledJetInner i f g z = scaledJetInner i g f z := by
  unfold scaledJetInner
  exact Finset.sum_congr rfl fun j _ => by rw [sumCoordInner_comm]

theorem scaledJetInner_self_nonneg (i : ℕ) (f : ℂ → W) (z : ℂ) : 0 ≤ scaledJetInner i f f z :=
  Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg (lengthScale_nonneg z) _) (sumCoordInner_self_nonneg _)

theorem scaledJetInner_self_le (i : ℕ) (f : ℂ → W) (z : ℂ) : scaledJetInner i f f z ≤ 2 ^ i * scaledJetNormSq i f z := by
  unfold scaledJetInner scaledJetNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hl := pow_nonneg (lengthScale_nonneg z) (2 * j)
  calc lengthScale z ^ (2 * j) * sumCoordInner (iteratedFDeriv ℝ j f z) (iteratedFDeriv ℝ j f z)
      ≤ lengthScale z ^ (2 * j) * (2 ^ j * ‖iteratedFDeriv ℝ j f z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (sumCoordInner_self_le _) hl
    _ = 2 ^ j * (lengthScale z ^ (2 * j) * ‖iteratedFDeriv ℝ j f z‖ ^ 2) := by ring
    _ ≤ 2 ^ i * (lengthScale z ^ (2 * j) * ‖iteratedFDeriv ℝ j f z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (two_pow_le_of_mem_range hj) (by positivity)
    _ = 2 ^ i * (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2 := by rw [lengthScale_pow_mul_sq_eq_sq]

theorem scaledJetNormSq_le_scaledJetInner_self (i : ℕ) (f : ℂ → W) (z : ℂ) : scaledJetNormSq i f z ≤ 2 ^ i * scaledJetInner i f f z := by
  unfold scaledJetInner scaledJetNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hl := pow_nonneg (lengthScale_nonneg z) (2 * j)
  have hb := sumCoordInner_self_nonneg (iteratedFDeriv ℝ j f z)
  calc (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2 = lengthScale z ^ (2 * j) * ‖iteratedFDeriv ℝ j f z‖ ^ 2 := by
        rw [lengthScale_pow_mul_sq_eq_sq]
    _ ≤ lengthScale z ^ (2 * j) * (2 ^ j * sumCoordInner (iteratedFDeriv ℝ j f z) (iteratedFDeriv ℝ j f z)) :=
        mul_le_mul_of_nonneg_left (sq_norm_le_sumCoordInner_self _) hl
    _ = 2 ^ j * (lengthScale z ^ (2 * j) * sumCoordInner (iteratedFDeriv ℝ j f z) (iteratedFDeriv ℝ j f z)) := by ring
    _ ≤ 2 ^ i * (lengthScale z ^ (2 * j) * sumCoordInner (iteratedFDeriv ℝ j f z) (iteratedFDeriv ℝ j f z)) :=
        mul_le_mul_of_nonneg_right (two_pow_le_of_mem_range hj) (mul_nonneg hl hb)

theorem abs_scaledJetInner_le (i : ℕ) (f g : ℂ → W) (z : ℂ) : |scaledJetInner i f g z| ≤ 2 ^ i * (scaledJetNormSq i f z + scaledJetNormSq i g z) := by
  unfold scaledJetInner scaledJetNormSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hl := pow_nonneg (lengthScale_nonneg z) (2 * j)
  rw [abs_mul, abs_of_nonneg hl]
  calc lengthScale z ^ (2 * j) * |sumCoordInner (iteratedFDeriv ℝ j f z) (iteratedFDeriv ℝ j g z)|
      ≤ lengthScale z ^ (2 * j) * (2 ^ j * (‖iteratedFDeriv ℝ j f z‖ ^ 2 + ‖iteratedFDeriv ℝ j g z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (abs_sumCoordInner_le _ _) hl
    _ = 2 ^ j * (lengthScale z ^ (2 * j) * ‖iteratedFDeriv ℝ j f z‖ ^ 2 +
          lengthScale z ^ (2 * j) * ‖iteratedFDeriv ℝ j g z‖ ^ 2) := by ring
    _ ≤ 2 ^ i * (lengthScale z ^ (2 * j) * ‖iteratedFDeriv ℝ j f z‖ ^ 2 +
          lengthScale z ^ (2 * j) * ‖iteratedFDeriv ℝ j g z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (two_pow_le_of_mem_range hj) (by positivity)
    _ = _ := by rw [lengthScale_pow_mul_sq_eq_sq, lengthScale_pow_mul_sq_eq_sq]

theorem natCast_le_top (j : ℕ) : ((j : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem scaledJetInner_add_left {i : ℕ} {f f' g : ℂ → W} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) (hf' : ContDiffAt ℝ ∞ f' z) :
    scaledJetInner i (f + f') g z = scaledJetInner i f g z + scaledJetInner i f' g z := by
  simp only [scaledJetInner, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_add_apply (hf.of_le (natCast_le_top j)) (hf'.of_le (natCast_le_top j))]
  simp [sumCoordInner, inner_add_left, Finset.sum_add_distrib]

theorem scaledJetInner_smul_left {i : ℕ} (c : ℝ) {f g : ℂ → W} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    scaledJetInner i (c • f) g z = c * scaledJetInner i f g z := by
  simp only [scaledJetInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (natCast_le_top j))]
  simp only [sumCoordInner, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp [inner_smul_left]; ring

theorem continuousOn_iteratedFDeriv_of_contDiffOn {f : ℂ → W} (hf : ContDiffOn ℝ ∞ f originComplement) (j : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ j f) originComplement :=
  (hf.continuousOn_iteratedFDerivWithin (natCast_le_top j) isOpen_puncturedPlane.uniqueDiffOn).congr
    fun x hx => (iteratedFDerivWithin_of_isOpen j isOpen_puncturedPlane hx).symm

theorem continuousOn_scaledJetInner (hℓ : ContinuousOn lengthScale originComplement) {f g : ℂ → W} (hf : ContDiffOn ℝ ∞ f originComplement)
    (hg : ContDiffOn ℝ ∞ g originComplement) (i : ℕ) : ContinuousOn (scaledJetInner i f g) originComplement := by
  unfold scaledJetInner
  refine continuousOn_finsetSum _ fun j _ => (hℓ.pow _).mul ?_
  unfold sumCoordInner
  refine continuousOn_finsetSum _ fun I _ => ?_
  exact ((continuous_eval_const (coordDirectionTuple I)).comp_continuousOn (continuousOn_iteratedFDeriv_of_contDiffOn hf j)).inner
    ((continuous_eval_const (coordDirectionTuple I)).comp_continuousOn (continuousOn_iteratedFDeriv_of_contDiffOn hg j))

end WeightedJetInnerProduct
end MonopoleEquations
