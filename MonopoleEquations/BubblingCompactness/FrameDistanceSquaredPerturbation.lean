import MonopoleEquations.BubblingCompactness.FrameBasisVectorBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusBarrier

theorem one_le_max_one (K : ℝ) : 1 ≤ max K 1 := le_max_right _ _

theorem max_one_sq_le_pow_four (K : ℝ) : max K 1 ^ 2 ≤ max K 1 ^ 4 := by
  have h := one_le_max_one K
  have : 1 ≤ max K 1 ^ 2 := one_le_pow₀ h
  nlinarith

theorem norm_frameInverse_sub_mul_norm_add_le {e : Frame} {z : RealFourSpace} {R K : ℝ} (hR : 0 < R) (he : e.IsSmoothOn (ball z R))
    (hB : FrameBoundedOn e (ball z R) 1 K) {y : RealFourSpace} (hy : y ∈ ball z R)
    (hd : max K 1 ^ 2 * ‖y - z‖ ≤ 1) (i : Fin 4) :
    ‖frameInverse e z (e.basisVector i y) - EuclideanSpace.single i 1‖ *
      ‖frameInverse e z (e.basisVector i y) + EuclideanSpace.single i 1‖ ≤ 3 * (max K 1 ^ 2 * ‖y - z‖) := by
  have hf := norm_frameInverse_basisVector_sub_single_le hR he hB hy i
  set f := frameInverse e z (e.basisVector i y)
  set s : RealFourSpace := EuclideanSpace.single i 1
  set D := max K 1 ^ 2 * ‖y - z‖ with hD
  have hD' : max K 1 * (max K 1 * ‖y - z‖) = D := by rw [hD]; ring
  rw [hD'] at hf
  have hD0 : 0 ≤ D := by positivity
  have hfs : ‖f + s‖ ≤ D + 2 := by
    have : f + s = (f - s) + (s + s) := by abel
    rw [this]
    calc ‖(f - s) + (s + s)‖ ≤ ‖f - s‖ + (‖s‖ + ‖s‖) :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ D + 2 := by rw [norm_single_one_eq_one]; linarith
  calc ‖f - s‖ * ‖f + s‖ ≤ D * (D + 2) := mul_le_mul hf hfs (norm_nonneg _) hD0
    _ ≤ 3 * D := by nlinarith

theorem abs_frameSumSecondDeriv_frameDistSq_sub_le (hL : FrameSumSecondDerivRules) {e : Frame} {z : RealFourSpace} {R K : ℝ} (hR : 0 < R)
    (he : e.IsSmoothOn (ball z R)) (hB : FrameBoundedOn e (ball z R) 1 K) {y : RealFourSpace} (hy : y ∈ ball z R)
    (hd : max K 1 ^ 2 * ‖y - z‖ ≤ 1) :
    |frameSumSecondDeriv e (frameDistSq e z) y - 8| ≤ 32 * max K 1 ^ 4 * ‖y - z‖ := by
  rw [frameSumSecondDeriv_frameDistSq hL he z hy]
  have hz := mem_ball_self (x := z) hR
  have hTi : ‖frameInverse e z‖ ≤ max K 1 := (norm_coframe_frame_fderiv_le_max hB hz).1
  have hK0 : 0 ≤ max K 1 := le_trans zero_le_one (one_le_max_one K)
  have hw : ‖frameInverse e z (y - z)‖ ≤ max K 1 * ‖y - z‖ :=
    ((frameInverse e z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hTi (norm_nonneg _))
  have hK24 := max_one_sq_le_pow_four K
  have hr0 : 0 ≤ ‖y - z‖ := norm_nonneg _
  have hterm : ∀ i : Fin 4, |(2 * ⟪frameInverse e z (e.basisVector i y), frameInverse e z (e.basisVector i y)⟫ +
      2 * ⟪frameInverse e z (y - z), frameInverse e z (fderiv ℝ (e.basisVector i) y (e.basisVector i y))⟫) - 2| ≤
      8 * max K 1 ^ 4 * ‖y - z‖ := by
    intro i
    have hp := norm_frameInverse_sub_mul_norm_add_le hR he hB hy hd i
    have g := norm_fderiv_basisVector_apply_le he hB hy i
    set f := frameInverse e z (e.basisVector i y)
    set s : RealFourSpace := EuclideanSpace.single i 1
    have hs1 : ⟪s, s⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_single_one_eq_one]; norm_num
    have e1 : ⟪f, f⟫ - 1 = ⟪f - s, f + s⟫ := by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm s f, hs1]; ring
    have i1 : |⟪f - s, f + s⟫| ≤ 3 * (max K 1 ^ 2 * ‖y - z‖) :=
      (abs_real_inner_le_norm _ _).trans hp
    have i3 : ‖frameInverse e z (fderiv ℝ (e.basisVector i) y (e.basisVector i y))‖ ≤ max K 1 * (max K 1 * max K 1) :=
      ((frameInverse e z).le_opNorm _).trans (mul_le_mul hTi g (norm_nonneg _) hK0)
    have i2 : |⟪frameInverse e z (y - z), frameInverse e z (fderiv ℝ (e.basisVector i) y (e.basisVector i y))⟫| ≤
        max K 1 ^ 4 * ‖y - z‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc _ ≤ (max K 1 * ‖y - z‖) * (max K 1 * (max K 1 * max K 1)) :=
            mul_le_mul hw i3 (norm_nonneg _) (by positivity)
        _ = max K 1 ^ 4 * ‖y - z‖ := by ring
    have h3 : max K 1 ^ 2 * ‖y - z‖ ≤ max K 1 ^ 4 * ‖y - z‖ :=
      mul_le_mul_of_nonneg_right hK24 hr0
    have : 2 * ⟪f, f⟫ + 2 * ⟪frameInverse e z (y - z), frameInverse e z (fderiv ℝ (e.basisVector i) y (e.basisVector i y))⟫ - 2 =
        2 * ⟪f - s, f + s⟫ + 2 * ⟪frameInverse e z (y - z), frameInverse e z (fderiv ℝ (e.basisVector i) y (e.basisVector i y))⟫ := by
      rw [← e1]; ring
    rw [this]
    rw [abs_le] at i1 i2 ⊢
    constructor <;> linarith [i1.1, i1.2, i2.1, i2.2]
  have hsum : (∑ i : Fin 4, (2 * ⟪frameInverse e z (e.basisVector i y), frameInverse e z (e.basisVector i y)⟫ +
      2 * ⟪frameInverse e z (y - z), frameInverse e z (fderiv ℝ (e.basisVector i) y (e.basisVector i y))⟫)) - 8 =
      ∑ i : Fin 4, ((2 * ⟪frameInverse e z (e.basisVector i y), frameInverse e z (e.basisVector i y)⟫ +
      2 * ⟪frameInverse e z (y - z), frameInverse e z (fderiv ℝ (e.basisVector i) y (e.basisVector i y))⟫) - 2) := by
    rw [Finset.sum_sub_distrib]; simp; norm_num
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  simp; linarith

theorem sum_inner_sq_sub (w : RealFourSpace) (f : Fin 4 → RealFourSpace) :
    |∑ i, ⟪w, f i⟫ ^ 2 - ⟪w, w⟫| ≤
      ⟪w, w⟫ * ∑ i, ‖f i - EuclideanSpace.single i 1‖ * ‖f i + EuclideanSpace.single i 1‖ := by
  have hw : ⟪w, w⟫ = ∑ i, ⟪w, EuclideanSpace.single i (1 : ℝ)⟫ ^ 2 := by
    rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_inner_mul_inner w w]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [EuclideanSpace.basisFun_apply, real_inner_comm (EuclideanSpace.single i 1) w, sq]
  rw [hw, ← Finset.sum_sub_distrib, Finset.mul_sum, ← hw]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  have h1 : ⟪w, f i⟫ ^ 2 - ⟪w, EuclideanSpace.single i (1 : ℝ)⟫ ^ 2 =
      ⟪w, f i - EuclideanSpace.single i 1⟫ * ⟪w, f i + EuclideanSpace.single i 1⟫ := by
    rw [inner_sub_right, inner_add_right]; ring
  rw [h1, abs_mul, real_inner_self_eq_norm_sq]
  have a1 := abs_real_inner_le_norm w (f i - EuclideanSpace.single i 1)
  have a2 := abs_real_inner_le_norm w (f i + EuclideanSpace.single i 1)
  calc |⟪w, f i - EuclideanSpace.single i 1⟫| * |⟪w, f i + EuclideanSpace.single i 1⟫|
      ≤ (‖w‖ * ‖f i - EuclideanSpace.single i 1‖) * (‖w‖ * ‖f i + EuclideanSpace.single i 1‖) :=
        mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem abs_frameGradientSq_frameDistSq_sub_le {e : Frame} {z : RealFourSpace} {R K : ℝ} (hR : 0 < R)
    (he : e.IsSmoothOn (ball z R)) (hB : FrameBoundedOn e (ball z R) 1 K) {y : RealFourSpace} (hy : y ∈ ball z R)
    (hd : max K 1 ^ 2 * ‖y - z‖ ≤ 1) :
    |frameGradientSq e (frameDistSq e z) y - 4 * frameDistSq e z y| ≤ 48 * max K 1 ^ 2 * ‖y - z‖ * frameDistSq e z y := by
  have hg : frameGradientSq e (frameDistSq e z) y = 4 * ∑ i, ⟪frameInverse e z (y - z), frameInverse e z (e.basisVector i y)⟫ ^ 2 := by
    simp only [frameGradientSq, directionalDeriv_frameDistSq, mul_pow, Finset.mul_sum]; norm_num
  have key := sum_inner_sq_sub (frameInverse e z (y - z)) (fun i => frameInverse e z (e.basisVector i y))
  have hqe : frameDistSq e z y = ⟪frameInverse e z (y - z), frameInverse e z (y - z)⟫ := rfl
  rw [← hqe] at key
  have hq0 : 0 ≤ frameDistSq e z y := by rw [hqe]; exact real_inner_self_nonneg
  have hs : ∑ i : Fin 4, ‖frameInverse e z (e.basisVector i y) - EuclideanSpace.single i 1‖ *
      ‖frameInverse e z (e.basisVector i y) + EuclideanSpace.single i 1‖ ≤ 12 * (max K 1 ^ 2 * ‖y - z‖) := by
    refine (Finset.sum_le_sum fun i _ => norm_frameInverse_sub_mul_norm_add_le hR he hB hy hd i).trans ?_
    simp; linarith
  rw [hg]
  have : 4 * ∑ i, ⟪frameInverse e z (y - z), frameInverse e z (e.basisVector i y)⟫ ^ 2 - 4 * frameDistSq e z y =
      4 * (∑ i, ⟪frameInverse e z (y - z), frameInverse e z (e.basisVector i y)⟫ ^ 2 - frameDistSq e z y) := by ring
  rw [this, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have := mul_le_mul_of_nonneg_left hs hq0
  nlinarith [key, this]

end AnnulusBarrier
end MonopoleEquations
