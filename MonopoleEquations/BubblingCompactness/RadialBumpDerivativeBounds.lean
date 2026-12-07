import MonopoleEquations.BubblingCompactness.RadialBumpWeight
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.EllipsoidMeanDerivative

theorem isOpen_ball_zero_two : IsOpen (ball (0 : RealFourSpace) 2) := isOpen_ball
theorem closedBall_zero_one_subset_ball_zero_two : closedBall (0 : RealFourSpace) 1 ⊆ ball (0 : RealFourSpace) 2 := closedBall_subset_ball (by norm_num)

theorem norm_iteratedFDeriv_sub_const {V : RealFourSpace → RealFourSpace} (c : RealFourSpace) (z : RealFourSpace) {j : ℕ} (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j (fun y => V y - c) z‖ = ‖iteratedFDeriv ℝ j V z‖ := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
  have : fderiv ℝ (fun y => V y - c) = fderiv ℝ V := by
    funext y; exact fderiv_sub_const (𝕜 := ℝ) (f := V) (x := y) c
  rw [this]

theorem norm_iteratedFDeriv_radialBump_smul_le {P : ℝ} (hP : ∀ z : RealFourSpace, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j radialBump z‖ ≤ P) {V : RealFourSpace → RealFourSpace}
    (hV : ContDiffOn ℝ ∞ V (ball 0 2)) {b : ℝ}
    (hb : ∀ z ∈ ball (0 : RealFourSpace) 2, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j V z‖ ≤ b)
    {z : RealFourSpace} (hz : z ∈ ball (0 : RealFourSpace) 2) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y => radialBump y • V y) z‖ ≤ 4 * P * b := by
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP z 0 (by norm_num))
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb z hz 0 (by norm_num))
  rw [← iteratedFDerivWithin_of_isOpen k isOpen_ball_zero_two hz]
  refine (norm_iteratedFDerivWithin_smul_le contDiff_radialBump.contDiffOn hV isOpen_ball_zero_two.uniqueDiffOn hz
    (n := k) (by exact_mod_cast le_top)).trans ?_
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i radialBump (ball 0 2) z‖ *
        ‖iteratedFDerivWithin ℝ (k - i) V (ball 0 2) z‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * P * b := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [iteratedFDerivWithin_of_isOpen i isOpen_ball_zero_two hz,
          iteratedFDerivWithin_of_isOpen (k - i) isOpen_ball_zero_two hz]
        gcongr
        · exact hP z i (hi'.trans hk)
        · exact hb z hz (k - i) (by omega)
    _ = 2 ^ k * P * b := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; congr 2
        exact_mod_cast Nat.sum_range_choose k
    _ ≤ 4 * P * b := by
        gcongr
        calc (2 : ℝ) ^ k ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hk
          _ = 4 := by norm_num

end MonopoleEquations.EllipsoidMeanDerivative
