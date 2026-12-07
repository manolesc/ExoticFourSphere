import MonopoleEquations.RadialAndCylinderGauges.IteratedDerivNormBounds
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace NonlinearDbarRegularity
open PlanarFieldEquations

theorem iteratedFDerivNorm_re_sub_le (z₀ z : ℂ) (ρ' : ℝ) (hz : z ∈ ball z₀ ρ') (k : ℕ) :
    iteratedFDerivNorm k (fun y : ℂ => (y - z₀).re) z ≤ max ρ' 1 := by
  have he : (fun y : ℂ => (y - z₀).re) = fun y => Complex.reCLM y + (-z₀.re) := by
    funext y; simp; ring
  rw [he]
  refine (iteratedFDerivNorm_affine_le _ _ (by rw [Complex.reCLM_norm]) k z).trans (max_le_max ?_ le_rfl)
  have : Complex.reCLM z + (-z₀.re) = (z - z₀).re := by simp; ring
  rw [this]
  exact (Complex.abs_re_le_norm _).trans (by rw [← dist_eq_norm]; exact le_of_lt (mem_ball.1 hz))

def discArea (r : ℝ) : ℝ := volume.real (ball (0 : ℂ) r)

theorem discArea_nonneg (r : ℝ) : 0 ≤ discArea r := measureReal_nonneg

theorem integrableOn_ball_of_continuousOn_ball_of_lt {z₀ : ℂ} {ρ' r : ℝ} (hr : r < ρ') {φ : ℂ → ℝ} (hφ : ContinuousOn φ (ball z₀ ρ')) :
    IntegrableOn φ (ball z₀ r) :=
  ((hφ.mono (closedBall_subset_ball hr)).integrableOn_compact (isCompact_closedBall z₀ r)).mono_set
    ball_subset_closedBall

theorem setIntegral_ball_le_mul_discArea {z₀ : ℂ} {r c : ℝ} {φ : ℂ → ℝ} (hφ : IntegrableOn φ (ball z₀ r))
    (h : ∀ z ∈ ball z₀ r, φ z ≤ c) : ∫ z in ball z₀ r, φ z ≤ c * discArea r := by
  have hc : IntegrableOn (fun _ => c) (ball z₀ r) := integrableOn_const measure_ball_lt_top.ne
  calc ∫ z in ball z₀ r, φ z ≤ ∫ z in ball z₀ r, c := setIntegral_mono_on hφ hc measurableSet_ball h
    _ = c * discArea r := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, discArea, Measure.real, Measure.real,
        Measure.addHaar_ball_center]

theorem sq_sum_le_card_mul_sum_sq_univ {ι : Type} [Fintype ι] (x : ι → ℝ) :
    (∑ i, x i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, x i ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := x)
  simpa using this

theorem pow_four_sum_le_card_pow_three_mul_sum_pow_four {ι : Type} [Fintype ι] (x : ι → ℝ) :
    (∑ i, x i) ^ 4 ≤ (Fintype.card ι : ℝ) ^ 3 * ∑ i, x i ^ 4 := by
  have h1 := sq_sum_le_card_mul_sum_sq_univ x
  have h2 := sq_sum_le_card_mul_sum_sq_univ (fun i => x i ^ 2)
  have hN : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc (∑ i, x i) ^ 4 = ((∑ i, x i) ^ 2) ^ 2 := by ring
    _ ≤ ((Fintype.card ι : ℝ) * ∑ i, x i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (Fintype.card ι : ℝ) ^ 2 * (∑ i, x i ^ 2) ^ 2 := by ring
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) * ∑ i, (x i ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by simp_rw [← pow_mul]; ring

theorem sq_le_three_mul_sum_sq_of_le_add_add {x a b c : ℝ} (hx : 0 ≤ x) (h : x ≤ a + b + c) :
    x ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have : x ^ 2 ≤ (a + b + c) ^ 2 := pow_le_pow_left₀ hx h 2
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem pow_four_le_mul_sum_pow_four_of_le_add_add {x a b c : ℝ} (hx : 0 ≤ x) (h : x ≤ a + b + c) :
    x ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h1 := sq_le_three_mul_sum_sq_of_le_add_add hx h
  have h2 : (x ^ 2) ^ 2 ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * ((a ^ 2) ^ 2 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2) :=
    sq_le_three_mul_sum_sq_of_le_add_add (by positivity) le_rfl
  have e1 : x ^ 4 = (x ^ 2) ^ 2 := by ring
  have e2 : (a ^ 2) ^ 2 = a ^ 4 := by ring
  have e3 : (b ^ 2) ^ 2 = b ^ 4 := by ring
  have e4 : (c ^ 2) ^ 2 = c ^ 4 := by ring
  rw [e2, e3, e4] at h3
  nlinarith

theorem le_max_one_of_pow_four_le {x Y : ℝ} (_hx : 0 ≤ x) (h : x ^ 4 ≤ Y) : x ≤ max 1 Y := by
  by_cases h1 : x ≤ 1
  · exact h1.trans (le_max_left _ _)
  · rw [not_le] at h1
    exact (le_self_pow₀ h1.le (by norm_num : (4 : ℕ) ≠ 0)).trans (h.trans (le_max_right _ _))

end NonlinearDbarRegularity
end MonopoleEquations
