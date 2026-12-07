import MonopoleEquations.CuspNeckDensities.LocalCoordExpInverse
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LocalCoordExpInverse
open MonopoleEquations.SurfaceDegenerationHypotheses

lemma re_one_add_pos_of_norm_le_half {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) : 0 < (1 + v).re := by
  have := (abs_le.1 (le_trans (abs_re_le_norm v) hv)).1
  simp only [add_re, one_re]; linarith

lemma twoArtanhHalf_eq_log_sub_log {ζ : ℂ} (h : ‖ζ‖ ≤ 1) : twoArtanhHalf ζ = log (1 + ζ / 2) - log (1 + -(ζ / 2)) := by
  have hv : ‖ζ / 2‖ ≤ 1 / 2 := by rw [norm_div]; norm_num; linarith
  have hv' : ‖-(ζ / 2)‖ ≤ 1 / 2 := by rwa [norm_neg]
  have p1 := re_one_add_pos_of_norm_le_half hv
  have p2 := re_one_add_pos_of_norm_le_half hv'
  have n1 : 1 + ζ / 2 ≠ 0 := fun e => by rw [e] at p1; simp at p1
  have n2 : 1 + -(ζ / 2) ≠ 0 := fun e => by rw [e] at p2; simp at p2
  have a1 := abs_arg_lt_pi_div_two_iff.2 (Or.inl p1)
  have a2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl p2)
  set L := log (1 + ζ / 2) - log (1 + -(ζ / 2))
  have hL : L.im = (1 + ζ / 2).arg - (1 + -(ζ / 2)).arg := by simp only [L, sub_im, log_im]
  have e : (2 + ζ) / (2 - ζ) = exp L := by
    simp only [L]; rw [exp_sub, exp_log n1, exp_log n2]
    have : (2 : ℂ) - ζ ≠ 0 := by
      intro e2; apply n2; linear_combination e2 / 2
    rw [div_eq_div_iff this n2]; ring
  unfold twoArtanhHalf; rw [e]
  apply log_exp
  · rw [hL]; linarith [(abs_lt.1 a1).1, (abs_lt.1 a2).2]
  · rw [hL]; linarith [(abs_lt.1 a1).2, (abs_lt.1 a2).1, Real.pi_pos]

lemma norm_log_one_add_sub_self_le_sq {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) : ‖log (1 + v) - v‖ ≤ ‖v‖ ^ 2 := by
  have h := norm_log_one_add_sub_self_le (z := v) (by linarith)
  have hi : (1 - ‖v‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc _ ≤ _ := h
    _ ≤ ‖v‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖v‖ ^ 2 := by ring

lemma norm_twoArtanhHalf_bounds (ζ : ℂ) (h : ‖ζ‖ ≤ 1) : ‖ζ‖ / 2 ≤ ‖twoArtanhHalf ζ‖ ∧ ‖twoArtanhHalf ζ‖ ≤ 3 / 2 * ‖ζ‖ := by
  have hv : ‖ζ / 2‖ ≤ 1 / 2 := by rw [norm_div]; norm_num; linarith
  have hv' : ‖-(ζ / 2)‖ ≤ 1 / 2 := by rwa [norm_neg]
  have e1 := norm_log_one_add_sub_self_le_sq hv
  have e2 := norm_log_one_add_sub_self_le_sq hv'
  rw [norm_neg] at e2
  have hn : ‖ζ / 2‖ = ‖ζ‖ / 2 := by rw [norm_div]; norm_num
  have hd : twoArtanhHalf ζ - ζ = (log (1 + ζ / 2) - ζ / 2) - (log (1 + -(ζ / 2)) - -(ζ / 2)) := by
    rw [twoArtanhHalf_eq_log_sub_log h]; ring
  have hE : ‖twoArtanhHalf ζ - ζ‖ ≤ ‖ζ‖ / 2 := by
    rw [hd]
    calc _ ≤ ‖log (1 + ζ / 2) - ζ / 2‖ + ‖log (1 + -(ζ / 2)) - -(ζ / 2)‖ := norm_sub_le _ _
      _ ≤ ‖ζ / 2‖ ^ 2 + ‖ζ / 2‖ ^ 2 := add_le_add e1 e2
      _ ≤ ‖ζ‖ / 2 := by rw [hn]; nlinarith [norm_nonneg ζ]
  constructor
  · have := norm_sub_norm_le ζ (twoArtanhHalf ζ)
    rw [norm_sub_rev] at this; linarith
  · have := norm_add_le ζ (twoArtanhHalf ζ - ζ)
    rw [add_sub_cancel] at this; linarith

lemma latticePoint_re (l : ℝ) (j k : ℤ) : (rectangularLatticePoint l j k).re = j * l := by simp [rectangularLatticePoint]
lemma latticePoint_im (l : ℝ) (j k : ℤ) : (rectangularLatticePoint l j k).im = k * (2 * π) := by simp [rectangularLatticePoint]
lemma latticePoint_add (l : ℝ) (a b c d : ℤ) : rectangularLatticePoint l (a + b) (c + d) = rectangularLatticePoint l a c + rectangularLatticePoint l b d := by
  simp only [rectangularLatticePoint]; push_cast; ring

lemma round_eq_of_le_of_lt {x : ℝ} {j : ℤ} (h1 : j - 1 / 2 ≤ x) (h2 : x < j + 1 / 2) : round x = j := by
  rw [round_eq, Int.floor_eq_iff]; constructor <;> linarith

lemma latticeReduce_bounds_and_latticeIndex_add (l : ℝ) (hl : 4 ≤ l) (z : ℂ) : |(latticeReduce l z).re| ≤ l / 2 ∧ |(latticeReduce l z).im| ≤ π ∧ ∀ j k : ℤ,
    realLatticeIndex l (z + rectangularLatticePoint l j k) = realLatticeIndex l z + j ∧ imagLatticeIndex (z + rectangularLatticePoint l j k) = imagLatticeIndex z + k ∧
    latticeReduce l (z + rectangularLatticePoint l j k) = SurfaceDegenerationHypotheses.latticeReduce l z ∧ (‖z - rectangularLatticePoint l j k‖ < 2 → realLatticeIndex l z = j ∧ imagLatticeIndex z = k) := by
  have hl0 : 0 < l := by linarith
  have hp : 0 < 2 * π := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [latticeReduce, sub_re, latticePoint_re, realLatticeIndex]
    rw [show z.re - (round (z.re / l) : ℤ) * l = l * (z.re / l - round (z.re / l)) by field_simp,
      abs_mul, abs_of_pos hl0]
    have := abs_sub_round (z.re / l)
    nlinarith
  · simp only [latticeReduce, sub_im, latticePoint_im, imagLatticeIndex]
    rw [show z.im - (round (z.im / (2 * π)) : ℤ) * (2 * π) =
      (2 * π) * (z.im / (2 * π) - round (z.im / (2 * π))) by field_simp, abs_mul, abs_of_pos hp]
    have := abs_sub_round (z.im / (2 * π))
    nlinarith
  intro j k
  have hj : realLatticeIndex l (z + rectangularLatticePoint l j k) = realLatticeIndex l z + j := by
    simp only [realLatticeIndex, add_re, latticePoint_re]
    rw [show (z.re + j * l) / l = z.re / l + j by field_simp, round_add_intCast]
  have hk : imagLatticeIndex (z + rectangularLatticePoint l j k) = imagLatticeIndex z + k := by
    simp only [imagLatticeIndex, add_im, latticePoint_im]
    rw [show (z.im + k * (2 * π)) / (2 * π) = z.im / (2 * π) + k by field_simp, round_add_intCast]
  refine ⟨hj, hk, ?_, ?_⟩
  · simp only [latticeReduce]; rw [hj, hk, latticePoint_add]; ring
  · intro h
    have hr := lt_of_le_of_lt (abs_re_le_norm _) h
    have hi := lt_of_le_of_lt (abs_im_le_norm _) h
    simp only [sub_re, sub_im, latticePoint_re, latticePoint_im] at hr hi
    have hr' := abs_lt.1 hr
    have hi' := abs_lt.1 hi
    have p3 := Real.pi_gt_three
    constructor
    · apply round_eq_of_le_of_lt
      · rw [le_div_iff₀ hl0]; nlinarith
      · rw [div_lt_iff₀ hl0]; nlinarith
    · apply round_eq_of_le_of_lt
      · rw [le_div_iff₀ hp]; nlinarith
      · rw [div_lt_iff₀ hp]; nlinarith

end MonopoleEquations.LocalCoordExpInverse
