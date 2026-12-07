import FourManifoldQuotient.EtaleQuotientGluing.GluedClosedManifold
import Mathlib.Analysis.Real.Pi.Bounds

open scoped ContDiff Real
open Set

noncomputable section
namespace FourManifoldQuotient
namespace SmoothStaircase

def staircase (h : ℝ → ℝ) (x : ℝ) : ℝ := (⌊x⌋ : ℝ) + h (x - ⌊x⌋)

variable {h : ℝ → ℝ} {b : ℝ}

lemma staircase_eq_int_add (hb0 : 0 ≤ b) (h0 : ∀ y ≤ 0, h y = 0) (h1 : ∀ y, b ≤ y → h y = 1) (n : ℤ)
    (x : ℝ) (hx1 : (n : ℝ) - 1 + b ≤ x) (hx2 : x < n + 1) : staircase h x = n + h (x - n) := by
  unfold staircase
  rcases lt_or_ge x n with hlt | hge
  · have hfl : ⌊x⌋ = n - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hfl, h0 (x - n) (by linarith), h1 _ (by push_cast; linarith)]; push_cast; ring
  · have hfl : ⌊x⌋ = n := by rw [Int.floor_eq_iff]; constructor <;> linarith
    rw [hfl]

lemma contDiff_staircase (hb0 : 0 ≤ b) (hb1 : b < 1) (h0 : ∀ y ≤ 0, h y = 0)
    (h1 : ∀ y, b ≤ y → h y = 1) (hs : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (staircase h) := by
  rw [contDiff_iff_contDiffAt]
  intro x0
  set n := ⌊x0⌋
  have hn1 : (n : ℝ) ≤ x0 := Int.floor_le x0
  have hn2 : x0 < n + 1 := Int.lt_floor_add_one x0
  have hev : (fun x => (n : ℝ) + h (x - n)) =ᶠ[nhds x0] staircase h := by
    filter_upwards [Ioo_mem_nhds (show (n : ℝ) - 1 + b < x0 by linarith) hn2] with x hx
    exact (staircase_eq_int_add hb0 h0 h1 n x hx.1.le hx.2).symm
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev.symm
  exact (contDiffAt_const.add (hs.contDiffAt.comp x0 (contDiffAt_id.sub contDiffAt_const)))

lemma nonneg_and_le_one_of_monotone (h0 : ∀ y ≤ 0, h y = 0) (h1 : ∀ y, b ≤ y → h y = 1) (hm : Monotone h) (y : ℝ) :
    0 ≤ h y ∧ h y ≤ 1 := by
  constructor
  · rw [← h0 (min y 0) (min_le_right _ _)]; exact hm (min_le_left _ _)
  · rw [← h1 (max y b) (le_max_right _ _)]; exact hm (le_max_left _ _)

lemma monotone_staircase (h0 : ∀ y ≤ 0, h y = 0) (h1 : ∀ y, b ≤ y → h y = 1) (hm : Monotone h) :
    Monotone (staircase h) := by
  intro x y hxy
  unfold staircase
  rcases eq_or_lt_of_le (Int.floor_mono hxy) with he | hl
  · rw [he]; gcongr
    exact hm (by linarith)
  · have h1' : ⌊x⌋ + 1 ≤ ⌊y⌋ := hl
    have h1'' : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast h1'
    have := (nonneg_and_le_one_of_monotone h0 h1 hm (x - ⌊x⌋)).2
    have := (nonneg_and_le_one_of_monotone h0 h1 hm (y - ⌊y⌋)).1
    linarith

lemma staircase_add_one (x : ℝ) : staircase h (x + 1) = staircase h x + 1 := by
  unfold staircase
  rw [Int.floor_add_one]; push_cast; ring_nf

def smoothStepProfile (y : ℝ) : ℝ := Real.smoothTransition ((2 * π * y - 2) / (4 / 5))

def doubleStepProfile (y : ℝ) : ℝ :=
  Real.smoothTransition ((y - 1 / 8) * 8) / 2 + Real.smoothTransition ((y - 3 / 4) * 8) / 2

lemma smoothStepProfile_eq_zero_of_nonpos : ∀ y ≤ 0, smoothStepProfile y = 0 := by
  intro y hy; rw [smoothStepProfile]; apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  nlinarith [Real.pi_pos]

lemma smoothStepProfile_eq_one_of_le : ∀ y, 14 / (10 * π) ≤ y → smoothStepProfile y = 1 := by
  intro y hy; unfold smoothStepProfile; apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by norm_num)]
  have : 14 / 10 ≤ π * y := by
    rw [div_le_iff₀ (by positivity)] at hy; linarith
  linarith

lemma contDiff_smoothStepProfile : ContDiff ℝ ∞ smoothStepProfile := by
  unfold smoothStepProfile
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

lemma monotone_smoothStepProfile : Monotone smoothStepProfile := by
  intro x y hxy; unfold smoothStepProfile
  apply Real.smoothTransition.monotone
  gcongr

lemma doubleStepProfile_eq_zero_of_nonpos : ∀ y ≤ 0, doubleStepProfile y = 0 := by
  intro y hy; unfold doubleStepProfile
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith),
    Real.smoothTransition.zero_of_nonpos (by nlinarith)]; norm_num

lemma doubleStepProfile_eq_one_of_le : ∀ y, 7 / 8 ≤ y → doubleStepProfile y = 1 := by
  intro y hy; unfold doubleStepProfile
  rw [Real.smoothTransition.one_of_one_le (by nlinarith),
    Real.smoothTransition.one_of_one_le (by nlinarith)]; norm_num

lemma doubleStepProfile_eq_zero_of_le_one_eighth : ∀ y ≤ 1 / 8, doubleStepProfile y = 0 := by
  intro y hy; unfold doubleStepProfile
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith),
    Real.smoothTransition.zero_of_nonpos (by nlinarith)]; norm_num

lemma doubleStepProfile_eq_half : ∀ y, 1 / 4 ≤ y → y ≤ 3 / 4 → doubleStepProfile y = 1 / 2 := by
  intro y hy hy'; unfold doubleStepProfile
  rw [Real.smoothTransition.one_of_one_le (by nlinarith),
    Real.smoothTransition.zero_of_nonpos (by nlinarith)]; norm_num

lemma contDiff_doubleStepProfile : ContDiff ℝ ∞ doubleStepProfile := by
  unfold doubleStepProfile
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).div_const _ |>.add
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).div_const _)

lemma monotone_doubleStepProfile : Monotone doubleStepProfile := by
  intro x y hxy; unfold doubleStepProfile
  have := Real.smoothTransition.monotone (show (x - 1 / 8) * 8 ≤ (y - 1 / 8) * 8 by linarith)
  have := Real.smoothTransition.monotone (show (x - 3 / 4) * 8 ≤ (y - 3 / 4) * 8 by linarith)
  linarith

lemma fourteen_div_ten_mul_pi_lt_one : 14 / (10 * π) < 1 := by
  rw [div_lt_one (by positivity)]; linarith [Real.pi_gt_three]

end SmoothStaircase

end FourManifoldQuotient
