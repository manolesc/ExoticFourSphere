import MonopoleEquations.NeckMetricEstimates.LocalFrameSystem
import Mathlib
open scoped ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
def logisticCurve (m H h : ℝ) : ℝ := m / (1 + Real.exp (H / 2 - h))
def LogisticCurveProperties : Prop := ∀ m x : ℝ, 0 < x → 4 * x ≤ m →
  let H := 2 * Real.log ((m - x) / x)
  2 ≤ H ∧ ContDiff ℝ ∞ (logisticCurve m H) ∧ StrictMono (logisticCurve m H) ∧ logisticCurve m H 0 = x ∧
  ∀ h, logisticCurve m H (H - h) = m - logisticCurve m H h ∧ 0 < logisticCurve m H h ∧ logisticCurve m H h < m ∧
    HasDerivAt (logisticCurve m H) (logisticCurve m H h * (m - logisticCurve m H h) / m) h ∧
    min (logisticCurve m H h) (m - logisticCurve m H h) / 2 ≤ logisticCurve m H h * (m - logisticCurve m H h) / m ∧
    logisticCurve m H h * (m - logisticCurve m H h) / m ≤ min (logisticCurve m H h) (m - logisticCurve m H h) ∧
    (0 ≤ h → h ≤ H → x ≤ min (logisticCurve m H h) (m - logisticCurve m H h)) ∧ (0 ≤ h → h ≤ 1 → logisticCurve m H h ≤ 3 * x)

theorem log_estimates : LogisticCurveProperties := by
  intro m x hx hm H
  have hm0 : 0 < m := by linarith
  have hK : 3 ≤ (m - x) / x := by rw [le_div_iff₀ hx]; linarith
  have hK0 : 0 < (m - x) / x := by linarith
  have hE : Real.exp (H / 2) = (m - x) / x := by
    have : H / 2 = Real.log ((m - x) / x) := by simp only [H]; ring
    rw [this, Real.exp_log hK0]
  have pos : ∀ h, 0 < 1 + Real.exp (H / 2 - h) := fun h => by positivity
  have mono : StrictMono (logisticCurve m H) := by
    intro a b hab
    unfold logisticCurve
    apply div_lt_div_of_pos_left hm0 (pos b)
    have := Real.exp_lt_exp.mpr (show H / 2 - b < H / 2 - a by linarith)
    linarith
  have zero : logisticCurve m H 0 = x := by
    unfold logisticCurve
    rw [sub_zero, hE, div_eq_iff (by positivity)]
    field_simp
    ring
  have symm : ∀ h, logisticCurve m H (H - h) = m - logisticCurve m H h := by
    intro h
    unfold logisticCurve
    have e1 : Real.exp (H / 2 - (H - h)) = (Real.exp (H / 2 - h))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [e1]
    have := Real.exp_pos (H / 2 - h)
    field_simp
    ring
  have p0 : ∀ h, 0 < logisticCurve m H h := fun h => div_pos hm0 (pos h)
  have p1 : ∀ h, logisticCurve m H h < m := fun h => by
    have := p0 (H - h); rw [symm] at this; linarith
  refine ⟨?_, ?_, mono, zero, fun h => ⟨symm h, p0 h, p1 h, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h1 : Real.exp 1 ≤ (m - x) / x := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hK
    have := (Real.le_log_iff_exp_le hK0).mpr h1
    simp only [H]; linarith
  · unfold logisticCurve
    exact contDiff_const.div (contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.sub contDiff_id)))
      fun h => (pos h).ne'
  · have d1 : HasDerivAt (fun h => 1 + Real.exp (H / 2 - h)) (-Real.exp (H / 2 - h)) h := by
      have := ((hasDerivAt_id h).const_sub (H / 2)).exp.const_add 1
      simpa using this
    have d2 := (hasDerivAt_const h m).div d1 (pos h).ne'
    have e : logisticCurve m H h * (m - logisticCurve m H h) / m =
        (0 * (1 + Real.exp (H / 2 - h)) - m * -Real.exp (H / 2 - h)) / (1 + Real.exp (H / 2 - h)) ^ 2 := by
      unfold logisticCurve
      have := pos h
      field_simp
      ring
    rw [e]
    exact d2
  · have a0 := p0 h; have a1 := p1 h
    rw [le_div_iff₀ hm0]
    rcases le_total (logisticCurve m H h) (m - logisticCurve m H h) with hh | hh
    · rw [min_eq_left hh]; nlinarith
    · rw [min_eq_right hh]; nlinarith
  · have a0 := p0 h; have a1 := p1 h
    rw [div_le_iff₀ hm0]
    rcases le_total (logisticCurve m H h) (m - logisticCurve m H h) with hh | hh
    · rw [min_eq_left hh]; nlinarith
    · rw [min_eq_right hh]; nlinarith
  · intro h0 h1
    refine le_min ?_ ?_
    · rw [← zero]; exact mono.monotone h0
    · rw [← symm, ← zero]; exact mono.monotone (by linarith)
  · intro h0 h1
    unfold logisticCurve
    rw [div_le_iff₀ (pos h), sub_eq_add_neg, Real.exp_add, hE]
    have e3 : Real.exp h ≤ 3 := le_trans (Real.exp_le_exp.mpr h1) (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
    have e4 : 1 / 3 ≤ Real.exp (-h) := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos h) e3
    have e5 : 3 * x * (1 + (m - x) / x * Real.exp (-h)) = 3 * x + 3 * (m - x) * Real.exp (-h) := by
      field_simp
    rw [e5]; nlinarith
end MonopoleEquations
