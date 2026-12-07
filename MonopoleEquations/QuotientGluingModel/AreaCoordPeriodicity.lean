import MonopoleEquations.QuotientGluingModel.SmoothLocalDiffeomorphLemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HorizontalTubeLocalCharts
open MonopoleEquations.BubbleGluing

theorem expNegDepth_ne_zero (g : GluingData) : (g.expNegDepth : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'

def bubbleMapInv (g : GluingData) (m : ℂ) : ℂ := conj (g.expNegDepth ^ 2 * (1 + m) / (2 * (1 - m)))

theorem isSmoothLocalDiffeomorphAt_horizontalNegBaseCoord_snd (g : GluingData) {x : ComplexTwoSpace} (hx : (2 * conj x.2 + g.expNegDepth ^ 2 : ℂ) ≠ 0) :
    IsSmoothLocalDiffeomorphAt (fun q : ComplexTwoSpace => (q.1, g.horizontalNegBaseCoord q.2)) x := by
  have hq := expNegDepth_ne_zero g
  refine isSmoothLocalDiffeomorphAt_map_snd_of_contDiffOn_inverse (f := g.horizontalNegBaseCoord) (g := bubbleMapInv g) (S := {ζ | (2 * conj ζ + g.expNegDepth ^ 2 : ℂ) ≠ 0})
    (T := {m | 1 - m ≠ 0}) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx
  · exact isOpen_ne_fun (by fun_prop) continuous_const
  · exact isOpen_ne_fun (by fun_prop) continuous_const
  · intro ζ hζ
    have hζ' : (2 * conj ζ + g.expNegDepth ^ 2 : ℂ) ≠ 0 := hζ
    show 1 - g.horizontalNegBaseCoord ζ ≠ 0
    have : 1 - g.horizontalNegBaseCoord ζ = 2 * g.expNegDepth ^ 2 / (2 * conj ζ + g.expNegDepth ^ 2) := by
      unfold GluingData.horizontalNegBaseCoord; field_simp; ring
    rw [this]; exact div_ne_zero (by simp [hq]) hζ'
  · intro m hm
    have hm' : 1 - m ≠ 0 := hm
    show (2 * conj (bubbleMapInv g m) + g.expNegDepth ^ 2 : ℂ) ≠ 0
    have : (2 * conj (bubbleMapInv g m) + g.expNegDepth ^ 2 : ℂ) = 2 * g.expNegDepth ^ 2 / (1 - m) := by
      simp only [bubbleMapInv, conj_conj]; field_simp; ring
    rw [this]; exact div_ne_zero (by simp [hq]) hm'
  · intro ζ hζ
    have hζ' : (2 * conj ζ + g.expNegDepth ^ 2 : ℂ) ≠ 0 := hζ
    show bubbleMapInv g (g.horizontalNegBaseCoord ζ) = ζ
    have : (g.expNegDepth ^ 2 * (1 + g.horizontalNegBaseCoord ζ) / (2 * (1 - g.horizontalNegBaseCoord ζ)) : ℂ) = conj ζ := by
      unfold GluingData.horizontalNegBaseCoord; field_simp; ring
    rw [bubbleMapInv, this, conj_conj]
  · intro m hm
    have hm' : 1 - m ≠ 0 := hm
    show g.horizontalNegBaseCoord (bubbleMapInv g m) = m
    unfold GluingData.horizontalNegBaseCoord; simp only [bubbleMapInv, conj_conj]
    field_simp; ring
  · exact contDiffOn_div ((contDiffOn_const.mul contDiff_conj.contDiffOn).sub contDiffOn_const)
      ((contDiffOn_const.mul contDiff_conj.contDiffOn).add contDiffOn_const) (fun ζ hζ => hζ)
  · exact contDiff_conj.comp_contDiffOn (contDiffOn_div (contDiffOn_const.mul (contDiffOn_const.add contDiffOn_id))
      (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id))
      (fun m hm => mul_ne_zero two_ne_zero hm))

theorem areaCoord_add_int_mul_depth (g : GluingData) (s : ℝ) (n : ℤ) : g.areaCoord (s + n * g.depth) = g.areaCoord s + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h := g.areaCoord_add_depth (s + n * g.depth)
    push_cast at ih ⊢
    rw [show s + (n + 1) * g.depth = s + n * g.depth + g.depth by ring, h, ih]; ring
  | pred n ih =>
    have h := g.areaCoord_add_depth (s + (-(n : ℝ) - 1) * g.depth)
    push_cast at ih ⊢
    rw [show s + (-(n : ℝ) - 1) * g.depth + g.depth = s + -(n : ℝ) * g.depth by ring, ih] at h
    linarith

theorem areaTwist_add_int (t : TwistFunctions) (x : ℝ) (n : ℤ) : t.areaTwist (x + n) = t.areaTwist x + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h := t.areaTwist_add_one (x + n)
    push_cast at ih ⊢
    rw [show x + (n + 1) = x + n + 1 by ring, h, ih]; ring
  | pred n ih =>
    have h := t.areaTwist_add_one (x + (-(n : ℝ) - 1))
    push_cast at ih ⊢
    rw [show x + (-(n : ℝ) - 1) + 1 = x + -(n : ℝ) by ring, ih] at h
    linarith

theorem angularTwist_add_int_mul_two_pi (t : TwistFunctions) (x : ℝ) (n : ℤ) : t.angularTwist (x + n * (2 * π)) = t.angularTwist x + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h := t.angularTwist_add_two_pi (x + n * (2 * π))
    push_cast at ih ⊢
    rw [show x + (n + 1) * (2 * π) = x + n * (2 * π) + 2 * π by ring, h, ih]; ring
  | pred n ih =>
    have h := t.angularTwist_add_two_pi (x + (-(n : ℝ) - 1) * (2 * π))
    push_cast at ih ⊢
    rw [show x + (-(n : ℝ) - 1) * (2 * π) + 2 * π = x + -(n : ℝ) * (2 * π) by ring, ih] at h
    linarith

theorem strictMono_areaCoord (g : GluingData) : StrictMono g.areaCoord := strictMono_of_deriv_pos g.deriv_areaCoord_pos

theorem areaCoord_zero (g : GluingData) : g.areaCoord 0 = 0 := by
  have h := g.areaCoord_neg 0
  simp only [neg_zero] at h
  linarith

theorem exists_areaCoord_eq (g : GluingData) (hL : 0 < g.depth) (v : ℝ) : ∃ s, g.areaCoord s = v := by
  have h1 : g.areaCoord (⌊v⌋ * g.depth) = ⌊v⌋ := by simpa [areaCoord_zero] using areaCoord_add_int_mul_depth g 0 ⌊v⌋
  have h2 : g.areaCoord (⌈v⌉ * g.depth) = ⌈v⌉ := by simpa [areaCoord_zero] using areaCoord_add_int_mul_depth g 0 ⌈v⌉
  have hle : (⌊v⌋ : ℝ) * g.depth ≤ ⌈v⌉ * g.depth :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Int.floor_le_ceil v) hL.le
  have hc : ContinuousOn g.areaCoord (Icc (⌊v⌋ * g.depth) (⌈v⌉ * g.depth)) :=
    g.contDiff_areaCoord.continuous.continuousOn
  have hv : v ∈ Icc (g.areaCoord (⌊v⌋ * g.depth)) (g.areaCoord (⌈v⌉ * g.depth)) := by
    rw [h1, h2]; exact ⟨Int.floor_le v, Int.le_ceil v⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc hle hc hv
  exact ⟨s, hs⟩

theorem logNorm_exp (w : ℂ) : logNorm (exp w) = w.re := by
  simp [logNorm, Complex.norm_exp]

end MonopoleEquations.HorizontalTubeLocalCharts
