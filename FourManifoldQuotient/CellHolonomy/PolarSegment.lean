import FourManifoldQuotient.CellHolonomy.TubeMapsOfSmallPoints

open Set unitInterval

namespace FourManifoldQuotient
namespace PolarSegmentPaths

def linearInterp (a b t : ℝ) : ℝ := a + t * (b - a)

noncomputable def polarPoint (r φ ψ : ℝ) : ℂ × Circle :=
  ((r : ℂ) * Complex.exp (φ * Complex.I), Circle.exp ψ)

noncomputable def floorDivTwoPi (x : ℝ) : ℤ := ⌊x / (2 * Real.pi)⌋

theorem le_linearInterp_and_linearInterp_le (a b x0 x1 : ℝ) (t : I) (h0 : a ≤ x0) (h0' : x0 ≤ b) (h1 : a ≤ x1)
    (h1' : x1 ≤ b) : a ≤ linearInterp x0 x1 t ∧ linearInterp x0 x1 t ≤ b := by
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  unfold linearInterp
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h0), mul_nonneg ht0 (sub_nonneg.2 h1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h0'), mul_nonneg ht0 (sub_nonneg.2 h1')]

theorem norm_ofReal_mul_exp (r φ : ℝ) (hr : 0 ≤ r) : ‖(r : ℂ) * Complex.exp (φ * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
    abs_of_nonneg hr]

theorem re_ofReal_mul_exp (r φ : ℝ) : ((r : ℂ) * Complex.exp (φ * Complex.I)).re = r * Real.cos φ := by
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem im_ofReal_mul_exp (r φ : ℝ) : ((r : ℂ) * Complex.exp (φ * Complex.I)).im = r * Real.sin φ := by
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem ofReal_mul_exp_mem_midAnnularRegion (r φ : ℝ) (h1 : 1 / 3 ≤ r) (h2 : r ≤ 3) (h : (r = 1 / 3 ∨ r = 3) ∨ Real.cos φ = 0) :
    (r : ℂ) * Complex.exp (φ * Complex.I) ∈ midAnnularRegion := by
  set x := (r : ℂ) * Complex.exp (φ * Complex.I) with hx
  have hn : ‖x‖ = r := norm_ofReal_mul_exp r φ (by linarith)
  refine ⟨by rw [hn]; linarith, by rw [hn]; linarith, ?_, ?_⟩
  · rcases h with h | h
    · have := abs_norm_sub_norm_le x 1
      rw [hn, norm_one] at this
      rcases h with rfl | rfl <;> norm_num [abs_of_neg, abs_of_pos] at this ⊢ <;> linarith
    · have := Complex.abs_re_le_norm (x - 1)
      rw [Complex.sub_re, hx, re_ofReal_mul_exp, h] at this; norm_num at this; linarith
  · rcases h with h | h
    · have := abs_norm_sub_norm_le x (-1)
      rw [hn, norm_neg, norm_one, sub_neg_eq_add] at this
      rcases h with rfl | rfl <;> norm_num [abs_of_neg, abs_of_pos] at this ⊢ <;> linarith
    · have := Complex.abs_re_le_norm (x + 1)
      rw [Complex.add_re, hx, re_ofReal_mul_exp, h] at this; norm_num at this; linarith

structure PolarSegment where
  startRadius : ℝ
  endRadius : ℝ
  startAngle : ℝ
  endAngle : ℝ
  startFiberAngle : ℝ
  endFiberAngle : ℝ

namespace PolarSegment
variable (S : PolarSegment)

def IsAdmissible : Prop := (S.startRadius = S.endRadius ∧ (S.startRadius = 1 / 3 ∨ S.startRadius = 3)) ∨
  (S.startAngle = S.endAngle ∧ Real.cos S.startAngle = 0 ∧ 1 / 3 ≤ S.startRadius ∧ S.startRadius ≤ 3 ∧ 1 / 3 ≤ S.endRadius ∧ S.endRadius ≤ 3)

noncomputable def pointAt (t : ℝ) : ℂ × Circle :=
  polarPoint (linearInterp S.startRadius S.endRadius t) (linearInterp S.startAngle S.endAngle t) (linearInterp S.startFiberAngle S.endFiberAngle t)

theorem pointAt_zero : S.pointAt 0 = polarPoint S.startRadius S.startAngle S.startFiberAngle := by simp [pointAt, linearInterp]
theorem pointAt_one : S.pointAt 1 = polarPoint S.endRadius S.endAngle S.endFiberAngle := by simp [pointAt, linearInterp]

theorem linearInterp_radius_bounds (hS : S.IsAdmissible) (t : I) : 1 / 3 ≤ linearInterp S.startRadius S.endRadius t ∧ linearInterp S.startRadius S.endRadius t ≤ 3 := by
  rcases hS with ⟨h, h'⟩ | ⟨_, _, a, b, c, d⟩
  · rw [← h]; simp only [linearInterp, sub_self, mul_zero, add_zero]
    rcases h' with h' | h' <;> rw [h'] <;> norm_num
  · exact le_linearInterp_and_linearInterp_le _ _ _ _ t a b c d

theorem pointAt_mem_midRegionProdCircle (hS : S.IsAdmissible) (t : I) : S.pointAt t ∈ midRegionProdCircle := by
  obtain ⟨h1, h2⟩ := S.linearInterp_radius_bounds hS t
  refine ofReal_mul_exp_mem_midAnnularRegion _ _ h1 h2 ?_
  rcases hS with ⟨h, h'⟩ | ⟨h, h', _⟩
  · left; rw [linearInterp, ← h]; simpa using h'
  · right; rw [linearInterp, ← h]; simpa using h'

theorem continuous_pointAt : Continuous fun t : I => S.pointAt t := by
  unfold pointAt polarPoint linearInterp
  have h1 : Continuous fun t : I => Circle.exp (S.startFiberAngle + (t : ℝ) * (S.endFiberAngle - S.startFiberAngle)) :=
    Circle.exp.continuous.comp (by fun_prop)
  fun_prop

noncomputable def toPath (hS : S.IsAdmissible) (p q : ↥midRegionProdCircle) (hp : S.pointAt 0 = p.1) (hq : S.pointAt 1 = q.1) :
    Path p q where
  toFun t := ⟨S.pointAt t, S.pointAt_mem_midRegionProdCircle hS t⟩
  continuous_toFun := S.continuous_pointAt.subtype_mk _
  source' := Subtype.ext (by simpa using hp)
  target' := Subtype.ext (by simpa using hq)

theorem toPath_apply (hS : S.IsAdmissible) (p q : ↥midRegionProdCircle) (hp : S.pointAt 0 = p.1) (hq : S.pointAt 1 = q.1) (t : I) :
    (S.toPath hS p q hp hq t).1 = S.pointAt t := rfl

end PolarSegment
end PolarSegmentPaths
end FourManifoldQuotient
