import FourManifoldQuotient.CellHolonomy.FaceTwoFourTubeFaceMap

open Set unitInterval Complex

noncomputable section

namespace FourManifoldQuotient
namespace FaceTwoFourTube

theorem circle_exp_re (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ).re = Real.cos θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem circle_exp_im (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ).im = Real.sin θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

def baseAngle : Circle := Circle.exp (Real.pi / 2)

theorem coe_baseAngle : (baseAngle : ℂ) = Complex.I :=
  Complex.ext (by simp [baseAngle, circle_exp_re]) (by simp [baseAngle, circle_exp_im])

theorem intCast_mul_mem_slitPlane (s : ℤ) (hs : s ≠ 0) (z : ℂ) (h : 0 < (s : ℝ) * z.re ∨ z.im ≠ 0) :
    (s : ℂ) * z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    sub_zero, add_zero]
  rcases h with h | h
  · left; exact h
  · right; exact mul_ne_zero (by exact_mod_cast hs) h

theorem chamberSignVector_ne_zero : ∀ C i, chamberSignVector C i ≠ 0 := by decide

section
variable (w : ℂ) (z : Circle) (hw : IsFarFromPlusMinusOne w)
theorem arrangementForm_zero_continuousFaceMap : arrangementForm 0 (continuousFaceMap (tubePoint w z hw)).1 = (w - 1) / 2 := by simp [arrangementForm, continuousFaceMap, faceMap, tubePoint]
theorem arrangementForm_one_continuousFaceMap : arrangementForm 1 (continuousFaceMap (tubePoint w z hw)).1 = (w + 1) + (z : ℂ) / 10 := by simp [arrangementForm, continuousFaceMap, faceMap, tubePoint]; ring
theorem arrangementForm_two_continuousFaceMap : arrangementForm 2 (continuousFaceMap (tubePoint w z hw)).1 = 2 + (z : ℂ) / 10 := by simp [arrangementForm, continuousFaceMap, faceMap, tubePoint]; ring
theorem arrangementForm_three_continuousFaceMap : arrangementForm 3 (continuousFaceMap (tubePoint w z hw)).1 = (w - 1) + (z : ℂ) / 10 := by simp [arrangementForm, continuousFaceMap, faceMap, tubePoint]; ring
theorem arrangementForm_four_continuousFaceMap : arrangementForm 4 (continuousFaceMap (tubePoint w z hw)).1 = (z : ℂ) / 10 := by simp [arrangementForm, continuousFaceMap, faceMap, tubePoint]; ring
end

theorem continuousFaceMap_mem_chamberSlitSet (C : Fin 12) (w : ℂ) (z : Circle) (hw : IsFarFromPlusMinusOne w)
    (h0 : 0 < (chamberSignVector C 0 : ℝ) * ((w - 1) / 2).re ∨ ((w - 1) / 2).im ≠ 0)
    (h1 : 0 < (chamberSignVector C 1 : ℝ) * ((w + 1) + (z : ℂ) / 10).re ∨ ((w + 1) + (z : ℂ) / 10).im ≠ 0)
    (h2 : 0 < (chamberSignVector C 2 : ℝ) * (2 + (z : ℂ) / 10).re ∨ (2 + (z : ℂ) / 10).im ≠ 0)
    (h3 : 0 < (chamberSignVector C 3 : ℝ) * ((w - 1) + (z : ℂ) / 10).re ∨ ((w - 1) + (z : ℂ) / 10).im ≠ 0)
    (h4 : 0 < (chamberSignVector C 4 : ℝ) * ((z : ℂ) / 10).re ∨ ((z : ℂ) / 10).im ≠ 0) :
    continuousFaceMap (tubePoint w z hw) ∈ chamberSlitSet C := by
  have k0 : (chamberSignVector C 0 : ℂ) * arrangementForm 0 (continuousFaceMap (tubePoint w z hw)).1 ∈ slitPlane := by
    rw [arrangementForm_zero_continuousFaceMap]; exact intCast_mul_mem_slitPlane _ (chamberSignVector_ne_zero _ _) _ h0
  have k1 : (chamberSignVector C 1 : ℂ) * arrangementForm 1 (continuousFaceMap (tubePoint w z hw)).1 ∈ slitPlane := by
    rw [arrangementForm_one_continuousFaceMap]; exact intCast_mul_mem_slitPlane _ (chamberSignVector_ne_zero _ _) _ h1
  have k2 : (chamberSignVector C 2 : ℂ) * arrangementForm 2 (continuousFaceMap (tubePoint w z hw)).1 ∈ slitPlane := by
    rw [arrangementForm_two_continuousFaceMap]; exact intCast_mul_mem_slitPlane _ (chamberSignVector_ne_zero _ _) _ h2
  have k3 : (chamberSignVector C 3 : ℂ) * arrangementForm 3 (continuousFaceMap (tubePoint w z hw)).1 ∈ slitPlane := by
    rw [arrangementForm_three_continuousFaceMap]; exact intCast_mul_mem_slitPlane _ (chamberSignVector_ne_zero _ _) _ h3
  have k4 : (chamberSignVector C 4 : ℂ) * arrangementForm 4 (continuousFaceMap (tubePoint w z hw)).1 ∈ slitPlane := by
    rw [arrangementForm_four_continuousFaceMap]; exact intCast_mul_mem_slitPlane _ (chamberSignVector_ne_zero _ _) _ h4
  intro i
  fin_cases i
  exacts [k0, k1, k2, k3, k4]

theorem continuousFaceMap_baseAngle_mem_chamberSlitSet (C : Fin 12) (w : ℂ) (hw : IsFarFromPlusMinusOne w)
    (h0 : 0 < (chamberSignVector C 0 : ℝ) * (w.re - 1) ∨ w.im ≠ 0)
    (h1 : 0 < (chamberSignVector C 1 : ℝ) * (w.re + 1) ∨ w.im + 1 / 10 ≠ 0)
    (h3 : 0 < (chamberSignVector C 3 : ℝ) * (w.re - 1) ∨ w.im + 1 / 10 ≠ 0) :
    continuousFaceMap (tubePoint w baseAngle hw) ∈ chamberSlitSet C := by
  apply continuousFaceMap_mem_chamberSlitSet <;> (try simp only [coe_baseAngle])
  · simp
    rcases h0 with h | h
    · left; linarith
    · right; intro h'; apply h; linarith
  · simp
    rcases h1 with h | h
    · left; linarith
    · right; intro h'; apply h; linarith
  · simp
  · simp
    rcases h3 with h | h
    · left; linarith
    · right; intro h'; apply h; linarith
  · right; simp

theorem continuousFaceMap_circleExp_mem_chamberSlitSet (C : Fin 12) (w : ℂ) (hw : IsFarFromPlusMinusOne w) (him : w.im = 3 / 10) (θ : ℝ)
    (hs2 : 0 < (chamberSignVector C 2 : ℝ))
    (h4 : 0 < (chamberSignVector C 4 : ℝ) * Real.cos θ ∨ Real.sin θ ≠ 0) :
    continuousFaceMap (tubePoint w (Circle.exp θ) hw) ∈ chamberSlitSet C := by
  have hs := Real.neg_one_le_sin θ
  have hc := Real.neg_one_le_cos θ
  apply continuousFaceMap_mem_chamberSlitSet
  · right; simp [him]
  · right; simp [-Circle.coe_exp, him, circle_exp_im]; intro h'; linarith
  · left; simp [-Circle.coe_exp, circle_exp_re]; apply mul_pos hs2; linarith
  · right; simp [-Circle.coe_exp, him, circle_exp_im]; intro h'; linarith
  · simp [-Circle.coe_exp, circle_exp_re, circle_exp_im]
    rcases h4 with h | h
    · left; linarith
    · right; exact h

theorem continuousFaceMap_mem_imaginaryDirectionTube (D : Fin 6) (w : ℂ) (z : Circle) (hw : IsFarFromPlusMinusOne w)
    (h0 : 0 < (imaginaryDirectionSign D 0 : ℝ) * ((w - 1) / 2).im)
    (h1 : 0 < (imaginaryDirectionSign D 1 : ℝ) * ((w + 1) + (z : ℂ) / 10).im)
    (h2 : 0 < (imaginaryDirectionSign D 2 : ℝ) * (2 + (z : ℂ) / 10).im)
    (h3 : 0 < (imaginaryDirectionSign D 3 : ℝ) * ((w - 1) + (z : ℂ) / 10).im)
    (h4 : 0 < (imaginaryDirectionSign D 4 : ℝ) * ((z : ℂ) / 10).im) :
    continuousFaceMap (tubePoint w z hw) ∈ imaginaryDirectionTube D := by
  have k0 : 0 < (imaginaryDirectionSign D 0 : ℝ) * (arrangementForm 0 (continuousFaceMap (tubePoint w z hw)).1).im := by rw [arrangementForm_zero_continuousFaceMap]; exact h0
  have k1 : 0 < (imaginaryDirectionSign D 1 : ℝ) * (arrangementForm 1 (continuousFaceMap (tubePoint w z hw)).1).im := by rw [arrangementForm_one_continuousFaceMap]; exact h1
  have k2 : 0 < (imaginaryDirectionSign D 2 : ℝ) * (arrangementForm 2 (continuousFaceMap (tubePoint w z hw)).1).im := by rw [arrangementForm_two_continuousFaceMap]; exact h2
  have k3 : 0 < (imaginaryDirectionSign D 3 : ℝ) * (arrangementForm 3 (continuousFaceMap (tubePoint w z hw)).1).im := by rw [arrangementForm_three_continuousFaceMap]; exact h3
  have k4 : 0 < (imaginaryDirectionSign D 4 : ℝ) * (arrangementForm 4 (continuousFaceMap (tubePoint w z hw)).1).im := by rw [arrangementForm_four_continuousFaceMap]; exact h4
  intro i
  fin_cases i
  exacts [k0, k1, k2, k3, k4]

def baseCenter : ℂ := ((0 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I
def loopBreakCenter : ℂ := ((0 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * Complex.I

theorem isFarFromPlusMinusOne_baseCenter : IsFarFromPlusMinusOne baseCenter := isFarFromPlusMinusOne_of_abs_im (by simp [baseCenter]; norm_num [abs_of_pos])
theorem isFarFromPlusMinusOne_loopBreakCenter : IsFarFromPlusMinusOne loopBreakCenter := isFarFromPlusMinusOne_of_abs_im (by simp [loopBreakCenter]; norm_num [abs_of_neg])

def basePoint : ↥(pantsTube horizontalTubeRadius) := tubePoint baseCenter baseAngle isFarFromPlusMinusOne_baseCenter
def loopBreakPoint : ↥(pantsTube horizontalTubeRadius) := tubePoint loopBreakCenter baseAngle isFarFromPlusMinusOne_loopBreakCenter
def angleLoopBreakPoint : ↥(pantsTube horizontalTubeRadius) := tubePoint baseCenter (Circle.exp (3 * Real.pi / 2)) isFarFromPlusMinusOne_baseCenter

theorem faceMap_basePoint_mem_imaginaryDirectionTube : continuousFaceMap basePoint ∈ imaginaryDirectionTube 1 := by
  apply continuousFaceMap_mem_imaginaryDirectionTube <;> simp [baseCenter, coe_baseAngle, imaginaryDirectionSign] <;> norm_num

theorem faceMap_loopBreakPoint_mem_imaginaryDirectionTube : continuousFaceMap loopBreakPoint ∈ imaginaryDirectionTube 3 := by
  apply continuousFaceMap_mem_imaginaryDirectionTube <;> simp [loopBreakCenter, coe_baseAngle, imaginaryDirectionSign] <;> norm_num

theorem sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]

theorem faceMap_angleLoopBreakPoint_mem_imaginaryDirectionTube : continuousFaceMap angleLoopBreakPoint ∈ imaginaryDirectionTube 0 := by
  apply continuousFaceMap_mem_imaginaryDirectionTube <;> simp [-Circle.coe_exp, baseCenter, circle_exp_im, sin_three_pi_div_two, imaginaryDirectionSign] <;> norm_num

theorem tubePoint_exp_five_pi_div_two_eq_basePoint : tubePoint baseCenter (Circle.exp (5 * Real.pi / 2)) isFarFromPlusMinusOne_baseCenter = basePoint := by
  have h : Circle.exp (5 * Real.pi / 2) = baseAngle := by
    apply Circle.ext
    rw [coe_baseAngle]
    apply Complex.ext
    · rw [circle_exp_re, show 5 * Real.pi / 2 = Real.pi / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi]
      simp
    · rw [circle_exp_im, show 5 * Real.pi / 2 = Real.pi / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi]
      simp
  simp only [basePoint, h]

end FaceTwoFourTube
end FourManifoldQuotient

end
