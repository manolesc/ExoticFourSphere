import FourManifoldQuotient.CellHolonomy.PantsTables
import FourManifoldQuotient.CellHolonomy.WordNormalForm
import FourManifoldQuotient.CellHolonomy.HolonomyBasic

open Set unitInterval Complex

noncomputable section

namespace FourManifoldQuotient
namespace FaceTwoFourTube

noncomputable def faceMap (p : ℂ × Circle × ℝ) : ℂ × ℂ :=
  ((p.1 - 1) / 2, 1 + (p.1 - 1) / 2 + p.2.2 * p.2.1)

theorem norm_ofReal_mul_circle (r : ℝ) (hr : 0 < r) (z : Circle) : ‖(r : ℂ) * (z : ℂ)‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

theorem add_ofReal_mul_circle_ne_zero (a : ℂ) (r : ℝ) (hr : 0 < r) (z : Circle) (h : r < ‖a‖) :
    a + (r : ℂ) * z ≠ 0 := by
  intro h0
  have : a = -((r : ℂ) * z) := eq_neg_of_add_eq_zero_left h0
  rw [this, norm_neg, norm_ofReal_mul_circle r hr] at h
  exact lt_irrefl _ h

theorem faceMap_mem_arrangementComplement (p : ℂ × Circle × ℝ) (hp : p ∈ pantsTube horizontalTubeRadius) : faceMap p ∈ arrangementComplement := by
  obtain ⟨h1, h2, hr0, hr⟩ := hp
  simp only [horizontalTubeRadius, lt_min_iff] at hr
  obtain ⟨hr1, hrm, hrp⟩ := hr
  have e0 : arrangementForm 0 (faceMap p) = (p.1 - 1) / 2 := by simp [arrangementForm, faceMap]
  have e1 : arrangementForm 1 (faceMap p) = (p.1 + 1) + (p.2.2 : ℂ) * p.2.1 := by simp [arrangementForm, faceMap]; ring
  have e2 : arrangementForm 2 (faceMap p) = 2 + (p.2.2 : ℂ) * p.2.1 := by simp [arrangementForm, faceMap]; ring
  have e3 : arrangementForm 3 (faceMap p) = (p.1 - 1) + (p.2.2 : ℂ) * p.2.1 := by simp [arrangementForm, faceMap]; ring
  have e4 : arrangementForm 4 (faceMap p) = (p.2.2 : ℂ) * p.2.1 := by simp [arrangementForm, faceMap]; ring
  have n0 : arrangementForm 0 (faceMap p) ≠ 0 := by rw [e0]; exact div_ne_zero (sub_ne_zero.2 h1) two_ne_zero
  have n1 : arrangementForm 1 (faceMap p) ≠ 0 := by rw [e1]; exact add_ofReal_mul_circle_ne_zero _ _ hr0 _ hrp
  have n2 : arrangementForm 2 (faceMap p) ≠ 0 := by
    rw [e2]; exact add_ofReal_mul_circle_ne_zero _ _ hr0 _ (by simp; linarith)
  have n3 : arrangementForm 3 (faceMap p) ≠ 0 := by rw [e3]; exact add_ofReal_mul_circle_ne_zero _ _ hr0 _ hrm
  have n4 : arrangementForm 4 (faceMap p) ≠ 0 := by
    rw [e4]; intro h; have := norm_ofReal_mul_circle _ hr0 p.2.1; rw [h, norm_zero] at this; linarith
  intro i
  fin_cases i
  exacts [n0, n1, n2, n3, n4]

noncomputable def continuousFaceMap : C(↥(pantsTube horizontalTubeRadius), ↥arrangementComplement) where
  toFun p := ⟨faceMap p.1, faceMap_mem_arrangementComplement p.1 p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have : Continuous faceMap := by unfold faceMap; fun_prop
    exact this.comp continuous_subtype_val

def IsFarFromPlusMinusOne (w : ℂ) : Prop := 1 / 10 < ‖w - 1‖ ∧ 1 / 10 < ‖w + 1‖

theorem mem_pantsTube_of_isFarFromPlusMinusOne {w : ℂ} (z : Circle) (hw : IsFarFromPlusMinusOne w) : (w, z, (1 / 10 : ℝ)) ∈ pantsTube horizontalTubeRadius := by
  obtain ⟨h1, h2⟩ := hw
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · intro h; simp only at h; rw [h] at h1; simp at h1; linarith
  · intro h; simp only at h; rw [h] at h2; simp at h2; linarith
  · simp only [horizontalTubeRadius, lt_min_iff]; exact ⟨by norm_num, h1, h2⟩

def tubePoint (w : ℂ) (z : Circle) (hw : IsFarFromPlusMinusOne w) : ↥(pantsTube horizontalTubeRadius) := ⟨(w, z, 1 / 10), mem_pantsTube_of_isFarFromPlusMinusOne z hw⟩

theorem isFarFromPlusMinusOne_of_abs_im {w : ℂ} (h : 1 / 10 < |w.im|) : IsFarFromPlusMinusOne w := by
  constructor
  · calc 1 / 10 < |w.im| := h
      _ = |(w - 1).im| := by simp
      _ ≤ ‖w - 1‖ := Complex.abs_im_le_norm _
  · calc 1 / 10 < |w.im| := h
      _ = |(w + 1).im| := by simp
      _ ≤ ‖w + 1‖ := Complex.abs_im_le_norm _

theorem isFarFromPlusMinusOne_of_abs_re {w : ℂ} (h1 : 1 / 10 < |w.re - 1|) (h2 : 1 / 10 < |w.re + 1|) : IsFarFromPlusMinusOne w := by
  constructor
  · calc 1 / 10 < |w.re - 1| := h1
      _ = |(w - 1).re| := by simp
      _ ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
  · calc 1 / 10 < |w.re + 1| := h2
      _ = |(w + 1).re| := by simp
      _ ≤ ‖w + 1‖ := Complex.abs_re_le_norm _

noncomputable def horizontalSegment (x0 x1 y : ℝ) : Path ((x0 : ℂ) + (y : ℂ) * Complex.I) ((x1 : ℂ) + (y : ℂ) * Complex.I) where
  toFun t := ((x0 + (t : ℝ) * (x1 - x0) : ℝ) : ℂ) + (y : ℂ) * Complex.I
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

noncomputable def verticalSegment (x y0 y1 : ℝ) : Path ((x : ℂ) + (y0 : ℂ) * Complex.I) ((x : ℂ) + (y1 : ℂ) * Complex.I) where
  toFun t := (x : ℂ) + ((y0 + (t : ℝ) * (y1 - y0) : ℝ) : ℂ) * Complex.I
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

@[simp] theorem horizontalSegment_re (x0 x1 y : ℝ) (t : I) : (horizontalSegment x0 x1 y t).re = x0 + t * (x1 - x0) := by
  simp [horizontalSegment]
@[simp] theorem horizontalSegment_im (x0 x1 y : ℝ) (t : I) : (horizontalSegment x0 x1 y t).im = y := by
  simp [horizontalSegment]
@[simp] theorem verticalSegment_re (x y0 y1 : ℝ) (t : I) : (verticalSegment x y0 y1 t).re = x := by
  simp [verticalSegment]
@[simp] theorem verticalSegment_im (x y0 y1 : ℝ) (t : I) : (verticalSegment x y0 y1 t).im = y0 + t * (y1 - y0) := by
  simp [verticalSegment]

theorem isFarFromPlusMinusOne_horizontalSegment (x0 x1 y : ℝ) (hy : 1 / 10 < |y|) (t : I) : IsFarFromPlusMinusOne (horizontalSegment x0 x1 y t) :=
  isFarFromPlusMinusOne_of_abs_im (by simpa using hy)

theorem isFarFromPlusMinusOne_verticalSegment (x y0 y1 : ℝ) (h1 : 1 / 10 < |x - 1|) (h2 : 1 / 10 < |x + 1|) (t : I) :
    IsFarFromPlusMinusOne (verticalSegment x y0 y1 t) :=
  isFarFromPlusMinusOne_of_abs_re (by simpa using h1) (by simpa using h2)

def liftPath {a b : ℂ} (z : Circle) (c : Path a b) (hc : ∀ t, IsFarFromPlusMinusOne (c t)) :
    Path (tubePoint a z (by simpa using hc 0)) (tubePoint b z (by simpa using hc 1)) where
  toFun t := tubePoint (c t) z (hc t)
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  source' := by simp [tubePoint]
  target' := by simp [tubePoint]

@[simp] theorem liftPath_apply {a b : ℂ} (z : Circle) (c : Path a b) (hc : ∀ t, IsFarFromPlusMinusOne (c t)) (t : I) :
    liftPath z c hc t = tubePoint (c t) z (hc t) := rfl

end FaceTwoFourTube
end FourManifoldQuotient

end
