import FourManifoldQuotient.CellHolonomy.PantsTables
import FourManifoldQuotient.CellHolonomy.HolonomyBasic
import FourManifoldQuotient.CellHolonomy.WordNormalForm

open Set unitInterval

namespace FourManifoldQuotient
namespace FaceOneFourTube

noncomputable section

def complexOfReIm (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

@[simp] theorem complexOfReIm_re (x y : ℝ) : (complexOfReIm x y).re = x := by simp [complexOfReIm]
@[simp] theorem complexOfReIm_im (x y : ℝ) : (complexOfReIm x y).im = y := by simp [complexOfReIm]

def interpolate (a b : ℝ) (t : ℝ) : ℝ := a + t * (b - a)

@[simp] theorem interpolate_zero (a b : ℝ) : interpolate a b 0 = a := by simp [interpolate]
@[simp] theorem interpolate_one (a b : ℝ) : interpolate a b 1 = b := by simp [interpolate]

theorem continuous_interpolate (a b : ℝ) : Continuous (interpolate a b) := by unfold interpolate; fun_prop

def HasTubeRadiusGtTenth (x y : ℝ) : Prop := 1/10 < horizontalTubeRadius (complexOfReIm x y)

theorem hasTubeRadiusGtTenth_of_abs_gt (x y : ℝ) (h1 : 1/10 < |x - 1| ∨ 1/10 < |y|) (h2 : 1/10 < |x + 1| ∨ 1/10 < |y|) :
    HasTubeRadiusGtTenth x y := by
  unfold HasTubeRadiusGtTenth horizontalTubeRadius
  have n1 : 1/10 < ‖complexOfReIm x y - 1‖ := by
    rcases h1 with h | h
    · calc (1:ℝ)/10 < |x-1| := h
        _ = |(complexOfReIm x y - 1).re| := by simp
        _ ≤ ‖complexOfReIm x y - 1‖ := Complex.abs_re_le_norm _
    · calc (1:ℝ)/10 < |y| := h
        _ = |(complexOfReIm x y - 1).im| := by simp
        _ ≤ ‖complexOfReIm x y - 1‖ := Complex.abs_im_le_norm _
  have n2 : 1/10 < ‖complexOfReIm x y + 1‖ := by
    rcases h2 with h | h
    · calc (1:ℝ)/10 < |x+1| := h
        _ = |(complexOfReIm x y + 1).re| := by simp
        _ ≤ ‖complexOfReIm x y + 1‖ := Complex.abs_re_le_norm _
    · calc (1:ℝ)/10 < |y| := h
        _ = |(complexOfReIm x y + 1).im| := by simp
        _ ≤ ‖complexOfReIm x y + 1‖ := Complex.abs_im_le_norm _
  exact lt_min (by norm_num) (lt_min n1 n2)

theorem mem_pantsTube_of_hasTubeRadiusGtTenth {x y : ℝ} (h : HasTubeRadiusGtTenth x y) (θ : ℝ) :
    (complexOfReIm x y, Circle.exp θ, (1/10 : ℝ)) ∈ pantsTube horizontalTubeRadius := by
  refine ⟨?_, ?_, by norm_num, h⟩
  · intro e; change complexOfReIm x y = 1 at e; unfold HasTubeRadiusGtTenth horizontalTubeRadius at h; rw [e] at h; norm_num at h
  · intro e; change complexOfReIm x y = -1 at e; unfold HasTubeRadiusGtTenth horizontalTubeRadius at h; rw [e] at h; norm_num at h

def tubePoint (x y θ : ℝ) (h : HasTubeRadiusGtTenth x y) : ↥(pantsTube horizontalTubeRadius) := ⟨(complexOfReIm x y, Circle.exp θ, 1/10), mem_pantsTube_of_hasTubeRadiusGtTenth h θ⟩

theorem hasTubeRadiusGtTenth_left_of_forall_interpolate {x1 y1 x2 y2 : ℝ} (h : ∀ t : I, HasTubeRadiusGtTenth (interpolate x1 x2 t) (interpolate y1 y2 t)) : HasTubeRadiusGtTenth x1 y1 := by
  simpa using h 0
theorem hasTubeRadiusGtTenth_right_of_forall_interpolate {x1 y1 x2 y2 : ℝ} (h : ∀ t : I, HasTubeRadiusGtTenth (interpolate x1 x2 t) (interpolate y1 y2 t)) : HasTubeRadiusGtTenth x2 y2 := by
  simpa using h 1

def segmentPath (x1 y1 θ1 x2 y2 θ2 : ℝ) (h : ∀ t : I, HasTubeRadiusGtTenth (interpolate x1 x2 t) (interpolate y1 y2 t)) :
    Path (tubePoint x1 y1 θ1 (hasTubeRadiusGtTenth_left_of_forall_interpolate h)) (tubePoint x2 y2 θ2 (hasTubeRadiusGtTenth_right_of_forall_interpolate h)) where
  toFun t := tubePoint (interpolate x1 x2 t) (interpolate y1 y2 t) (interpolate θ1 θ2 t) (h t)
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h1 := continuous_interpolate x1 x2
    have h2 := continuous_interpolate y1 y2
    have h3 := continuous_interpolate θ1 θ2
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ continuous_const)
    · unfold complexOfReIm; fun_prop
    · exact Circle.exp.continuous.comp (h3.comp continuous_subtype_val)
  source' := by apply Subtype.ext; simp [tubePoint]
  target' := by apply Subtype.ext; simp [tubePoint]

@[simp] theorem segmentPath_apply (x1 y1 θ1 x2 y2 θ2 : ℝ) (h) (t : I) :
    (segmentPath x1 y1 θ1 x2 y2 θ2 h t).1 = (complexOfReIm (interpolate x1 x2 t) (interpolate y1 y2 t), Circle.exp (interpolate θ1 θ2 t), 1/10) := rfl

def faceMap (p : ℂ × Circle × ℝ) : ℂ × ℂ := ((p.1 + 1) / 2, -1 + (p.1 + 1) / 2 + p.2.2 * p.2.1)

theorem norm_radius_mul_angle_eq (p : ℂ × Circle × ℝ) (hr : 0 < p.2.2) : ‖(p.2.2 : ℂ) * (p.2.1 : ℂ)‖ = p.2.2 := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

theorem arrangementForm_zero_faceMap (p : ℂ × Circle × ℝ) : arrangementForm 0 (faceMap p) = (p.1 + 1) / 2 := by simp [arrangementForm, faceMap]
theorem arrangementForm_one_faceMap (p : ℂ × Circle × ℝ) : arrangementForm 1 (faceMap p) = p.1 + 1 + p.2.2 * p.2.1 := by simp [arrangementForm, faceMap]; ring
theorem arrangementForm_two_faceMap (p : ℂ × Circle × ℝ) : arrangementForm 2 (faceMap p) = p.2.2 * p.2.1 := by simp [arrangementForm, faceMap]; ring
theorem arrangementForm_three_faceMap (p : ℂ × Circle × ℝ) : arrangementForm 3 (faceMap p) = p.1 - 1 + p.2.2 * p.2.1 := by simp [arrangementForm, faceMap]; ring
theorem arrangementForm_four_faceMap (p : ℂ × Circle × ℝ) : arrangementForm 4 (faceMap p) = -2 + p.2.2 * p.2.1 := by simp [arrangementForm, faceMap]; ring

theorem faceMap_mem_arrangementComplement (p : ↥(pantsTube horizontalTubeRadius)) : faceMap p.1 ∈ arrangementComplement := by
  obtain ⟨⟨w, ϑ, r⟩, h1, h2, hr, hρ⟩ := p
  have hn := norm_radius_mul_angle_eq (w, ϑ, r) hr
  simp only at hn h1 h2 hr hρ
  have hρ1 : r < 1 := lt_of_lt_of_le hρ (min_le_left _ _)
  have hρ2 : r < ‖w - 1‖ := lt_of_lt_of_le hρ ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : r < ‖w + 1‖ := lt_of_lt_of_le hρ ((min_le_right _ _).trans (min_le_right _ _))
  intro i
  fin_cases i
  · change arrangementForm 0 (faceMap (w, ϑ, r)) ≠ 0; rw [arrangementForm_zero_faceMap]
    intro e
    have : w = -1 := by linear_combination 2 * e
    exact h2 this
  · change arrangementForm 1 (faceMap (w, ϑ, r)) ≠ 0; rw [arrangementForm_one_faceMap]
    intro e
    have : w + 1 = -((r : ℂ) * ϑ) := by linear_combination e
    rw [this, norm_neg, hn] at hρ3; exact lt_irrefl _ hρ3
  · change arrangementForm 2 (faceMap (w, ϑ, r)) ≠ 0; rw [arrangementForm_two_faceMap]
    intro e; simp only at e; rw [e, norm_zero] at hn; linarith
  · change arrangementForm 3 (faceMap (w, ϑ, r)) ≠ 0; rw [arrangementForm_three_faceMap]
    intro e
    have : w - 1 = -((r : ℂ) * ϑ) := by linear_combination e
    rw [this, norm_neg, hn] at hρ2; exact lt_irrefl _ hρ2
  · change arrangementForm 4 (faceMap (w, ϑ, r)) ≠ 0; rw [arrangementForm_four_faceMap]
    intro e
    have : (r : ℂ) * ϑ = 2 := by linear_combination e
    rw [this] at hn; norm_num at hn; linarith

def continuousFaceMap : C(↥(pantsTube horizontalTubeRadius), ↥arrangementComplement) where
  toFun p := ⟨faceMap p.1, faceMap_mem_arrangementComplement p⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold faceMap
    have hc : Continuous fun p : ↥(pantsTube horizontalTubeRadius) => p.1 := continuous_subtype_val
    have h1 : Continuous fun p : ↥(pantsTube horizontalTubeRadius) => p.1.1 := continuous_fst.comp hc
    have h2 : Continuous fun p : ↥(pantsTube horizontalTubeRadius) => ((p.1.2.1 : Circle) : ℂ) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp hc))
    have h3 : Continuous fun p : ↥(pantsTube horizontalTubeRadius) => ((p.1.2.2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_snd.comp (continuous_snd.comp hc))
    fun_prop

def formRealParts (x _y θ : ℝ) : Fin 5 → ℝ :=
  ![(x + 1) / 2, x + 1 + Real.cos θ / 10, Real.cos θ / 10, x - 1 + Real.cos θ / 10, -2 + Real.cos θ / 10]
def formImParts (_x y θ : ℝ) : Fin 5 → ℝ :=
  ![y / 2, y + Real.sin θ / 10, Real.sin θ / 10, y + Real.sin θ / 10, Real.sin θ / 10]

theorem arrangementForm_continuousFaceMap_tubePoint_re_im (x y θ : ℝ) (h : HasTubeRadiusGtTenth x y) (i : Fin 5) :
    (arrangementForm i (continuousFaceMap (tubePoint x y θ h)).1).re = formRealParts x y θ i ∧ (arrangementForm i (continuousFaceMap (tubePoint x y θ h)).1).im = formImParts x y θ i := by
  have hc : ((Circle.exp θ : Circle) : ℂ) = Complex.exp (θ * Complex.I) := Circle.coe_exp θ
  fin_cases i
  · change (arrangementForm 0 (faceMap (complexOfReIm x y, Circle.exp θ, 1/10))).re = _ ∧ (arrangementForm 0 (faceMap (complexOfReIm x y, Circle.exp θ, 1/10))).im = _
    rw [arrangementForm_zero_faceMap]; simp [formRealParts, formImParts]
  · change (arrangementForm 1 (faceMap (complexOfReIm x y, Circle.exp θ, 1/10))).re = _ ∧ (arrangementForm 1 (faceMap (complexOfReIm x y, Circle.exp θ, 1/10))).im = _
    rw [arrangementForm_one_faceMap]; simp [formRealParts, formImParts, hc, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; constructor <;> ring
  · change (arrangementForm 2 (faceMap (complexOfReIm x y, Circle.exp θ, 1/10))).re = _ ∧ (arrangementForm 2 (faceMap (complexOfReIm x y, Circle.exp θ, 1/10))).im = _
    rw [arrangementForm_two_faceMap]; simp [formRealParts, formImParts, hc, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; constructor <;> ring
  · change (arrangementForm 3 (faceMap (complexOfReIm x y, Circle.exp θ, 1/10))).re = _ ∧ (arrangementForm 3 (faceMap (complexOfReIm x y, Circle.exp θ, 1/10))).im = _
    rw [arrangementForm_three_faceMap]; simp [formRealParts, formImParts, hc, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; constructor <;> ring
  · change (arrangementForm 4 (faceMap (complexOfReIm x y, Circle.exp θ, 1/10))).re = _ ∧ (arrangementForm 4 (faceMap (complexOfReIm x y, Circle.exp θ, 1/10))).im = _
    rw [arrangementForm_four_faceMap]; simp [formRealParts, formImParts, hc, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; constructor <;> ring

end

end FaceOneFourTube
end FourManifoldQuotient
