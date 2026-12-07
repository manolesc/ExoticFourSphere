import FourManifoldQuotient.CellHolonomy.PantsTables
import FourManifoldQuotient.CellHolonomy.HolonomyBasic

open Set unitInterval Complex

namespace FourManifoldQuotient

namespace FaceThreeFiveTube

theorem add_add_two_mul_ne_zero (w c x : ℂ) (r : ℝ) (hr : 0 < r) (hx : ‖x‖ = 1 / r) (hc : ‖c‖ ≤ 1)
    (hrw : r < 1 / (‖w‖ + 1)) : w + c + 2 * x ≠ 0 := by
  intro h
  rw [lt_div_iff₀ (by positivity)] at hrw
  have h1 : ‖w + c‖ = 2 / r := by
    rw [show w + c = -(2 * x) by linear_combination h, norm_neg, norm_mul, hx]
    norm_num; ring
  have h2 : ‖w + c‖ ≤ ‖w‖ + 1 := (norm_add_le _ _).trans (by linarith)
  have h3 : r * ‖w + c‖ ≤ r * (‖w‖ + 1) := mul_le_mul_of_nonneg_left h2 hr.le
  rw [h1, mul_div_cancel₀ _ hr.ne'] at h3
  linarith

theorem div_mem_arrangementComplement (p : ↥(pantsTube verticalTubeRadius)) :
    ((p.1.2.1 : ℂ) / (p.1.2.2 : ℂ), p.1.1 + (p.1.2.1 : ℂ) / (p.1.2.2 : ℂ)) ∈ arrangementComplement := by
  obtain ⟨⟨w, ϑ, r⟩, h1, h2, h3, h4⟩ := p
  have hx : ‖(ϑ : ℂ) / (r : ℂ)‖ = 1 / r := by
    rw [norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg h3.le]
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  intro i
  fin_cases i <;> simp only [arrangementForm, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · exact div_ne_zero (Circle.coe_ne_zero ϑ) hr
  · have := add_add_two_mul_ne_zero w 1 ((ϑ : ℂ) / (r : ℂ)) r h3 hx (by simp) h4
    contrapose! this; linear_combination this
  · intro h; apply h2; linear_combination h
  · have := add_add_two_mul_ne_zero w (-1) ((ϑ : ℂ) / (r : ℂ)) r h3 hx (by simp) h4
    contrapose! this; linear_combination this
  · intro h; apply h1; linear_combination h

noncomputable def tubeToComplement : C(↥(pantsTube verticalTubeRadius), ↥arrangementComplement) where
  toFun p := ⟨((p.1.2.1 : ℂ) / (p.1.2.2 : ℂ), p.1.1 + (p.1.2.1 : ℂ) / (p.1.2.2 : ℂ)), div_mem_arrangementComplement p⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hϑ : Continuous fun p : ↥(pantsTube verticalTubeRadius) => ((p.1.2.1 : Circle) : ℂ) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    have hr : Continuous fun p : ↥(pantsTube verticalTubeRadius) => ((p.1.2.2 : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    have hq : Continuous fun p : ↥(pantsTube verticalTubeRadius) => ((p.1.2.1 : ℂ) / (p.1.2.2 : ℂ)) :=
      hϑ.div hr (fun p => by simpa using p.2.2.2.1.ne')
    exact hq.prodMk ((continuous_fst.comp continuous_subtype_val).add hq)

noncomputable def ofReIm (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

@[simp] theorem ofReIm_re (a b : ℝ) : (ofReIm a b).re = a := by simp [ofReIm]
@[simp] theorem ofReIm_im (a b : ℝ) : (ofReIm a b).im = b := by simp [ofReIm]

def IsAdmissibleBase (w : ℂ) : Prop := w ≠ 1 ∧ w ≠ -1 ∧ ‖w‖ < 9

theorem isAdmissibleBase_ofReIm (a b : ℝ) (h : b ≠ 0 ∨ (a ≠ 1 ∧ a ≠ -1)) (ha : |a| ≤ 3) (hb : |b| ≤ 1) :
    IsAdmissibleBase (ofReIm a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e
    simp at e1 e2; rcases h with h | h
    · exact h e2
    · exact h.1 e1
  · intro e
    have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e
    simp at e1 e2; rcases h with h | h
    · exact h e2
    · exact h.2 e1
  · calc ‖ofReIm a b‖ ≤ |(ofReIm a b).re| + |(ofReIm a b).im| := norm_le_abs_re_add_abs_im _
      _ < 9 := by simp only [ofReIm_re, ofReIm_im]; linarith

noncomputable def tubePoint (w : ℂ) (θ : ℝ) (hw : IsAdmissibleBase w) : ↥(pantsTube verticalTubeRadius) :=
  ⟨(w, Circle.exp θ, 1 / 10), hw.1, hw.2.1, by norm_num, by
    unfold verticalTubeRadius; rw [one_div_lt_one_div (by norm_num) (by positivity)]; linarith [hw.2.2]⟩

theorem coe_tubeToComplement_tubePoint (w : ℂ) (θ : ℝ) (hw : IsAdmissibleBase w) :
    (tubeToComplement (tubePoint w θ hw)).1 = ((Circle.exp θ : ℂ) * 10, w + (Circle.exp θ : ℂ) * 10) := by
  simp only [tubeToComplement, tubePoint, ContinuousMap.coe_mk]
  ext <;> push_cast <;> ring

noncomputable def formRe (u c : ℝ) : Fin 5 → ℝ := ![10 * c, u + 1 + 20 * c, u + 1, u - 1 + 20 * c, u - 1]

noncomputable def formIm (v s : ℝ) : Fin 5 → ℝ := ![10 * s, v + 20 * s, v, v + 20 * s, v]

theorem arrangementForm_tubeToComplement_re_im (u v θ : ℝ) (hw : IsAdmissibleBase (ofReIm u v)) (i : Fin 5) :
    (arrangementForm i (tubeToComplement (tubePoint (ofReIm u v) θ hw)).1).re = formRe u (Real.cos θ) i ∧
    (arrangementForm i (tubeToComplement (tubePoint (ofReIm u v) θ hw)).1).im = formIm v (Real.sin θ) i := by
  rw [coe_tubeToComplement_tubePoint]
  fin_cases i <;> simp [arrangementForm, formRe, formIm] <;> first | (constructor <;> ring) | ring

theorem chamberSignVector_ne_zero (C : Fin 12) (i : Fin 5) : (chamberSignVector C i : ℝ) ≠ 0 := by
  have : chamberSignVector C i ≠ 0 := by revert C i; decide
  exact_mod_cast this

theorem tubeToComplement_mem_chamberSlitSet (C : Fin 12) (u v θ : ℝ) (hw : IsAdmissibleBase (ofReIm u v))
    (h : ∀ i, 0 < (chamberSignVector C i : ℝ) * formRe u (Real.cos θ) i ∨ formIm v (Real.sin θ) i ≠ 0) :
    tubeToComplement (tubePoint (ofReIm u v) θ hw) ∈ chamberSlitSet C := by
  intro i
  obtain ⟨h1, h2⟩ := arrangementForm_tubeToComplement_re_im u v θ hw i
  rw [Complex.mem_slitPlane_iff]
  rcases h i with h | h
  · left; simpa [h1] using h
  · right; simpa [h2, chamberSignVector_ne_zero C i] using h

theorem tubeToComplement_mem_imaginaryDirectionTube (D : Fin 6) (u v θ : ℝ) (hw : IsAdmissibleBase (ofReIm u v))
    (h : ∀ i, 0 < (imaginaryDirectionSign D i : ℝ) * formIm v (Real.sin θ) i) : tubeToComplement (tubePoint (ofReIm u v) θ hw) ∈ imaginaryDirectionTube D := by
  intro i
  rw [(arrangementForm_tubeToComplement_re_im u v θ hw i).2]
  exact h i

end FaceThreeFiveTube

end FourManifoldQuotient
