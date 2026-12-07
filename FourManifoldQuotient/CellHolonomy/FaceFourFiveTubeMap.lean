import FourManifoldQuotient.CellHolonomy.PantsTables
import FourManifoldQuotient.CellHolonomy.HolonomyBasic
import FourManifoldQuotient.CellHolonomy.WordNormalForm
import Mathlib

open Set unitInterval

namespace FourManifoldQuotient

namespace FaceFourFiveTube

noncomputable def tubeToComplementFun (p : ℂ × Circle × ℝ) : ℂ × ℂ := (p.2.1 / p.2.2, p.1 - p.2.1 / p.2.2)

theorem arrangementForm_tubeToComplementFun (p : ℂ × Circle × ℝ) :
    arrangementForm 0 (tubeToComplementFun p) = p.2.1 / p.2.2 ∧ arrangementForm 1 (tubeToComplementFun p) = p.1 + 1 ∧
    arrangementForm 2 (tubeToComplementFun p) = p.1 + 1 - 2 * (p.2.1 / p.2.2) ∧ arrangementForm 3 (tubeToComplementFun p) = p.1 - 1 ∧
    arrangementForm 4 (tubeToComplementFun p) = p.1 - 1 - 2 * (p.2.1 / p.2.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [arrangementForm, tubeToComplementFun] <;> ring

theorem tubeToComplementFun_mem_arrangementComplement {p : ℂ × Circle × ℝ} (hp : p ∈ pantsTube verticalTubeRadius) : tubeToComplementFun p ∈ arrangementComplement := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hn : ‖(p.2.1 : ℂ)‖ = 1 := Circle.norm_coe _
  have hr : p.2.2 * (‖p.1‖ + 1) < 1 := by
    unfold verticalTubeRadius at h4; rwa [lt_div_iff₀ (by positivity)] at h4
  have hx : ‖(p.2.1 : ℂ) / p.2.2‖ = 1 / p.2.2 := by
    rw [norm_div, hn, Complex.norm_real, Real.norm_of_nonneg h3.le]
  have key : ∀ c : ℂ, ‖c‖ ≤ ‖p.1‖ + 1 → c - 2 * ((p.2.1 : ℂ) / p.2.2) ≠ 0 := by
    intro c hc he
    have h5 : ‖c‖ = 2 * (1 / p.2.2) := by
      rw [sub_eq_zero.mp he, norm_mul, hx]; simp
    have h6 : p.2.2 * (2 * (1 / p.2.2)) = 2 := by field_simp
    have h7 := mul_le_mul_of_nonneg_left (h5 ▸ hc) h3.le
    linarith
  obtain ⟨e0, e1, e2, e3, e4⟩ := arrangementForm_tubeToComplementFun p
  intro i
  fin_cases i
  · show arrangementForm 0 (tubeToComplementFun p) ≠ 0
    rw [e0]; exact div_ne_zero (Circle.coe_ne_zero _) (Complex.ofReal_ne_zero.mpr h3.ne')
  · show arrangementForm 1 (tubeToComplementFun p) ≠ 0
    rw [e1]; intro h; exact h2 (by linear_combination h)
  · show arrangementForm 2 (tubeToComplementFun p) ≠ 0
    rw [e2]; exact key _ ((norm_add_le _ _).trans (by simp))
  · show arrangementForm 3 (tubeToComplementFun p) ≠ 0
    rw [e3]; exact sub_ne_zero.mpr h1
  · show arrangementForm 4 (tubeToComplementFun p) ≠ 0
    rw [e4]; exact key _ ((norm_sub_le _ _).trans (by simp))

noncomputable def tubeToComplement : C(↥(pantsTube verticalTubeRadius), ↥arrangementComplement) where
  toFun p := ⟨tubeToComplementFun p.1, tubeToComplementFun_mem_arrangementComplement p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hr : Continuous fun p : ↥(pantsTube verticalTubeRadius) => ((p.1.2.2 : ℝ) : ℂ) := by fun_prop
    have hc : Continuous fun p : ↥(pantsTube verticalTubeRadius) => ((p.1.2.1 : Circle) : ℂ) := by fun_prop
    have hw : Continuous fun p : ↥(pantsTube verticalTubeRadius) => p.1.1 := by fun_prop
    have hd : Continuous fun p : ↥(pantsTube verticalTubeRadius) => ((p.1.2.1 : ℂ) / (p.1.2.2 : ℂ)) :=
      hc.div hr (fun p => Complex.ofReal_ne_zero.mpr p.2.2.2.1.ne')
    exact hd.prodMk (hw.sub hd)

def MemTube (w : ℂ) (θ : ℝ) : Prop := (w, Circle.exp θ, (1/10 : ℝ)) ∈ pantsTube verticalTubeRadius

noncomputable def mk (w : ℂ) (θ : ℝ) (h : MemTube w θ) : ↥(pantsTube verticalTubeRadius) := ⟨(w, Circle.exp θ, 1/10), h⟩

theorem memTube_of_bounds {w : ℂ} (θ : ℝ) (h1 : w ≠ 1) (h2 : w ≠ -1) (a : -2 ≤ w.re) (b : w.re ≤ 2)
    (c : -1 ≤ w.im) (d : w.im ≤ 1) : MemTube w θ := by
  refine ⟨h1, h2, by norm_num, ?_⟩
  have hn : ‖w‖ ≤ 3 := (Complex.norm_le_abs_re_add_abs_im w).trans
    (by have := abs_le.mpr ⟨a, b⟩; have := abs_le.mpr ⟨c, d⟩; linarith)
  show (1/10 : ℝ) < 1 / (‖w‖ + 1)
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith

theorem ne_of_not_re_eq_and_im_eq {w c : ℂ} (h : w.re = c.re → w.im = c.im → False) : w ≠ c :=
  fun e => h (congrArg Complex.re e) (congrArg Complex.im e)

noncomputable def segmentPath (a b : ℂ) (θ : ℝ) (ha : MemTube a θ) (hb : MemTube b θ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → MemTube (a + t * (b - a)) θ) : Path (mk a θ ha) (mk b θ hb) where
  toFun t := mk (a + (t : ℝ) * (b - a)) θ (h t t.2.1 t.2.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  source' := by apply Subtype.ext; simp [mk]
  target' := by apply Subtype.ext; simp [mk]

noncomputable def anglePath (w : ℂ) (θ₀ θ₁ : ℝ) (hw : ∀ θ, MemTube w θ) :
    Path (mk w θ₀ (hw θ₀)) (mk w θ₁ (hw θ₁)) where
  toFun t := mk w (θ₀ + (t : ℝ) * (θ₁ - θ₀)) (hw _)
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  source' := by apply Subtype.ext; simp [mk]
  target' := by apply Subtype.ext; simp [mk]

theorem intCast_mul_mem_slitPlane (z : ℤ) (c : ℂ) (hz : z ≠ 0) (h : 0 < (z : ℝ) * c.re ∨ c.im ≠ 0) :
    (z : ℂ) * c ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    sub_zero, add_zero]
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (mul_ne_zero (by exact_mod_cast hz) h)

theorem circleExp_div_one_tenth_eq (θ : ℝ) : ((Circle.exp θ : ℂ) / ((1/10 : ℝ) : ℂ)) =
    ⟨10 * Real.cos θ, 10 * Real.sin θ⟩ := by
  apply Complex.ext <;> simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] <;> ring

theorem re_im_arrangementForm_tubeToComplementFun (w : ℂ) (θ : ℝ) :
    (arrangementForm 0 (tubeToComplementFun (w, Circle.exp θ, 1/10))).re = 10 * Real.cos θ ∧
    (arrangementForm 0 (tubeToComplementFun (w, Circle.exp θ, 1/10))).im = 10 * Real.sin θ ∧
    (arrangementForm 1 (tubeToComplementFun (w, Circle.exp θ, 1/10))).re = w.re + 1 ∧
    (arrangementForm 1 (tubeToComplementFun (w, Circle.exp θ, 1/10))).im = w.im ∧
    (arrangementForm 2 (tubeToComplementFun (w, Circle.exp θ, 1/10))).re = w.re + 1 - 2 * (10 * Real.cos θ) ∧
    (arrangementForm 2 (tubeToComplementFun (w, Circle.exp θ, 1/10))).im = w.im - 2 * (10 * Real.sin θ) ∧
    (arrangementForm 3 (tubeToComplementFun (w, Circle.exp θ, 1/10))).re = w.re - 1 ∧
    (arrangementForm 3 (tubeToComplementFun (w, Circle.exp θ, 1/10))).im = w.im ∧
    (arrangementForm 4 (tubeToComplementFun (w, Circle.exp θ, 1/10))).re = w.re - 1 - 2 * (10 * Real.cos θ) ∧
    (arrangementForm 4 (tubeToComplementFun (w, Circle.exp θ, 1/10))).im = w.im - 2 * (10 * Real.sin θ) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := arrangementForm_tubeToComplementFun (w, Circle.exp θ, 1/10)
  have hx := circleExp_div_one_tenth_eq θ
  simp only at e0 e1 e2 e3 e4
  rw [e0, e1, e2, e3, e4, hx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

theorem tubeToComplement_mk_mem_chamberSlitSet_of_signs (C : Fin 12) (z0 z1 z2 z3 z4 : ℤ) (hs : chamberSignVector C = ![z0, z1, z2, z3, z4])
    (hz : z0 ≠ 0 ∧ z1 ≠ 0 ∧ z2 ≠ 0 ∧ z3 ≠ 0 ∧ z4 ≠ 0)
    {w : ℂ} {θ : ℝ} (h : MemTube w θ)
    (h0 : 0 < (z0:ℝ) * (10 * Real.cos θ) ∨ 10 * Real.sin θ ≠ 0)
    (h1 : 0 < (z1:ℝ) * (w.re + 1) ∨ w.im ≠ 0)
    (h2 : 0 < (z2:ℝ) * (w.re + 1 - 2 * (10 * Real.cos θ)) ∨ w.im - 2 * (10 * Real.sin θ) ≠ 0)
    (h3 : 0 < (z3:ℝ) * (w.re - 1) ∨ w.im ≠ 0)
    (h4 : 0 < (z4:ℝ) * (w.re - 1 - 2 * (10 * Real.cos θ)) ∨ w.im - 2 * (10 * Real.sin θ) ≠ 0) :
    tubeToComplement (mk w θ h) ∈ chamberSlitSet C := by
  obtain ⟨r0, i0, r1, i1, r2, i2, r3, i3, r4, i4⟩ := re_im_arrangementForm_tubeToComplementFun w θ
  obtain ⟨hz0, hz1, hz2, hz3, hz4⟩ := hz
  intro i
  fin_cases i
  · rw [hs]
    show ((z0 : ℤ) : ℂ) * arrangementForm 0 (tubeToComplementFun (w, Circle.exp θ, 1/10)) ∈ Complex.slitPlane
    exact intCast_mul_mem_slitPlane _ _ hz0 (by rw [r0, i0]; exact h0)
  · rw [hs]
    show ((z1 : ℤ) : ℂ) * arrangementForm 1 (tubeToComplementFun (w, Circle.exp θ, 1/10)) ∈ Complex.slitPlane
    exact intCast_mul_mem_slitPlane _ _ hz1 (by rw [r1, i1]; exact h1)
  · rw [hs]
    show ((z2 : ℤ) : ℂ) * arrangementForm 2 (tubeToComplementFun (w, Circle.exp θ, 1/10)) ∈ Complex.slitPlane
    exact intCast_mul_mem_slitPlane _ _ hz2 (by rw [r2, i2]; exact h2)
  · rw [hs]
    show ((z3 : ℤ) : ℂ) * arrangementForm 3 (tubeToComplementFun (w, Circle.exp θ, 1/10)) ∈ Complex.slitPlane
    exact intCast_mul_mem_slitPlane _ _ hz3 (by rw [r3, i3]; exact h3)
  · rw [hs]
    show ((z4 : ℤ) : ℂ) * arrangementForm 4 (tubeToComplementFun (w, Circle.exp θ, 1/10)) ∈ Complex.slitPlane
    exact intCast_mul_mem_slitPlane _ _ hz4 (by rw [r4, i4]; exact h4)

theorem tubeToComplement_mk_mem_imaginaryDirectionTube_of_signs (D : Fin 6) (z0 z1 z2 z3 z4 : ℤ) (hs : imaginaryDirectionSign D = ![z0, z1, z2, z3, z4])
    {w : ℂ} {θ : ℝ} (h : MemTube w θ)
    (h0 : 0 < (z0:ℝ) * (10 * Real.sin θ)) (h1 : 0 < (z1:ℝ) * w.im)
    (h2 : 0 < (z2:ℝ) * (w.im - 2 * (10 * Real.sin θ))) (h3 : 0 < (z3:ℝ) * w.im)
    (h4 : 0 < (z4:ℝ) * (w.im - 2 * (10 * Real.sin θ))) :
    tubeToComplement (mk w θ h) ∈ imaginaryDirectionTube D := by
  obtain ⟨r0, i0, r1, i1, r2, i2, r3, i3, r4, i4⟩ := re_im_arrangementForm_tubeToComplementFun w θ
  intro i
  fin_cases i
  · rw [hs]
    show ((z0 : ℤ) : ℝ) * (arrangementForm 0 (tubeToComplementFun (w, Circle.exp θ, 1/10))).im > 0
    rw [i0]; exact h0
  · rw [hs]
    show ((z1 : ℤ) : ℝ) * (arrangementForm 1 (tubeToComplementFun (w, Circle.exp θ, 1/10))).im > 0
    rw [i1]; exact h1
  · rw [hs]
    show ((z2 : ℤ) : ℝ) * (arrangementForm 2 (tubeToComplementFun (w, Circle.exp θ, 1/10))).im > 0
    rw [i2]; exact h2
  · rw [hs]
    show ((z3 : ℤ) : ℝ) * (arrangementForm 3 (tubeToComplementFun (w, Circle.exp θ, 1/10))).im > 0
    rw [i3]; exact h3
  · rw [hs]
    show ((z4 : ℤ) : ℝ) * (arrangementForm 4 (tubeToComplementFun (w, Circle.exp θ, 1/10))).im > 0
    rw [i4]; exact h4

end FaceFourFiveTube

end FourManifoldQuotient
