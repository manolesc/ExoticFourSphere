import FourManifoldQuotient.CellHolonomy.PantsTables
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Set unitInterval Complex

namespace FourManifoldQuotient

namespace FaceOneFiveTube

noncomputable def faceMap (p : ℂ × Circle × ℝ) : ℂ × ℂ :=
  (p.2.2 * p.2.1, 1 + p.2.2 * p.2.1 * p.1)

lemma faceMap_mem_arrangementComplement {p : ℂ × Circle × ℝ} (hp : p ∈ pantsTube verticalTubeRadius) : faceMap p ∈ arrangementComplement := by
  obtain ⟨h1, h2, hr, hρ⟩ := hp
  have hn : ‖(p.2.1 : ℂ)‖ = 1 := Circle.norm_coe _
  have hX : (p.2.2 : ℂ) * p.2.1 ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (by
    intro h; rw [h, norm_zero] at hn; norm_num at hn)
  have hw1 : p.1 + 1 ≠ 0 := fun h => h2 (by linear_combination h)
  have hw2 : p.1 - 1 ≠ 0 := fun h => h1 (by linear_combination h)
  have hρ' : p.2.2 * (‖p.1‖ + 1) < 1 := by
    unfold verticalTubeRadius at hρ; rwa [lt_div_iff₀ (by positivity)] at hρ
  have hsmall : ∀ z : ℂ, ‖z‖ ≤ ‖p.1‖ + 1 → (2 : ℂ) + p.2.2 * p.2.1 * z ≠ 0 := by
    intro z hz h
    have : ‖(p.2.2 : ℂ) * p.2.1 * z‖ = 2 := by
      rw [show (p.2.2 : ℂ) * p.2.1 * z = -2 by linear_combination h]; simp
    rw [norm_mul, norm_mul, hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at this
    nlinarith [norm_nonneg z]
  have n1 : ‖p.1 + 1‖ ≤ ‖p.1‖ + 1 := by simpa using norm_add_le p.1 1
  have n2 : ‖p.1 - 1‖ ≤ ‖p.1‖ + 1 := by simpa using norm_sub_le p.1 1
  intro i
  fin_cases i
  · show (p.2.2 : ℂ) * p.2.1 ≠ 0
    exact hX
  · show 1 + (p.2.2 : ℂ) * p.2.1 * p.1 + 1 + p.2.2 * p.2.1 ≠ 0
    intro h; apply hsmall (p.1 + 1) n1; linear_combination h
  · show 1 + (p.2.2 : ℂ) * p.2.1 * p.1 + 1 - p.2.2 * p.2.1 ≠ 0
    intro h; apply hsmall (p.1 - 1) n2; linear_combination h
  · show 1 + (p.2.2 : ℂ) * p.2.1 * p.1 - 1 + p.2.2 * p.2.1 ≠ 0
    intro h; apply mul_ne_zero hX hw1; linear_combination h
  · show 1 + (p.2.2 : ℂ) * p.2.1 * p.1 - 1 - p.2.2 * p.2.1 ≠ 0
    intro h; apply mul_ne_zero hX hw2; linear_combination h

noncomputable def continuousFaceMap : C(↥(pantsTube verticalTubeRadius), ↥arrangementComplement) where
  toFun p := ⟨faceMap p.1, faceMap_mem_arrangementComplement p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold faceMap
    fun_prop

noncomputable def complexOfReIm (u v : ℝ) : ℂ := u + v * Complex.I

@[simp] lemma complexOfReIm_re (u v : ℝ) : (complexOfReIm u v).re = u := by simp [complexOfReIm]
@[simp] lemma complexOfReIm_im (u v : ℝ) : (complexOfReIm u v).im = v := by simp [complexOfReIm]

lemma continuous_complexOfReIm : Continuous fun p : ℝ × ℝ => complexOfReIm p.1 p.2 := by unfold complexOfReIm; fun_prop

noncomputable def tubePoint (u v θ : ℝ) : ℂ × Circle × ℝ := (complexOfReIm u v, Circle.exp θ, 1 / 10)

lemma tubePoint_mem_pantsTube {u v θ : ℝ} (h1 : u ≠ 1 ∨ v ≠ 0) (h2 : u ≠ -1 ∨ v ≠ 0) (hu : |u| ≤ 2)
    (hv : |v| ≤ 1) : tubePoint u v θ ∈ pantsTube verticalTubeRadius := by
  refine ⟨?_, ?_, by norm_num [tubePoint], ?_⟩
  · intro h
    have hr := congrArg re h; have hi := congrArg im h
    simp [tubePoint] at hr hi
    rcases h1 with h1 | h1 <;> contradiction
  · intro h
    have hr := congrArg re h; have hi := congrArg im h
    simp [tubePoint] at hr hi
    rcases h2 with h2 | h2 <;> contradiction
  · show (1 : ℝ) / 10 < verticalTubeRadius (complexOfReIm u v)
    unfold verticalTubeRadius
    rw [lt_div_iff₀ (by positivity)]
    have := Complex.norm_le_abs_re_add_abs_im (complexOfReIm u v)
    simp only [complexOfReIm_re, complexOfReIm_im] at this
    linarith

lemma arrangementForm_faceMap_tubePoint_re (u v θ : ℝ) (i : Fin 5) : (arrangementForm i (faceMap (tubePoint u v θ))).re =
    ![Real.cos θ / 10, 2 + (Real.cos θ * (u + 1) - Real.sin θ * v) / 10,
      2 + (Real.cos θ * (u - 1) - Real.sin θ * v) / 10,
      (Real.cos θ * (u + 1) - Real.sin θ * v) / 10,
      (Real.cos θ * (u - 1) - Real.sin θ * v) / 10] i := by
  fin_cases i <;> simp [arrangementForm, faceMap, tubePoint, complexOfReIm] <;> ring

lemma arrangementForm_faceMap_tubePoint_im (u v θ : ℝ) (i : Fin 5) : (arrangementForm i (faceMap (tubePoint u v θ))).im =
    ![Real.sin θ / 10, (Real.cos θ * v + Real.sin θ * (u + 1)) / 10,
      (Real.cos θ * v + Real.sin θ * (u - 1)) / 10,
      (Real.cos θ * v + Real.sin θ * (u + 1)) / 10,
      (Real.cos θ * v + Real.sin θ * (u - 1)) / 10] i := by
  fin_cases i <;> simp [arrangementForm, faceMap, tubePoint, complexOfReIm] <;> ring

lemma chamberSignVector_eq_one_or_eq_neg_one (C : Fin 12) (i : Fin 5) : chamberSignVector C i = 1 ∨ chamberSignVector C i = -1 := by
  revert C i; decide

lemma mem_chamberSlitSet_of_sign_pos_or_im_ne_zero {C : Fin 12} {q : ↥arrangementComplement}
    (h : ∀ i, 0 < (chamberSignVector C i : ℝ) * (arrangementForm i q.1).re ∨ (arrangementForm i q.1).im ≠ 0) : q ∈ chamberSlitSet C := by
  intro i
  rw [mem_slitPlane_iff]
  have hi := h i
  rcases chamberSignVector_eq_one_or_eq_neg_one C i with hs | hs <;> rw [hs] at hi ⊢ <;> simpa using hi

lemma mem_imaginaryDirectionTube_of_sign_mul_im_pos {D : Fin 6} {q : ↥arrangementComplement} (h : ∀ i, 0 < (imaginaryDirectionSign D i : ℝ) * (arrangementForm i q.1).im) :
    q ∈ imaginaryDirectionTube D := h

end FaceOneFiveTube

end FourManifoldQuotient
