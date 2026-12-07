import FourManifoldQuotient.CellHolonomy.StandardHolonomyJumps
import FourManifoldQuotient.CellHolonomy.WordNormalForm

open Set unitInterval

namespace FourManifoldQuotient
namespace TubePathHolonomy

def IsRegularBasePoint (w : ℂ) : Prop := w ≠ 1 ∧ w ≠ -1 ∧ ‖w‖ ≤ 9

theorem mem_pantsTube_of_isRegularBasePoint {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) {w : ℂ} (hw : IsRegularBasePoint w) (ϑ : Circle) :
    (w, ϑ, ε) ∈ pantsTube verticalTubeRadius := by
  refine ⟨hw.1, hw.2.1, hε0, ?_⟩
  show ε < 1 / (‖w‖ + 1)
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [hw.2.2, norm_nonneg w]

theorem zero_one_half_mem_pantsTube : ((0 : ℂ), (1 : Circle), (1 / 2 : ℝ)) ∈ pantsTube verticalTubeRadius := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num [verticalTubeRadius]

open Classical in
noncomputable def mk (ε : ℝ) (w : ℂ) (ϑ : Circle) : ↥(pantsTube verticalTubeRadius) :=
  if h : (w, ϑ, ε) ∈ pantsTube verticalTubeRadius then ⟨_, h⟩ else ⟨_, zero_one_half_mem_pantsTube⟩

theorem mk_val {ε : ℝ} {w : ℂ} {ϑ : Circle} (h : (w, ϑ, ε) ∈ pantsTube verticalTubeRadius) :
    (mk ε w ϑ).1 = (w, ϑ, ε) := by simp [mk, h]

noncomputable def tubePath {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) (c : C(I, ℂ)) (θ : C(I, ℝ))
    (hc : ∀ t, IsRegularBasePoint (c t)) :
    Path (mk ε (c 0) (Circle.exp (θ 0))) (mk ε (c 1) (Circle.exp (θ 1))) where
  toFun t := mk ε (c t) (Circle.exp (θ t))
  continuous_toFun := by
    have : (fun t => mk ε (c t) (Circle.exp (θ t))) =
        fun t => (⟨(c t, Circle.exp (θ t), ε), mem_pantsTube_of_isRegularBasePoint hε0 hε1 (hc t) _⟩ : ↥(pantsTube verticalTubeRadius)) :=
      funext fun t => Subtype.ext (mk_val (mem_pantsTube_of_isRegularBasePoint hε0 hε1 (hc t) _))
    rw [this]
    exact Continuous.subtype_mk (by fun_prop) _
  source' := rfl
  target' := rfl

theorem tubePath_val {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) (c : C(I, ℂ)) (θ : C(I, ℝ))
    (hc : ∀ t, IsRegularBasePoint (c t)) (t : I) :
    (tubePath hε0 hε1 c θ hc t).1 = (c t, Circle.exp (θ t), ε) :=
  mk_val (mem_pantsTube_of_isRegularBasePoint hε0 hε1 (hc t) _)

noncomputable def segmentPath (w₀ w₁ : ℂ) : C(I, ℂ) :=
  ⟨fun s => w₀ + ((s : ℝ) : ℂ) * (w₁ - w₀), by fun_prop⟩

@[simp] theorem segmentPath_zero (w₀ w₁ : ℂ) : segmentPath w₀ w₁ 0 = w₀ := by simp [segmentPath]
@[simp] theorem segmentPath_one (w₀ w₁ : ℂ) : segmentPath w₀ w₁ 1 = w₁ := by simp [segmentPath]
theorem segmentPath_re (w₀ w₁ : ℂ) (s : I) : (segmentPath w₀ w₁ s).re = w₀.re + s * (w₁.re - w₀.re) := by
  simp [segmentPath]
theorem segmentPath_im (w₀ w₁ : ℂ) (s : I) : (segmentPath w₀ w₁ s).im = w₀.im + s * (w₁.im - w₀.im) := by
  simp [segmentPath]

noncomputable def subThreeDivAddOneComp (c : C(I, ℂ)) (hc : ∀ t, c t ≠ -1) : C(I, ℂ) :=
  ⟨fun t => subThreeDivAddOne (c t), by
    unfold subThreeDivAddOne
    exact (c.continuous.sub continuous_const).div (c.continuous.add continuous_const)
      fun t h => hc t (eq_neg_of_add_eq_zero_left h)⟩

theorem subThreeDivAddOneComp_apply (c : C(I, ℂ)) (hc : ∀ t, c t ≠ -1) (t : I) : subThreeDivAddOneComp c hc t = subThreeDivAddOne (c t) := rfl

def IsAdmissibleBasePath (c : C(I, ℂ)) : Prop := ∀ t, c t ∈ midFaceBaseRegion ∧ IsRegularBasePoint (c t) ∧ IsRegularBasePoint (subThreeDivAddOne (c t))

theorem mem_midFaceBaseRegion_and_regular_of_norm {w : ℂ} (h1 : ‖w‖ ≤ 4) (h2 : 1 / 2 ≤ ‖w - 1‖) (h3 : 7 / 9 ≤ ‖w + 1‖) :
    w ∈ midFaceBaseRegion ∧ IsRegularBasePoint w ∧ IsRegularBasePoint (subThreeDivAddOne w) := by
  have hne1 : w ≠ 1 := by rintro rfl; norm_num at h2
  have hw1 : w + 1 ≠ 0 := by intro h; rw [h] at h3; norm_num at h3
  have hnem1 : w ≠ -1 := fun h => hw1 (by rw [h]; ring)
  refine ⟨⟨h1, h2, by linarith⟩, ⟨hne1, hnem1, by linarith⟩, ?_, ?_, ?_⟩
  · unfold subThreeDivAddOne
    rw [Ne, div_eq_one_iff_eq hw1]
    intro h
    have : (-3 : ℂ) = 1 := by linear_combination h
    norm_num at this
  · unfold subThreeDivAddOne
    rw [Ne, div_eq_iff hw1]
    intro h
    exact hne1 (by linear_combination h / 2)
  · unfold subThreeDivAddOne
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hw1)]
    have h3n : ‖(3 : ℂ)‖ = 3 := by simp
    have := norm_sub_le w 3
    linarith

theorem norm_le_of_re_mul_add_im_mul_le {z : ℂ} {r : ℝ} (_hr : 0 ≤ r) (h : z.re * z.re + z.im * z.im ≤ r * r) :
    ‖z‖ ≤ r := by
  have := Complex.sq_norm z
  rw [Complex.normSq_apply] at this
  nlinarith [norm_nonneg z]

theorem le_norm_of_le_re_mul_add_im_mul {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : r * r ≤ z.re * z.re + z.im * z.im) :
    r ≤ ‖z‖ := by
  have := Complex.sq_norm z
  rw [Complex.normSq_apply] at this
  nlinarith [norm_nonneg z]

theorem isAdmissibleBasePath_segmentPath_of_bounds {w₀ w₁ : ℂ} (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    (w₀.re + s * (w₁.re - w₀.re)) ^ 2 + (w₀.im + s * (w₁.im - w₀.im)) ^ 2 ≤ 16 ∧
    1 / 4 ≤ (w₀.re + s * (w₁.re - w₀.re) - 1) ^ 2 + (w₀.im + s * (w₁.im - w₀.im)) ^ 2 ∧
    49 / 81 ≤ (w₀.re + s * (w₁.re - w₀.re) + 1) ^ 2 + (w₀.im + s * (w₁.im - w₀.im)) ^ 2) :
    IsAdmissibleBasePath (segmentPath w₀ w₁) := by
  intro t
  obtain ⟨a, b, c⟩ := h t t.2.1 t.2.2
  apply mem_midFaceBaseRegion_and_regular_of_norm
  · apply norm_le_of_re_mul_add_im_mul_le (by norm_num)
    rw [segmentPath_re, segmentPath_im]; nlinarith
  · apply le_norm_of_le_re_mul_add_im_mul (by norm_num)
    rw [Complex.sub_re, Complex.sub_im, segmentPath_re, segmentPath_im]; simp only [Complex.one_re,
      Complex.one_im]; nlinarith
  · apply le_norm_of_le_re_mul_add_im_mul (by norm_num)
    rw [Complex.add_re, Complex.add_im, segmentPath_re, segmentPath_im]; simp only [Complex.one_re,
      Complex.one_im]; nlinarith

theorem im_subThreeDivAddOne (w : ℂ) : (subThreeDivAddOne w).im = 4 * w.im / Complex.normSq (w + 1) := by
  rw [subThreeDivAddOne, Complex.div_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem im_subThreeDivAddOne_nonneg {w : ℂ} (h : 0 ≤ w.im) : 0 ≤ (subThreeDivAddOne w).im := by
  rw [im_subThreeDivAddOne]; exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

theorem im_subThreeDivAddOne_nonpos {w : ℂ} (h : w.im ≤ 0) : (subThreeDivAddOne w).im ≤ 0 := by
  rw [im_subThreeDivAddOne]; exact div_nonpos_iff.mpr (Or.inr ⟨by linarith, Complex.normSq_nonneg _⟩)

theorem subThreeDivAddOne_zero : subThreeDivAddOne 0 = -3 := by norm_num [subThreeDivAddOne]
theorem subThreeDivAddOne_three : subThreeDivAddOne 3 = 0 := by norm_num [subThreeDivAddOne]
theorem subThreeDivAddOne_neg_three : subThreeDivAddOne (-3) = 3 := by norm_num [subThreeDivAddOne]
theorem im_subThreeDivAddOne_neg_two_mul_I_neg : (subThreeDivAddOne (-2 * Complex.I)).im < 0 := by
  rw [im_subThreeDivAddOne]; norm_num [Complex.normSq_apply]

variable {G : Type} [Group G]

theorem lowerIntervalCorrection_zero (α β : G) : lowerIntervalCorrection α β 0 = 1 := by simp [lowerIntervalCorrection]
theorem lowerIntervalCorrection_three (α β : G) : lowerIntervalCorrection α β 3 = β := by norm_num [lowerIntervalCorrection]
theorem lowerIntervalCorrection_neg_three (α β : G) : lowerIntervalCorrection α β (-3) = α⁻¹ := by norm_num [lowerIntervalCorrection]
theorem lowerIntervalCorrection_of_im_neg (α β : G) {w : ℂ} (h : w.im < 0) : lowerIntervalCorrection α β w = 1 := by simp [lowerIntervalCorrection, h]

noncomputable def zeroAngle : C(I, ℝ) := ContinuousMap.const I 0
noncomputable def fullTurnAngle : C(I, ℝ) := ⟨fun s => 2 * Real.pi * s, by fun_prop⟩

theorem angleTurns_zeroAngle : angleTurns zeroAngle = 0 := by simp [angleTurns, zeroAngle]
theorem angleTurns_fullTurnAngle : angleTurns fullTurnAngle = 1 := by
  have : 2 * Real.pi * ((1 : I) : ℝ) / (2 * Real.pi) = 1 := by
    field_simp [Real.pi_pos.ne']; simp
  simp only [angleTurns, fullTurnAngle, ContinuousMap.coe_mk, this]
  simp
theorem exp_zeroAngle (t : I) : Circle.exp (zeroAngle t) = 1 := by simp [zeroAngle]
theorem exp_fullTurnAngle_zero : Circle.exp (fullTurnAngle 0) = 1 := by simp [fullTurnAngle]
theorem exp_fullTurnAngle_one : Circle.exp (fullTurnAngle 1) = 1 := by
  apply Subtype.ext
  simp only [fullTurnAngle, ContinuousMap.coe_mk, Circle.coe_exp, Set.Icc.coe_one, mul_one, Circle.coe_one]
  push_cast
  exact Complex.exp_two_pi_mul_I

section
variable {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {α β μ : G} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)

theorem holonomy_tubePath_of_im_nonneg (P : IsPantsTable K α β μ) (c : C(I, ℂ)) (θ : C(I, ℝ)) (hc : ∀ t, IsRegularBasePoint (c t))
    (him : ∀ t, 0 ≤ (c t).im) : K.toFun (tubePath hε0 hε1 c θ hc) = μ ^ angleTurns θ :=
  P.holonomy_eq_of_upperHalfPlane _ θ (fun t => by rw [tubePath_val]) (fun t => by rw [tubePath_val]; exact him t)

theorem holonomy_tubePath_of_im_nonpos (P : IsPantsTable K α β μ) (c : C(I, ℂ)) (θ : C(I, ℝ)) (hc : ∀ t, IsRegularBasePoint (c t))
    (him : ∀ t, (c t).im ≤ 0) : K.toFun (tubePath hε0 hε1 c θ hc) =
      (lowerIntervalCorrection α β (c 0))⁻¹ * lowerIntervalCorrection α β (c 1) * μ ^ angleTurns θ := by
  rw [P.holonomy_eq_of_lowerHalfPlane _ θ (fun t => by rw [tubePath_val]) (fun t => by rw [tubePath_val]; exact him t)]
  rw [mk_val (mem_pantsTube_of_isRegularBasePoint hε0 hε1 (hc 0) _), mk_val (mem_pantsTube_of_isRegularBasePoint hε0 hε1 (hc 1) _)]

end

end TubePathHolonomy
end FourManifoldQuotient
