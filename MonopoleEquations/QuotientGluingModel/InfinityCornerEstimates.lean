import MonopoleEquations.QuotientGluingModel.TubeAtlas

open Set Complex FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations.InfinityCornerTubeCharts

structure InfinityCornerEstimates (k : Parameters) : Prop where
  basicCutoffProperties : BasicCutoffProperties
  isOrderFourSymmetry : IsOrderFourSymmetry
  verticalTubeEqRescaledChart : VerticalTubeEqRescaledChart
  isSmall : k.IsSmall (1/100)
  verticalTube_bounds : ∀ p ∈ TubeFace.chartDomain .vertical, k.verticalTube p ∈ genericLocus ∧ ‖(k.verticalTube p).1‖ < 1/100 * k.cutoffRadius ^ 2 ∧
    rulingCoordinate (k.verticalTube p) = k.tubeShear (k.verticalTube p).1 p.2 ∧ ‖rulingCoordinate (deckInvolution (k.verticalTube p)) - 1‖ < 1/100 * k.cutoffRadius
  norm_tubeShear_sub_le : ∀ x f, ‖x‖ < k.cutoffRadius ^ 2 → ‖k.tubeShear x f - f‖ ≤ 2 * ‖x‖
  horizontalTubeChart_bounds : ∀ p ∈ horizontalTubeDomain k, horizontalTubeChart k p ∈ genericLocus ∧ horizontalZCoord k p ≠ 0 ∧ ‖horizontalZCoord k p‖ < 1/100 * k.cutoffRadius ^ 2 ∧
    ‖p.1 * horizontalCoefficient k p.2‖ < 1/100

variable {k : Parameters}

lemma cutoffRadius_pos (h : InfinityCornerEstimates k) : 0 < k.cutoffRadius := h.isSmall.1
lemma cutoffRadius_lt (h : InfinityCornerEstimates k) : k.cutoffRadius < 1/100 := h.isSmall.2.1
lemma hundredth_mul_cutoffRadius_sq_le (h : InfinityCornerEstimates k) : 1/100 * k.cutoffRadius ^ 2 ≤ 1/1000000 := by
  have := cutoffRadius_pos h; have := cutoffRadius_lt h; nlinarith
lemma hundredth_mul_cutoffRadius_sq_lt (h : InfinityCornerEstimates k) : 1/100 * k.cutoffRadius ^ 2 < k.cutoffRadius ^ 2 := by
  have := cutoffRadius_pos h; nlinarith

lemma norm_cutoffNearOne_le_one (h : InfinityCornerEstimates k) (w : ℂ) : ‖((k.cutoffNearOne w : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have := h.basicCutoffProperties.smoothCutoff_mem_unitInterval (normSq (w - 1) / k.cutoffRadius ^ 2)
  simp only [Parameters.cutoffNearOne]; constructor <;> linarith

lemma cutoffNearOne_eq_zero_of_le_norm_sub_one (h : InfinityCornerEstimates k) (w : ℂ) (hw : 1/10 ≤ ‖w - 1‖) : k.cutoffNearOne w = 0 :=
  h.basicCutoffProperties.cutoffNearOne_eq_zero k w (cutoffRadius_pos h) (by have := cutoffRadius_lt h; linarith)

lemma cutoffNearOne_eq_zero_of_two_le_norm (h : InfinityCornerEstimates k) (w : ℂ) (hw : 2 ≤ ‖w‖) : k.cutoffNearOne w = 0 := by
  apply cutoffNearOne_eq_zero_of_le_norm_sub_one h
  have := norm_sub_norm_le w 1
  simp at this; linarith

lemma cutoffNearOne_eq_zero_of_norm_le_half (h : InfinityCornerEstimates k) (w : ℂ) (hw : ‖w‖ ≤ 1/2) : k.cutoffNearOne w = 0 := by
  apply cutoffNearOne_eq_zero_of_le_norm_sub_one h
  have := norm_sub_norm_le 1 w
  rw [norm_sub_rev] at this; simp at this; linarith

lemma negInversionSymmetry_eq_of_mem (u : ComplexTwoSpace) (hu : u ∈ genericLocus) : negInversionSymmetry u = (-u.1⁻¹, u.1 * u.2 / (1 - u.2)) := by
  obtain ⟨h1, h2, h3, -⟩ := hu
  have h2' : u.2 - 1 ≠ 0 := sub_ne_zero.2 h2
  have h2'' : 1 - u.2 ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  have h3' : 1 - u.1 * u.2 ≠ 0 := sub_ne_zero.2 (Ne.symm h3)
  simp only [negInversionSymmetry, deckInvolution, inversionSymmetry, negationSymmetry, Prod.mk.injEq]
  refine ⟨by ring, ?_⟩
  have e : (1 + (-u.1)⁻¹) * (-u.1 * (u.2 / (1 - u.1 * u.2))) - 1 = (u.2 - 1) / (1 - u.1 * u.2) := by
    field_simp; ring
  rw [e]; field_simp; ring

lemma rulingCoordinate_negInversionSymmetry (u : ComplexTwoSpace) (hu : u ∈ genericLocus) : rulingCoordinate (negInversionSymmetry u) = 1 - u.2 := by
  have h2'' : 1 - u.2 ≠ 0 := sub_ne_zero.2 (Ne.symm hu.2.1)
  rw [negInversionSymmetry_eq_of_mem u hu]; simp only [rulingCoordinate]
  have h1 := hu.1
  rw [show 1 - -u.1⁻¹ * (u.1 * u.2 / (1 - u.2)) = (1 - u.2)⁻¹ by field_simp; ring, inv_inv]

lemma horizontalTubeChart_eq (k : Parameters) (p : ComplexTwoSpace) :
    horizontalTubeChart k p = (p.2 * (1 - k.cutoffNearOne p.2 * horizontalZCoord k p / 2), 2 / (2 - horizontalZCoord k p)) := rfl

lemma verticalTubeChart_fst (k : Parameters) (p : ComplexTwoSpace) : (verticalTubeChart k p).1 = p.1 := rfl

lemma norm_one_sub_two_div_two_sub_le (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖1 - 2 / (2 - z)‖ ≤ ‖z‖ := by
  have hn : 1 ≤ ‖2 - z‖ := by
    have := norm_sub_norm_le (2 : ℂ) z; simp at this; linarith
  have h0 : 2 - z ≠ 0 := by intro h; rw [h] at hn; simp at hn; linarith
  rw [show 1 - 2 / (2 - z) = -z / (2 - z) by field_simp; ring, norm_div, norm_neg]
  exact div_le_self (norm_nonneg _) hn

lemma transitionAtZero_one_sub_two_div_eq_neg (m : ℂ) (hm : ‖m‖ < 1/100) :
    transitionAtZero (1 - 2 / (2 - 4 * m / (2 + m))) = -m := by
  have h2p : 2 + m ≠ 0 := by
    intro h; have : m = -2 := by linear_combination h
    rw [this] at hm; norm_num at hm
  have h2m : 2 - m ≠ 0 := by
    intro h; have : m = 2 := by linear_combination -h
    rw [this] at hm; norm_num at hm
  rw [show 2 - 4 * m / (2 + m) = 2 * (2 - m) / (2 + m) by field_simp; ring]
  rw [show 1 - 2 / (2 * (2 - m) / (2 + m)) = -2 * m / (2 - m) by field_simp; ring]
  simp only [transitionAtZero]
  rw [show 2 - -2 * m / (2 - m) = 4 / (2 - m) by field_simp; ring]
  field_simp; ring

lemma eq_of_transitionAtZero_eq_neg (w m f : ℂ) (hw : w ≠ 0) (hm0 : m ≠ 0) (hm : ‖m‖ < 1/100) (hf : transitionAtZero f = -m) :
    f = -2 * m / (2 - m) ∧
    -2 * (2 * (1 - f)) / (-w⁻¹ * (4 * f)) =
      w * (2 / (2 - 4 * m / (2 + m))) / (1 - 2 / (2 - 4 * m / (2 + m))) := by
  have h2p : 2 + m ≠ 0 := by
    intro h; have : m = -2 := by linear_combination h
    rw [this] at hm; norm_num at hm
  have h2m : 2 - m ≠ 0 := by
    intro h; have : m = 2 := by linear_combination -h
    rw [this] at hm; norm_num at hm
  have hf2 : 2 - f ≠ 0 := by
    intro h; simp only [transitionAtZero, h, div_zero] at hf; exact hm0 (neg_eq_zero.1 hf.symm)
  have hf' : f = -2 * m / (2 - m) := by
    simp only [transitionAtZero] at hf
    field_simp at hf ⊢; linear_combination hf
  refine ⟨hf', ?_⟩
  rw [hf', show 2 - 4 * m / (2 + m) = 2 * (2 - m) / (2 + m) by field_simp; ring]
  have key : m * m⁻¹ = 1 := mul_inv_cancel₀ hm0
  field_simp
  linear_combination (4 + 2 * m) * key

end MonopoleEquations.InfinityCornerTubeCharts
