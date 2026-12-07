import MonopoleEquations.NeckMetricEstimates.ScaledCuspChartCoframe
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledChartComparisonBounds
open HolomorphicMapRealForm BubbleGluing

theorem norm_firstComplexCoord_le (y : RealFourSpace) : ‖firstComplexCoord y‖ ≤ ‖y‖ := by
  have := norm_sq_eq_norm_sq_complexCoords y
  by_contra h
  have h' := lt_of_not_ge h
  nlinarith [sq_nonneg ‖secondComplexCoord y‖, norm_nonneg (firstComplexCoord y), norm_nonneg y]

theorem norm_complexInrCLM (s : ℂ) : ‖complexInrCLM s‖ = ‖s‖ := by
  have := norm_sq_eq_norm_sq_complexCoords (complexInrCLM s)
  rw [firstComplexCoord_complexInrCLM, secondComplexCoord_complexInrCLM, norm_zero] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by rw [this]; ring)

theorem norm_secondComplexCoord_complexStructure (v : RealFourSpace) : ‖secondComplexCoord (complexStructure v)‖ = ‖secondComplexCoord v‖ := by
  rw [secondComplexCoord_complexStructure, norm_mul, Complex.norm_I, one_mul]

section
variable {E F : RealFourSpace →L[ℝ] RealFourSpace} {Dz : ℂ →L[ℝ] ℂ} {c ah ε Cη CB q0 : ℝ}

theorem abs_le_of_coframe_bounds (hE : E.IsInvertible) (hE1 : ∀ s, E (complexInlCLM s) = complexInlCLM s) (hE2 : ∀ w, secondComplexCoord (E w) = Dz (secondComplexCoord w))
    (hEn : ‖E‖ ≤ Cη) (hDz : ∀ u, ‖u‖ ≤ CB * ‖Dz u‖)
    (hF1 : ∀ s, F (complexInlCLM s) = complexInlCLM ((c : ℂ) * s)) (hF0 : ∀ y, |F y 0| ≤ ε * ah * ‖y‖)
    (hah : 0 < ah) (hq : q0 ≤ c / ah) (hq0 : 0 < q0) (hε : 0 ≤ ε) (hCη : 0 ≤ Cη) (u : RealFourSpace) :
    |(firstComplexCoord u).re| ≤ |F (E.inverse u) 0 / ah| / q0 + (ε * CB / q0 + Cη * CB) * ‖secondComplexCoord u‖ := by
  set w := E.inverse u with hw
  have hu : E w = u := hE.self_apply_inverse u
  have hdw : w = complexInlCLM (firstComplexCoord w) + complexInrCLM (secondComplexCoord w) := eq_complexInlCLM_add_complexInrCLM w
  have hu' : u = complexInlCLM (firstComplexCoord w) + E (complexInrCLM (secondComplexCoord w)) := by
    conv_lhs => rw [← hu, hdw]
    rw [map_add, hE1]
  have h1 : firstComplexCoord u = firstComplexCoord w + firstComplexCoord (E (complexInrCLM (secondComplexCoord w))) := by
    conv_lhs => rw [hu']
    rw [map_add, firstComplexCoord_complexInlCLM]
  have h2 : ‖secondComplexCoord w‖ ≤ CB * ‖secondComplexCoord u‖ := by rw [← hu, hE2]; exact hDz _
  have h3 : ‖firstComplexCoord (E (complexInrCLM (secondComplexCoord w)))‖ ≤ Cη * ‖secondComplexCoord w‖ :=
    (norm_firstComplexCoord_le _).trans ((E.le_opNorm _).trans (by rw [norm_complexInrCLM]; exact mul_le_mul_of_nonneg_right hEn (norm_nonneg _)))
  have h4 : F w 0 = c * (firstComplexCoord w).re + F (complexInrCLM (secondComplexCoord w)) 0 := by
    conv_lhs => rw [hdw]
    rw [map_add, hF1, PiLp.add_apply, complexInlCLM_apply_zero, Complex.re_ofReal_mul]
  have h5 := hF0 (complexInrCLM (secondComplexCoord w)); rw [norm_complexInrCLM] at h5
  have hc : 0 < c := by
    have : 0 < c / ah := hq0.trans_le hq
    exact (div_pos_iff_of_pos_right hah).1 this
  have hF : |c * (firstComplexCoord w).re| ≤ |F w 0| + ε * ah * ‖secondComplexCoord w‖ := by
    have e : c * (firstComplexCoord w).re = F w 0 - F (complexInrCLM (secondComplexCoord w)) 0 := by rw [h4]; ring
    rw [e]; exact (abs_sub _ _).trans (add_le_add le_rfl h5)
  have h6 : (c / ah) * |(firstComplexCoord w).re| ≤ |F w 0 / ah| + ε * ‖secondComplexCoord w‖ := by
    have e : (c / ah) * |(firstComplexCoord w).re| = |c * (firstComplexCoord w).re| / ah := by rw [abs_mul, abs_of_pos hc]; ring
    rw [e, div_le_iff₀ hah, abs_div, abs_of_pos hah]
    calc |c * (firstComplexCoord w).re| ≤ |F w 0| + ε * ah * ‖secondComplexCoord w‖ := hF
      _ = (|F w 0| / ah + ε * ‖secondComplexCoord w‖) * ah := by field_simp
  have h6' : |(firstComplexCoord w).re| ≤ (|F w 0 / ah| + ε * ‖secondComplexCoord w‖) / q0 := by
    rw [le_div_iff₀ hq0]
    calc |(firstComplexCoord w).re| * q0 = q0 * |(firstComplexCoord w).re| := by ring
      _ ≤ (c / ah) * |(firstComplexCoord w).re| := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
      _ ≤ _ := h6
  have h7 : |(firstComplexCoord u).re| ≤ |(firstComplexCoord w).re| + Cη * ‖secondComplexCoord w‖ := by
    rw [h1, Complex.add_re]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ((Complex.abs_re_le_norm _).trans h3))
  have hK : 0 ≤ ε / q0 + Cη := by positivity
  calc |(firstComplexCoord u).re| ≤ |F w 0 / ah| / q0 + (ε / q0 + Cη) * ‖secondComplexCoord w‖ := by
        refine h7.trans ?_
        have := add_le_add h6' (le_refl (Cη * ‖secondComplexCoord w‖))
        refine this.trans (le_of_eq ?_); ring
    _ ≤ |F w 0 / ah| / q0 + (ε / q0 + Cη) * (CB * ‖secondComplexCoord u‖) := by gcongr
    _ = _ := by ring

theorem sq_norm_le_of_coframe_bounds (hE : E.IsInvertible) (hE1 : ∀ s, E (complexInlCLM s) = complexInlCLM s) (hE2 : ∀ w, secondComplexCoord (E w) = Dz (secondComplexCoord w))
    (hEn : ‖E‖ ≤ Cη) (hDz : ∀ u, ‖u‖ ≤ CB * ‖Dz u‖)
    (hF1 : ∀ s, F (complexInlCLM s) = complexInlCLM ((c : ℂ) * s)) (hF0 : ∀ y, |F y 0| ≤ ε * ah * ‖y‖)
    (hah : 0 < ah) (hq : q0 ≤ c / ah) (hq0 : 0 < q0) (hε : 0 ≤ ε) (hCη : 0 ≤ Cη) (v : RealFourSpace) :
    ‖v‖ ^ 2 ≤ 2 / q0 ^ 2 * ((F (E.inverse v) 0 / ah) ^ 2 + (F (E.inverse (complexStructure v)) 0 / ah) ^ 2) +
      (4 * (ε * CB / q0 + Cη * CB) ^ 2 + 1) * ‖secondComplexCoord v‖ ^ 2 := by
  have ha := abs_le_of_coframe_bounds hE hE1 hE2 hEn hDz hF1 hF0 hah hq hq0 hε hCη v
  have hb := abs_le_of_coframe_bounds hE hE1 hE2 hEn hDz hF1 hF0 hah hq hq0 hε hCη (complexStructure v)
  rw [firstComplexCoord_complexStructure, norm_secondComplexCoord_complexStructure, Complex.I_mul_re, abs_neg] at hb
  set K := ε * CB / q0 + Cη * CB
  set t := ‖secondComplexCoord v‖
  set X := |F (E.inverse v) 0 / ah| / q0
  set Y := |F (E.inverse (complexStructure v)) 0 / ah| / q0
  have hX : X ^ 2 = (F (E.inverse v) 0 / ah) ^ 2 / q0 ^ 2 := by rw [div_pow, sq_abs]
  have hY : Y ^ 2 = (F (E.inverse (complexStructure v)) 0 / ah) ^ 2 / q0 ^ 2 := by rw [div_pow, sq_abs]
  have hre : (firstComplexCoord v).re ^ 2 ≤ 2 * X ^ 2 + 2 * (K * t) ^ 2 := by
    have h0 : (firstComplexCoord v).re ^ 2 ≤ (X + K * t) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    nlinarith [sq_nonneg (X - K * t)]
  have him : (firstComplexCoord v).im ^ 2 ≤ 2 * Y ^ 2 + 2 * (K * t) ^ 2 := by
    have h0 : (firstComplexCoord v).im ^ 2 ≤ (Y + K * t) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    nlinarith [sq_nonneg (Y - K * t)]
  have hn : ‖v‖ ^ 2 = (firstComplexCoord v).re ^ 2 + (firstComplexCoord v).im ^ 2 + t ^ 2 := by rw [norm_sq_eq_norm_sq_complexCoords, complex_norm_sq_eq_re_sq_add_im_sq]
  rw [hn]
  have e : 2 / q0 ^ 2 * ((F (E.inverse v) 0 / ah) ^ 2 + (F (E.inverse (complexStructure v)) 0 / ah) ^ 2) =
      2 * X ^ 2 + 2 * Y ^ 2 := by rw [hX, hY]; field_simp
  rw [e]; nlinarith

end

end ScaledChartComparisonBounds
end MonopoleEquations
