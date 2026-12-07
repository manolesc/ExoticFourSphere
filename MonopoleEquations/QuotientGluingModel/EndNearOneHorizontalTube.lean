import MonopoleEquations.QuotientGluingModel.TubeAtlas
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HorizontalCoefficientBounds
open MonopoleEquations.BubbleGluing

lemma norm_cutoffOneSub_le (B : BasicCutoffProperties) (w : ℂ) : ‖cutoffOneSub w‖ ≤ 1 + ‖w‖ := by
  unfold cutoffOneSub
  have h1 := B.smoothCutoff_mem_unitInterval (16 / normSq w)
  have h2 := B.smoothCutoff_mem_unitInterval (16 * normSq w)
  calc _ ≤ ‖(((1 - smoothCutoff (16 / normSq w)) : ℝ) : ℂ)‖ + ‖(((1 - smoothCutoff (16 * normSq w)) : ℝ) : ℂ) * w‖ :=
        norm_sub_le _ _
    _ ≤ 1 + ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg w]

lemma norm_horizontalCoefficient_le (B : BasicCutoffProperties) (k : Parameters) (w : ℂ) : ‖horizontalCoefficient k w‖ ≤ 1 + 2 * ‖w‖ := by
  have hχ : 0 ≤ k.cutoffNearOne w ∧ k.cutoffNearOne w ≤ 1 := B.smoothCutoff_mem_unitInterval _
  have hp := norm_cutoffOneSub_le B w
  have h12 : ‖(1 : ℂ) - 2 * w‖ ≤ 1 + 2 * ‖w‖ := by
    calc _ ≤ ‖(1 : ℂ)‖ + ‖2 * w‖ := norm_sub_le _ _
      _ = 1 + 2 * ‖w‖ := by rw [norm_one, norm_mul, Complex.norm_ofNat]
  unfold horizontalCoefficient
  calc _ ≤ ‖(1 - (k.cutoffNearOne w : ℂ)) * cutoffOneSub w‖ + ‖(k.cutoffNearOne w : ℂ) * (1 - 2 * w)‖ := norm_add_le _ _
    _ = (1 - k.cutoffNearOne w) * ‖cutoffOneSub w‖ + k.cutoffNearOne w * ‖1 - 2 * w‖ := by
      rw [norm_mul, norm_mul, show (1 : ℂ) - (k.cutoffNearOne w : ℂ) = ((1 - k.cutoffNearOne w : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg hχ.1]
    _ ≤ _ := by nlinarith [norm_nonneg w, norm_nonneg (cutoffOneSub w)]

end MonopoleEquations.HorizontalCoefficientBounds

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.HorizontalCoefficientBounds

theorem endNearOneInHorizontalTube_holds [Fact BasicCutoffProperties] [Fact HorizontalShearInvertible] : EndNearOneInHorizontalTube := by
  have B : BasicCutoffProperties := Fact.out
  have S : HorizontalShearInvertible := Fact.out
  filter_upwards [B.eventually_isSmall 1 one_pos, S] with k hs ⟨g, hg⟩
  obtain ⟨hc, -, -, -⟩ := hs
  intro m hm0 hmd η hη
  refine ⟨min (min (1 / 4) (k.cutoffRadius ^ 2 / 4)) (min (η ^ 2 / 15) (m * η ^ 2 / 12)), by positivity, ?_⟩
  rintro ⟨x, s⟩ ⟨hx0, hs1, hxs, -⟩ hxη hxη' hsη
  simp only [lt_min_iff] at hsη
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsη
  dsimp only at hx0 hs1 hxs hxη hxη' h1 h2 h3 h4
  have hηi : η * η⁻¹ = 1 := mul_inv_cancel₀ hη.ne'
  have hη1 : η ≤ 1 := by nlinarith
  have hsn : 3 / 4 < ‖s‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - s)
    rw [sub_sub_cancel, norm_one, norm_sub_rev 1 s] at this; linarith
  have hs0 : s ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = 2 - 2 / s := ⟨_, rfl⟩
  have hze : z = 2 * (s - 1) / s := by rw [hz]; field_simp
  have hzl : ‖z‖ ≤ 3 * ‖s - 1‖ := by
    rw [hze, norm_div, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (s - 1)]
  have hz0 : z ≠ 0 := by
    rw [hze]; exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 hs1)) hs0
  have hzc : ‖z‖ < k.cutoffRadius ^ 2 := by linarith [(by positivity : (0 : ℝ) < k.cutoffRadius ^ 2)]
  obtain ⟨-, hgx, -, -⟩ := hg z x hzc
  obtain ⟨w, hw⟩ : ∃ w, w = g (z, x) := ⟨_, rfl⟩
  rw [← hw] at hgx
  replace hgx : w * (1 - (k.cutoffNearOne w : ℂ) * z / 2) = x := hgx
  have hχ : 0 ≤ k.cutoffNearOne w ∧ k.cutoffNearOne w ≤ 1 := B.smoothCutoff_mem_unitInterval _
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = 1 - (k.cutoffNearOne w : ℂ) * z / 2 := ⟨_, rfl⟩
  have hxa : x = w * a := by rw [ha, ← hgx]
  have ha1 : ‖a - 1‖ ≤ ‖z‖ / 2 := by
    rw [ha, show (1 : ℂ) - (k.cutoffNearOne w : ℂ) * z / 2 - 1 = -((k.cutoffNearOne w : ℂ) * z / 2) by ring, norm_neg,
      norm_div, norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg hχ.1]
    nlinarith [norm_nonneg z]
  have hal : 1 / 2 ≤ ‖a‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - a)
    rw [sub_sub_cancel, norm_one, norm_sub_rev 1 a] at this; linarith
  have hau : ‖a‖ ≤ 3 / 2 := by
    have := norm_add_le (a - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith
  have hxn : ‖x‖ = ‖w‖ * ‖a‖ := by rw [hxa, norm_mul]
  have hwl : η / 2 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  have hwu : ‖w‖ * η ≤ 2 := by nlinarith [norm_nonneg w]
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hw1 : w ≠ 1 := by
    intro h1
    have hc1 : k.cutoffNearOne 1 = 1 := B.cutoffNearOne_eq_one k 1 hc (by simp; positivity)
    rw [h1, hc1] at hgx
    apply hxs; rw [← hgx, hz]; push_cast; field_simp; ring
  have hBH := norm_horizontalCoefficient_le B k w
  have hzB : ‖z * horizontalCoefficient k w‖ < η := by
    rw [norm_mul]
    have e1 : ‖z‖ * ‖horizontalCoefficient k w‖ * η ≤ ‖z‖ * (η + 2 * (‖w‖ * η)) := by
      have := mul_le_mul_of_nonneg_left hBH (norm_nonneg z)
      nlinarith [norm_nonneg z]
    have e2 : ‖z‖ * (η + 2 * (‖w‖ * η)) ≤ 5 * ‖z‖ := by nlinarith [norm_nonneg z]
    nlinarith [norm_nonneg z, norm_nonneg (horizontalCoefficient k w)]
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = 4 * w + z * horizontalCoefficient k w := ⟨_, rfl⟩
  have hDn : η ≤ ‖D‖ := by
    have := norm_sub_le (4 * w + z * horizontalCoefficient k w) (z * horizontalCoefficient k w)
    rw [add_sub_cancel_right, norm_mul, Complex.norm_ofNat] at this
    rw [hD]; linarith
  have hD0 : D ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨ν, hν⟩ : ∃ ν : ℂ, ν = 2 * z / D := ⟨_, rfl⟩
  have hν0 : ν ≠ 0 := by rw [hν]; exact div_ne_zero (mul_ne_zero two_ne_zero hz0) hD0
  have h2ν : 2 - ν * horizontalCoefficient k w = 8 * w / D := by
    rw [hν, eq_div_iff hD0]; field_simp; rw [hD]; ring
  have hzH : horizontalZCoord k (ν, w) = z := by
    simp only [horizontalZCoord]
    rw [h2ν, hν]; field_simp; ring
  have htub : horizontalTubeChart k (ν, w) = (x, s) := by
    simp only [horizontalTubeChart, hzH]
    rw [hgx, hz]; congr 1; field_simp; ring
  have hνn : ‖ν‖ * η ≤ 2 * ‖z‖ := by
    have e : ‖ν‖ * ‖D‖ = 2 * ‖z‖ := by
      rw [hν, norm_div, norm_mul, Complex.norm_ofNat, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hD0)]
    nlinarith [norm_nonneg ν]
  have hM : max 1 ‖w‖ * η ≤ 2 := by
    rcases le_total 1 ‖w‖ with h | h
    · rw [max_eq_right h]; exact hwu
    · rw [max_eq_left h]; linarith
  have hrel : ‖ν‖ * max 1 ‖w‖ < m := by
    have e1 : (‖ν‖ * η) * (max 1 ‖w‖ * η) ≤ 2 * ‖z‖ * 2 :=
      mul_le_mul hνn hM (by positivity) (by positivity)
    have e2 : 4 * ‖z‖ < m * η ^ 2 := by linarith
    by_contra hcon; replace hcon := not_lt.1 hcon
    nlinarith [sq_nonneg η, mul_pos hη hη]
  exact ⟨(ν, w), ⟨hν0, hrel.trans hmd, hw0, hw1⟩, hrel, htub⟩

instance instFactEndNearOneInHorizontalTube [Fact BasicCutoffProperties] [Fact HorizontalShearInvertible] : Fact EndNearOneInHorizontalTube := ⟨endNearOneInHorizontalTube_holds⟩

end MonopoleEquations.BubbleGluing
