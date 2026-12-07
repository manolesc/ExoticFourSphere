import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open scoped Topology
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace VerticalTubeEstimates

theorem mem_genericLocus_and_rulingCoordinate_eq (x f e : ℂ) (hx : x ≠ 0) (hA : 4 * f + e ≠ 0) (hB : (4 : ℂ) - e ≠ 0)
    (h1 : 4 * (f - 1) + 2 * e - x * (4 * f + e) ≠ 0)
    (h2 : 4 * (f - 1) + 2 * e - x * (4 - e) ≠ 0) :
    ((x, -2 * (2 * (1 - f) - e) / (x * (4 * f + e))) : ComplexTwoSpace) ∈ genericLocus ∧
    rulingCoordinate ((x, -2 * (2 * (1 - f) - e) / (x * (4 * f + e))) : ComplexTwoSpace) = (4 * f + e) / (4 - e) ∧
    rulingCoordinate (deckInvolution ((x, -2 * (2 * (1 - f) - e) / (x * (4 * f + e))) : ComplexTwoSpace)) - 1 =
      x * (4 * (f - 1) + 2 * e) / (4 * (f - 1) + 2 * e - x * (4 * f + e)) := by
  set s : ℂ := -2 * (2 * (1 - f) - e) / (x * (4 * f + e)) with hs0
  have hxA : x * (4 * f + e) ≠ 0 := mul_ne_zero hx hA
  have hs : s = (4 * (f - 1) + 2 * e) / (x * (4 * f + e)) := by
    rw [hs0]; field_simp; ring
  clear_value s
  have hQ : s - 1 = (4 * (f - 1) + 2 * e - x * (4 * f + e)) / (x * (4 * f + e)) := by
    rw [hs]; field_simp
  have hP : (1 + x) * s - 1 = (4 * (f - 1) + 2 * e - x * (4 - e)) / (x * (4 * f + e)) := by
    rw [hs]; field_simp; ring
  have hR : 1 - x * s = (4 - e) / (4 * f + e) := by
    rw [hs]; field_simp; ring
  have hQ0 : s - 1 ≠ 0 := by rw [hQ]; exact div_ne_zero h1 hxA
  have hP0 : (1 + x) * s - 1 ≠ 0 := by rw [hP]; exact div_ne_zero h2 hxA
  have hR0 : 1 - x * s ≠ 0 := by rw [hR]; exact div_ne_zero hB hA
  refine ⟨⟨hx, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h; exact hQ0 (by simp only at h; rw [h]; ring)
  · intro h; exact hR0 (by simp only at h; rw [h]; ring)
  · intro h; exact hP0 (by simp only at h; rw [h]; ring)
  · simp only [rulingCoordinate]; rw [hR, inv_div]
  · simp only [rulingCoordinate, deckInvolution]
    have e1 : 1 - x * (s / ((1 + x) * s - 1)) = (s - 1) / ((1 + x) * s - 1) := by
      rw [eq_div_iff hP0, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hP0]; ring
    rw [e1, inv_div]
    have e2 : ((1 + x) * s - 1) / (s - 1) - 1 = x * s / (s - 1) := by
      field_simp; ring
    rw [e2, hQ, hs]
    field_simp

theorem norm_rulingCoordinate_deck_le_of_le_norm_sub_one (x f e : ℂ) (c : ℝ) (hc0 : 0 < c) (hc : c ≤ 1 / 4) (he : ‖e‖ ≤ 3 * ‖x‖)
    (hx : ‖x‖ ≤ c / 10) (hf : c ≤ ‖f - 1‖) :
    4 * (f - 1) + 2 * e - x * (4 * f + e) ≠ 0 ∧ 4 * (f - 1) + 2 * e - x * (4 - e) ≠ 0 ∧
    ‖x * (4 * (f - 1) + 2 * e) / (4 * (f - 1) + 2 * e - x * (4 * f + e))‖ ≤ 2 * ‖x‖ := by
  set D : ℂ := 4 * (f - 1) + 2 * e with hD0
  have t1 : 4 * ‖f - 1‖ ≤ ‖D‖ + 2 * ‖e‖ := by
    have h : (4 : ℂ) * (f - 1) = D - 2 * e := by rw [hD0]; ring
    calc 4 * ‖f - 1‖ = ‖(4 : ℂ) * (f - 1)‖ := by rw [norm_mul]; norm_num
      _ = ‖D - 2 * e‖ := by rw [h]
      _ ≤ ‖D‖ + ‖2 * e‖ := norm_sub_le _ _
      _ = ‖D‖ + 2 * ‖e‖ := by rw [norm_mul]; norm_num
  have t2 : ‖(4 : ℂ) - e‖ ≤ 4 + ‖e‖ := by
    calc ‖(4 : ℂ) - e‖ ≤ ‖(4 : ℂ)‖ + ‖e‖ := norm_sub_le _ _
      _ = 4 + ‖e‖ := by norm_num
  have t3 : ‖4 * f + e‖ ≤ ‖D‖ + (4 + ‖e‖) := by
    have h : 4 * f + e = D + (4 - e) := by rw [hD0]; ring
    rw [h]; exact (norm_add_le _ _).trans (by linarith)
  have hnorm_sub : ‖D‖ - ‖x‖ * ‖4 * f + e‖ ≤ ‖D - x * (4 * f + e)‖ := by
    rw [← norm_mul]; exact norm_sub_norm_le _ _
  have t5 : ‖D‖ - ‖x‖ * ‖4 - e‖ ≤ ‖D - x * (4 - e)‖ := by
    rw [← norm_mul]; exact norm_sub_norm_le _ _
  have m1 := mul_le_mul_of_nonneg_left t3 (norm_nonneg x)
  have m2 := mul_le_mul_of_nonneg_left t2 (norm_nonneg x)
  have m3 := mul_le_mul_of_nonneg_left he (norm_nonneg x)
  have m4 := mul_le_mul_of_nonneg_right hx (norm_nonneg D)
  have hX := norm_nonneg x
  have hD : 3 * c ≤ ‖D‖ := by linarith
  have k1 : ‖D‖ / 2 ≤ ‖D - x * (4 * f + e)‖ := by nlinarith
  have k2 : 0 < ‖D - x * (4 - e)‖ := by nlinarith
  have k1' : 0 < ‖D - x * (4 * f + e)‖ := by linarith
  refine ⟨norm_pos_iff.mp k1', norm_pos_iff.mp k2, ?_⟩
  rw [norm_div, norm_mul, div_le_iff₀ k1']
  nlinarith [mul_le_mul_of_nonneg_left k1 hX]

theorem norm_rulingCoordinate_deck_le_of_cutoff_eq_one (x f : ℂ) (η : ℝ) (hx : ‖x‖ ≤ 1 / 4) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 12)
    (hx2 : ‖x‖ ^ 2 ≤ η * ‖f - 1‖) (hf1 : ‖f - 1‖ ≤ 1 / 4) (hf : f ≠ 1) :
    4 * (f - 1) + 2 * (x * (1 + f)) - x * (4 * f + x * (1 + f)) ≠ 0 ∧
    4 * (f - 1) + 2 * (x * (1 + f)) - x * (4 - x * (1 + f)) ≠ 0 ∧
    ‖x * (4 * (f - 1) + 2 * (x * (1 + f))) /
      (4 * (f - 1) + 2 * (x * (1 + f)) - x * (4 * f + x * (1 + f)))‖ ≤ 2 * ‖x‖ + 3 * η := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by ring⟩
  have hgg : g + 1 - 1 = g := by ring
  rw [hgg] at hx2 hf1 ⊢
  have hG : 0 < ‖g‖ := norm_pos_iff.mpr (fun h => hf (by rw [h]; ring))
  have h2g : ‖2 + g‖ ≤ 3 := by
    calc ‖2 + g‖ ≤ ‖(2 : ℂ)‖ + ‖g‖ := norm_add_le _ _
      _ ≤ 3 := by norm_num; linarith
  set Y1 : ℂ := 4 * g + 2 * (x * (1 + (g + 1))) - x * (4 * (g + 1) + x * (1 + (g + 1)))
    with hY1
  set Y2 : ℂ := 4 * g + 2 * (x * (1 + (g + 1))) - x * (4 - x * (1 + (g + 1)))
    with hY2
  have hX := norm_nonneg x
  have q1 : ‖(4 : ℂ) * g‖ ≤ ‖Y1‖ + ‖2 * x * g‖ + ‖x ^ 2 * (2 + g)‖ := by
    have h : (4 : ℂ) * g = Y1 + 2 * x * g + x ^ 2 * (2 + g) := by rw [hY1]; ring
    rw [h]; exact norm_add₃_le
  have q2 : ‖(4 : ℂ) * g‖ ≤ ‖Y2‖ + ‖2 * x * g‖ + ‖x ^ 2 * (2 + g)‖ := by
    have h : (4 : ℂ) * g = Y2 - 2 * x * g - x ^ 2 * (2 + g) := by rw [hY2]; ring
    rw [h]; exact (norm_sub_le _ _).trans (by linarith [norm_sub_le Y2 (2 * x * g)])
  simp only [norm_mul, norm_pow] at q1 q2
  norm_num at q1 q2
  have p1 := mul_le_mul_of_nonneg_left h2g (pow_nonneg hX 2)
  have p2 := mul_le_mul_of_nonneg_right hx (norm_nonneg g)
  have p3 := mul_le_mul_of_nonneg_right hη (norm_nonneg g)
  have k1 : 2 * ‖g‖ ≤ ‖Y1‖ := by nlinarith
  have k2 : 2 * ‖g‖ ≤ ‖Y2‖ := by nlinarith
  have hY1p : 0 < ‖Y1‖ := by linarith
  refine ⟨norm_pos_iff.mp hY1p, norm_pos_iff.mp (by linarith), ?_⟩
  have hDn : ‖4 * g + 2 * (x * (1 + (g + 1)))‖ ≤ 4 * ‖g‖ + 6 * ‖x‖ := by
    have h : 4 * g + 2 * (x * (1 + (g + 1))) = 4 * g + 2 * x * (2 + g) := by ring
    rw [h]
    calc ‖4 * g + 2 * x * (2 + g)‖ ≤ ‖4 * g‖ + ‖2 * x * (2 + g)‖ := norm_add_le _ _
      _ = 4 * ‖g‖ + 2 * ‖x‖ * ‖2 + g‖ := by simp only [norm_mul]; norm_num
      _ ≤ 4 * ‖g‖ + 6 * ‖x‖ := by nlinarith
  rw [norm_div, norm_mul, div_le_iff₀ hY1p]
  have r1 := mul_le_mul_of_nonneg_left hDn hX
  have r2 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 2 * ‖x‖ + 3 * η)
  nlinarith

theorem norm_cutoff_mul_one_add_le (hB : BasicCutoffProperties) (k : Parameters) (hc : 0 < k.cutoffRadius) (hc4 : k.cutoffRadius ≤ 1 / 4) (x f : ℂ) :
    ‖(k.cutoffNearOne f : ℂ) * x * (1 + f)‖ ≤ 3 * ‖x‖ := by
  by_cases h : 3 / 2 * k.cutoffRadius ≤ ‖f - 1‖
  · rw [hB.cutoffNearOne_eq_zero k f hc h]; simp
  · push Not at h
    have hχ : |k.cutoffNearOne f| ≤ 1 := by
      have := hB.smoothCutoff_mem_unitInterval (normSq (f - 1) / k.cutoffRadius ^ 2)
      unfold Parameters.cutoffNearOne; rw [abs_le]; constructor <;> linarith
    have h1f : ‖1 + f‖ ≤ 3 := by
      have e : 1 + f = 2 + (f - 1) := by ring
      rw [e]
      calc ‖2 + (f - 1)‖ ≤ ‖(2 : ℂ)‖ + ‖f - 1‖ := norm_add_le _ _
        _ ≤ 3 := by norm_num; linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |k.cutoffNearOne f| * ‖x‖ * ‖1 + f‖ ≤ 1 * ‖x‖ * 3 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hχ (norm_nonneg x)) h1f (norm_nonneg _)
          positivity
      _ = 3 * ‖x‖ := by ring

theorem smallness_inequalities_of_lt (a b c δ X : ℝ) (ha : 0 < a) (hba : b ≤ a / 100) (hb1 : b ≤ 1 / 100) (hb : 0 < b)
    (hc : 0 < c) (hcb : c < b) (hδp : 0 < δ) (hδ : δ < b * c ^ 4) (_hX0 : 0 ≤ X) (hX : X < δ) :
    X < a * c ^ 2 ∧ X < c ^ 2 ∧ 2 * δ ^ 2 ≤ 1 / 12 ∧ X ≤ 1 / 4 ∧ X ≤ c / 10 ∧
      2 * X + 3 * (2 * δ ^ 2) < a * c ∧ 2 * X < a * c := by
  have hc1 : c ≤ 1 := by linarith
  have p2 : c ^ 2 ≤ c := by nlinarith
  have p4 : c ^ 4 ≤ c ^ 2 := by nlinarith [sq_nonneg c, pow_pos hc 2]
  have hc2p : 0 < c ^ 2 := by positivity
  have hbc : b * c ^ 4 ≤ a / 100 * c ^ 2 := mul_le_mul hba p4 (by positivity) (by positivity)
  have hbc' : b * c ^ 4 ≤ 1 / 100 * c ^ 2 := mul_le_mul hb1 p4 (by positivity) (by positivity)
  have hδ1 : δ < 1 / 100 := by nlinarith
  have hδc : δ < a / 100 * c := by nlinarith
  have hδ2 : δ ^ 2 ≤ δ / 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by linarith, by nlinarith, by nlinarith, by nlinarith⟩

end VerticalTubeEstimates

open VerticalTubeEstimates in
theorem verticalTubeLocation_holds [Fact BasicCutoffProperties] [Fact VerticalShearEstimates] : VerticalTubeLocation := by
  intro a ha
  have hB : BasicCutoffProperties := Fact.out
  have hV : VerticalShearEstimates := Fact.out
  set b : ℝ := min a 1 / 100 with hb0
  have hb : 0 < b := by positivity
  have hba : b ≤ a / 100 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hb1 : b ≤ 1 / 100 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  filter_upwards [hB.eventually_isSmall b hb, hV] with k hk hkV
  obtain ⟨hc, hcb, hT, hδ⟩ := hk
  rintro ⟨N, f⟩ ⟨hN0, hNL, hf0, hf1⟩
  simp only at hN0 hNL hf0 hf1
  have hf1' : f ≠ 1 := hf1
  have hc4 : k.cutoffRadius < 1 / 4 := by linarith
  have hc1 : k.cutoffRadius ≤ 1 := by linarith
  have hLpos := hB.interpolatedNorm_pos k f hc hc4 hf1'
  obtain ⟨hL2c, hLf⟩ := hB.interpolatedNorm_le k f hc hc4
  have hδe : Real.exp tubeRadialLength * Real.exp (-k.neckLength) = Real.exp (tubeRadialLength - k.neckLength) := by
    rw [← Real.exp_add]; ring_nf
  set δ : ℝ := Real.exp (tubeRadialLength - k.neckLength) with hδ0
  have hδp : 0 < δ := Real.exp_pos _
  set r : ℝ := Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm f) with hr0
  have hsq : 0 < Real.sqrt (k.interpolatedNorm f) := Real.sqrt_pos.mpr hLpos
  have hsq1 : Real.sqrt (k.interpolatedNorm f) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hr : 0 < r := mul_pos (Real.exp_pos _) hsq
  set x : ℂ := N * (r : ℂ) with hx0
  have hxn : ‖x‖ = ‖N‖ * r := by
    rw [hx0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hxδ : ‖x‖ < δ := by
    rw [hxn]
    calc ‖N‖ * r < Real.exp tubeRadialLength * r := mul_lt_mul_of_pos_right hNL hr
      _ = δ * Real.sqrt (k.interpolatedNorm f) := by rw [hr0, ← hδe]; ring
      _ ≤ δ := by nlinarith
  have hx2 : ‖x‖ ^ 2 ≤ δ ^ 2 * k.interpolatedNorm f := by
    rw [hxn]
    have hNL' : ‖N‖ ^ 2 ≤ Real.exp tubeRadialLength ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNL.le 2
    have e1 : (‖N‖ * r) ^ 2 = ‖N‖ ^ 2 * (Real.exp (-k.neckLength) ^ 2 * k.interpolatedNorm f) := by
      rw [hr0, mul_pow, mul_pow, Real.sq_sqrt hLpos.le]
    have e2 : δ ^ 2 * k.interpolatedNorm f = Real.exp tubeRadialLength ^ 2 * (Real.exp (-k.neckLength) ^ 2 * k.interpolatedNorm f) := by
      rw [← hδe]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hNL' (by positivity)
  obtain ⟨hxa, hxc2, hη, hx14, hx10, hfin1, hfin2⟩ :=
    smallness_inequalities_of_lt a b k.cutoffRadius δ ‖x‖ ha hba hb1 hb hc hcb hδp hδ (norm_nonneg x) hxδ
  obtain ⟨-, hVne⟩ := hkV
  obtain ⟨-, hBne, hAne⟩ := hVne x f hxc2
  have hx00 : x ≠ 0 := mul_ne_zero hN0 (by exact_mod_cast hr.ne')
  have key : 4 * (f - 1) + 2 * ((k.cutoffNearOne f : ℂ) * x * (1 + f)) -
        x * (4 * f + (k.cutoffNearOne f : ℂ) * x * (1 + f)) ≠ 0 ∧
      4 * (f - 1) + 2 * ((k.cutoffNearOne f : ℂ) * x * (1 + f)) - x * (4 - (k.cutoffNearOne f : ℂ) * x * (1 + f)) ≠ 0 ∧
      ‖x * (4 * (f - 1) + 2 * ((k.cutoffNearOne f : ℂ) * x * (1 + f))) /
        (4 * (f - 1) + 2 * ((k.cutoffNearOne f : ℂ) * x * (1 + f)) -
          x * (4 * f + (k.cutoffNearOne f : ℂ) * x * (1 + f)))‖ < a * k.cutoffRadius := by
    by_cases hfc : ‖f - 1‖ < k.cutoffRadius
    · have hχ : k.cutoffNearOne f = 1 := hB.cutoffNearOne_eq_one k f hc hfc.le
      have he1 : (k.cutoffNearOne f : ℂ) * x * (1 + f) = x * (1 + f) := by rw [hχ]; push_cast; ring
      rw [he1]
      have hx2' : ‖x‖ ^ 2 ≤ 2 * δ ^ 2 * ‖f - 1‖ := by
        have := mul_le_mul_of_nonneg_left hLf (sq_nonneg δ)
        calc ‖x‖ ^ 2 ≤ δ ^ 2 * k.interpolatedNorm f := hx2
          _ ≤ δ ^ 2 * (2 * ‖f - 1‖) := this
          _ = 2 * δ ^ 2 * ‖f - 1‖ := by ring
      obtain ⟨h1, h2, h3⟩ := norm_rulingCoordinate_deck_le_of_cutoff_eq_one x f (2 * δ ^ 2) hx14 (by positivity) hη hx2'
        (by linarith) hf1'
      exact ⟨h1, h2, h3.trans_lt hfin1⟩
    · push Not at hfc
      obtain ⟨h1, h2, h3⟩ := norm_rulingCoordinate_deck_le_of_le_norm_sub_one x f _ k.cutoffRadius hc hc4.le (norm_cutoff_mul_one_add_le hB k hc hc4.le x f)
        hx10 hfc
      exact ⟨h1, h2, h3.trans_lt hfin2⟩
  obtain ⟨A1, A2, A3⟩ := mem_genericLocus_and_rulingCoordinate_eq x f ((k.cutoffNearOne f : ℂ) * x * (1 + f)) hx00 (hAne hf0) hBne key.1 key.2.1
  have htub : k.verticalTube (N, f) = (x, -2 * (2 * (1 - f) - (k.cutoffNearOne f : ℂ) * x * (1 + f)) /
      (x * (4 * f + (k.cutoffNearOne f : ℂ) * x * (1 + f)))) := rfl
  rw [htub]
  refine ⟨A1, hxa, ?_, ?_⟩
  · rw [A2]; rfl
  · rw [A3]; exact key.2.2

instance instFactVerticalTubeLocation [Fact BasicCutoffProperties] [Fact VerticalShearEstimates] : Fact VerticalTubeLocation :=
  ⟨verticalTubeLocation_holds⟩

end FourManifoldQuotient
