import MonopoleEquations.AreaEstimates.FaceOneThreeFieldNeckRescale
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FaceOneThreeField
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem exp_neg_half_le_inv_thousand (l : ℝ) (hl : 2000 ≤ l) : Real.exp (-(l / 2)) ≤ 1 / 1000 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num; linarith [thousand_le_exp_half l hl]

theorem localCoordAtOne_exp_zero : localCoordAtOne (exp 0) = 0 := by simp [localCoordAtOne]

theorem faceOneThreeField_twistCoordOfLog_modulusChange {P : LengthIndependentData} {g : GluingData} (hT : P.GluingHypotheses g) (par : P.PathParameterBounds g.depth) (hpun : PunctureEstimatesHold) (hpp : g.CutoffProfileProperties)
    (nk : NeckRescalingFamilyProperties) (y : ℂ) (hy : ‖y‖ < 1) :
    faceOneThreeField P (twistCoordOfLog P.baseModulus (P.modulusChange g.depth P.baseModulus y)) = faceOneThreeField P (twistCoordOfLog g.depth y) := by
  obtain ⟨hL, hl0, hlL, hl2000, hs1⟩ := depth_baseModulus_bounds hT par
  have hpp1 : ∀ w : ℂ, ‖w - 1‖ ≤ cutoffRadius → cutoffOneSubAtThreePoints w = -localCoordAtOne w := hpp.cutoffOneSub_eq_neg_localCoordAtOne
  by_cases hb : ‖localCoordAtOne (exp y)‖ ≤ Real.exp (-(2 * g.depth) + min g.depth P.baseModulus / 2)
  · rw [hT.standardHypotheses.modulusChangeSpec.twistCoordOfLog_map_of_deep g.depth P.baseModulus hL hl0 y hy hb]
  push Not at hb
  rw [min_eq_right hlL] at hb
  obtain ⟨hx1, -, hx3⟩ := modulusChange_eq_twoArtanhHalf_of_norm_lt_one hT par y hy
  set ζ := localCoordAtOne (exp y) with hζdef
  set x := P.modulusChange g.depth P.baseModulus y with hxdef
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at hb; linarith [Real.exp_pos (-(2 * g.depth) + P.baseModulus / 2)]
  set n := lineNeckRescale P.profile P.profileInv (2 * g.depth) (2 * P.baseModulus) (-logNorm ζ) with hn
  have hlgζ : -(2 * g.depth) + P.baseModulus / 2 < logNorm ζ := by
    unfold logNorm; exact (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hζ0)).2 hb
  have hn_lt : n < 3 * P.baseModulus / 2 := by
    have hm := lineNeckRescale_strictMono nk P hT.standardHypotheses.isAdmissible.isNeckCoordinate (2 * g.depth) (2 * P.baseModulus) (by linarith) (by linarith)
    have h1 : -logNorm ζ < 2 * g.depth - P.baseModulus / 2 := by linarith
    have h2 := hm h1
    have h3 := lineNeckRescale_eq_sub_add_of_le nk P hT.standardHypotheses.isAdmissible.isNeckCoordinate (2 * g.depth) (2 * P.baseModulus) (2 * g.depth - P.baseModulus / 2) (by linarith) (by linarith)
      (by rw [min_eq_right (by linarith)]; linarith)
    rw [h3] at h2
    linarith
  have hXx : Real.exp (-(3 * P.baseModulus / 2)) < ‖localCoordAtOne (exp x)‖ := by
    rw [hx3, norm_radialNeckRescale _ _ _ _ _ hζ0]; exact Real.exp_lt_exp.2 (by linarith)
  have hvL : ‖twistCoordOfLog g.depth y - 1‖ ≤ 1 / 500 := by
    unfold twistCoordOfLog; apply norm_twistCoordinate_sub_one_le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have : Real.exp (P.baseModulus / 2) ≤ Real.exp (2 * g.depth) * ‖ζ‖ := by
      calc Real.exp (P.baseModulus / 2) = Real.exp (2 * g.depth) * Real.exp (-(2 * g.depth) + P.baseModulus / 2) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ _ := by gcongr
    linarith [thousand_le_exp_half P.baseModulus hl2000]
  have hv0 : ‖twistCoordOfLog P.baseModulus x - 1‖ ≤ 1 / 500 := by
    unfold twistCoordOfLog; apply norm_twistCoordinate_sub_one_le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have : Real.exp (P.baseModulus / 2) ≤ Real.exp (2 * P.baseModulus) * ‖localCoordAtOne (exp x)‖ := by
      calc Real.exp (P.baseModulus / 2) = Real.exp (2 * P.baseModulus) * Real.exp (-(3 * P.baseModulus / 2)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ _ := by gcongr
    linarith [thousand_le_exp_half P.baseModulus hl2000]
  rw [faceOneThreeField_eq_unitVector_of_near_one P hs1 hpp1 _ hvL, faceOneThreeField_eq_unitVector_of_near_one P hs1 hpp1 _ hv0]
  have pL := hpun g.depth hL
  have p0 := hpun P.baseModulus hl0
  have hy0 : y ≠ 0 := by intro h; apply hζ0; rw [hζdef, h, localCoordAtOne_exp_zero]
  have hyp : y ≠ -puncturePos g.depth := by
    intro h
    have h2 : ‖ζ‖ = Real.exp (-(2 * g.depth)) / 2 := by
      rw [hζdef, h, pL.localCoordAtOne_exp_puncturePos.2, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2] at hb
    have : Real.exp (-(2 * g.depth)) < Real.exp (-(2 * g.depth) + P.baseModulus / 2) := Real.exp_lt_exp.2 (by linarith)
    linarith [Real.exp_pos (-(2 * g.depth))]
  have hx0 : x ≠ 0 := by
    intro h; rw [h, localCoordAtOne_exp_zero, norm_zero] at hXx; linarith [Real.exp_pos (-(3 * P.baseModulus / 2))]
  have hxp : x ≠ -puncturePos P.baseModulus := by
    intro h
    rw [h, p0.localCoordAtOne_exp_puncturePos.2, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hXx
    have : Real.exp (-(2 * P.baseModulus)) < Real.exp (-(3 * P.baseModulus / 2)) := Real.exp_lt_exp.2 (by linarith)
    linarith [Real.exp_pos (-(2 * P.baseModulus))]
  have haL := (pL.analyticAt_twistCoordOfLog y (by linarith) hyp).2.2.2.2 hy0
  have ha0 := (p0.analyticAt_twistCoordOfLog x (by linarith) hxp).2.2.2.2 hx0
  rw [hx3] at ha0
  unfold radialNeckMap at ha0
  rw [← hn] at ha0
  set ρ := Real.exp (-logNorm ζ - n) with hρ
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have heL : ((Real.exp (-(2 * g.depth)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have key : localCoordAtOne (twistCoordOfLog P.baseModulus x) = localCoordAtOne (twistCoordOfLog g.depth y) *
      ((Real.exp (-(2 * P.baseModulus)) / (Real.exp (-(2 * g.depth)) * ρ) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ (mul_ne_zero hζ0 hρ0)
    rw [ha0]
    have haL' : localCoordAtOne (twistCoordOfLog g.depth y) * ζ = -((Real.exp (-(2 * g.depth)) : ℝ) : ℂ) := haL
    rw [Complex.ofReal_div, Complex.ofReal_mul]
    set E0 : ℂ := ((Real.exp (-(2 * P.baseModulus)) : ℝ) : ℂ)
    set EL : ℂ := ((Real.exp (-(2 * g.depth)) : ℝ) : ℂ)
    calc -E0 = (-EL) * E0 / EL := by field_simp
      _ = (localCoordAtOne (twistCoordOfLog g.depth y) * ζ) * E0 / EL := by rw [haL']
      _ = _ := by field_simp
  rw [key, unitVector_mul_ofReal_of_pos _ _ (by positivity)]

theorem norm_modulusChange_lt_of_depth_lt {P : LengthIndependentData} {g : GluingData} (hT : P.GluingHypotheses g) (par : P.PathParameterBounds g.depth) (nk : NeckRescalingFamilyProperties) (ath' : TwoArtanhHalfProperties)
    (y : ℂ) (hy : ‖y‖ < 1) (hd : g.depth / 2 < -logNorm (localCoordAtOne (exp y)) ∨ y = 0) :
    ‖P.modulusChange g.depth P.baseModulus y‖ < 1 / 400 := by
  obtain ⟨hL, hl0, hlL, hl2000, hs1⟩ := depth_baseModulus_bounds hT par
  rcases hd with hd | rfl
  · obtain ⟨-, hx2, -⟩ := modulusChange_eq_twoArtanhHalf_of_norm_lt_one hT par y hy
    set ζ := localCoordAtOne (exp y) with hζdef
    have hζ0 : ζ ≠ 0 := by intro h; rw [h] at hd; simp [logNorm] at hd; linarith
    have hm := lineNeckRescale_strictMono nk P hT.standardHypotheses.isAdmissible.isNeckCoordinate (2 * g.depth) (2 * P.baseModulus) (by linarith) (by linarith)
    have h1 : P.baseModulus / 2 < -logNorm ζ := by linarith
    have h2 := hm h1
    have h3 := lineNeckRescale_eq_self_of_le nk P hT.standardHypotheses.isAdmissible.isNeckCoordinate (2 * g.depth) (2 * P.baseModulus) (P.baseModulus / 2) (by linarith) (by linarith)
      (by rw [min_eq_right (by linarith)]; linarith)
    rw [h3] at h2
    have hr : ‖radialNeckMap P.profile P.profileInv g.depth P.baseModulus ζ‖ < 1 / 1000 := by
      rw [norm_radialNeckRescale _ _ _ _ _ hζ0]
      have : Real.exp (-lineNeckRescale P.profile P.profileInv (2 * g.depth) (2 * P.baseModulus) (-logNorm ζ)) < Real.exp (-(P.baseModulus / 2)) :=
        Real.exp_lt_exp.2 (by linarith)
      linarith [exp_neg_half_le_inv_thousand P.baseModulus hl2000]
    rw [hx2]
    have := (ath'.norm_twoArtanhHalf_bounds _ (by linarith)).2
    linarith
  · have := (hT.standardHypotheses.modulusChangeSpec.map_neg_conj_and_neg g.depth P.baseModulus hL hl0 0).2
    rw [neg_zero] at this
    have h0 : P.modulusChange g.depth P.baseModulus 0 = 0 := by linear_combination this / 2
    rw [h0, norm_zero]; norm_num

end MonopoleEquations.FaceOneThreeField
