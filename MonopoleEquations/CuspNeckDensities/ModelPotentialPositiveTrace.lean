import MonopoleEquations.CuspNeckDensities.CuspDensityPositiveTrace
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityMaxSubsolution
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.DensityPositivity
open MonopoleEquations.LatticeNeckDensityPositivity

variable {P : LengthIndependentData}

lemma deriv_smoothing_of_one_lt_abs (h : EndRegionHypotheses P) {r : ℝ} (hr : 1 < |r|) : deriv P.smoothing r ^ 2 = 1 ∧ deriv (deriv P.smoothing) r = 0 := by
  rcases lt_or_gt_of_ne (show r ≠ 0 by rintro rfl; norm_num at hr) with hn | hp
  · rw [abs_of_neg hn] at hr
    have hev : P.smoothing =ᶠ[𝓝 r] fun x => -x := by
      filter_upwards [gt_mem_nhds (show r < -1 by linarith)] with x hx
      rw [h.standardHypotheses.isAdmissible.isSmoothAbs.eq_abs_of_one_le_abs x (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]
    have hd : deriv P.smoothing =ᶠ[𝓝 r] fun _ => (-1 : ℝ) := by
      filter_upwards [hev.deriv] with x hx
      rw [hx]; simp
    refine ⟨by rw [hd.eq_of_nhds]; norm_num, ?_⟩
    rw [hd.deriv.eq_of_nhds]; simp
  · rw [abs_of_pos hp] at hr
    have hev : P.smoothing =ᶠ[𝓝 r] fun x => x := by
      filter_upwards [lt_mem_nhds (show 1 < r by linarith)] with x hx
      rw [h.standardHypotheses.isAdmissible.isSmoothAbs.eq_abs_of_one_le_abs x (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)]
    have hd : deriv P.smoothing =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
      filter_upwards [hev.deriv] with x hx
      rw [hx]; simp
    refine ⟨by rw [hd.eq_of_nhds]; norm_num, ?_⟩
    rw [hd.deriv.eq_of_nhds]; simp

lemma traceSecondDeriv_twoLogCosecantProfile_comp_smoothing (h : EndRegionHypotheses P) {τ' : ℝ} (h0 : 0 ≤ τ') (h1 : τ' ≤ (P.collarLength P.baseBound)⁻¹) {Y : ℂ} (hY : Y ∈ P.thickStrip 4) :
    IsSmoothNear (fun y : ℂ => twoLogCosecantProfile τ' (P.smoothing (y.re - P.halfBaseModulus / 2) + P.sliceParam)) Y ∧
    traceSecondDeriv (fun y : ℂ => twoLogCosecantProfile τ' (P.smoothing (y.re - P.halfBaseModulus / 2) + P.sliceParam)) Y =
      deriv (twoLogCosecantProfile τ') (P.smoothing (Y.re - P.halfBaseModulus / 2) + P.sliceParam) * deriv (deriv P.smoothing) (Y.re - P.halfBaseModulus / 2) +
      deriv (deriv (twoLogCosecantProfile τ')) (P.smoothing (Y.re - P.halfBaseModulus / 2) + P.sliceParam) * deriv P.smoothing (Y.re - P.halfBaseModulus / 2) ^ 2 := by
  obtain ⟨hss, ha1, ha2, hAB⟩ := smoothing_add_sliceParam_mem_bounds h hY
  set a := P.smoothing (Y.re - P.halfBaseModulus / 2) + P.sliceParam
  have hLL : 0 < twoLogCosecantArgBound P := by linarith
  have hABp : 0 < P.collarLength P.baseBound := by linarith
  have hτa : τ' * a ≤ 1 / 5 := by
    have : τ' * a ≤ (P.collarLength P.baseBound)⁻¹ * twoLogCosecantArgBound P := mul_le_mul h1 ha2 (by linarith) (inv_nonneg.2 hABp.le)
    have e : (P.collarLength P.baseBound)⁻¹ * twoLogCosecantArgBound P ≤ 1 / 5 := by
      rw [inv_mul_le_iff₀ hABp]; linarith
    linarith
  set Gf : ℝ → ℝ := fun s => P.smoothing (s - P.halfBaseModulus / 2) + P.sliceParam
  have hGf : ContDiff ℝ ∞ Gf := (h.standardHypotheses.isAdmissible.isSmoothAbs.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  have hre : IsSmoothNear (fun y : ℂ => y.re) Y := Eventually.of_forall fun y => reCLM.contDiff.contDiffAt
  have hGs : IsSmoothNear Gf Y.re := Eventually.of_forall fun y => hGf.contDiffAt
  have hu : IsSmoothNear (fun y : ℂ => Gf y.re) Y := SmoothAt.comp hGs hre
  have hmem : (τ', a) ∈ {q : ℝ × ℝ | 0 < q.2 ∧ |q.1 * q.2| < 1} := by
    refine ⟨by linarith, ?_⟩
    rw [abs_of_nonneg (mul_nonneg h0 (by linarith))]; linarith
  have hl0 := isSmoothNear_of_contDiffOn isOpen_pos_abs_mul_lt_one h.twoLogCosecantProfileProperties.contDiffOn hmem
  have hl : IsSmoothNear (twoLogCosecantProfile τ') a :=
    SmoothAt.comp (u := fun s : ℝ => (τ', s)) hl0 (Eventually.of_forall fun _ => by fun_prop)
  have hcomp := h.traceSecondDerivRules.traceSecondDeriv_comp hu hl
  have hd1 : deriv Gf = fun s => deriv P.smoothing (s - P.halfBaseModulus / 2) := by
    funext s; simp only [Gf, deriv_add_const, deriv_comp_sub_const]
  have hd2 : deriv (deriv Gf) = fun s => deriv (deriv P.smoothing) (s - P.halfBaseModulus / 2) := by
    rw [hd1]; funext s; exact deriv_comp_sub_const _ _ _
  have hlapu : traceSecondDeriv (fun y : ℂ => Gf y.re) Y = deriv (deriv P.smoothing) (Y.re - P.halfBaseModulus / 2) := by
    rw [traceSecondDeriv_comp_re h.traceSecondDerivRules hGf Y, hd2]
  have hgru : gradNormSq (fun y : ℂ => Gf y.re) Y = deriv P.smoothing (Y.re - P.halfBaseModulus / 2) ^ 2 := by
    rw [(h.traceSecondDerivRules.traceSecondDeriv_comp hre hGs).2, (h.traceSecondDerivRules.traceSecondDeriv_re Y).2, hd1]; ring
  refine ⟨SmoothAt.comp hl hu, ?_⟩
  rw [show (fun y : ℂ => twoLogCosecantProfile τ' (P.smoothing (y.re - P.halfBaseModulus / 2) + P.sliceParam)) = fun y => twoLogCosecantProfile τ' (Gf y.re) from rfl,
    hcomp.1, hlapu, hgru]

lemma traceSecondDeriv_latticeSumInCoord_nonneg (h : EndRegionHypotheses P) {Y : ℂ} (hY : Y ∈ thickOffPunctures P) : 0 ≤ traceSecondDeriv (latticeSumInCoord P) Y ∧
    (|Y.re - P.halfBaseModulus / 2| ≤ 1 → ∀ c0 : ℝ, (∀ z : ℂ, P.baseModulus / 8 ≤ ‖z‖ → ‖z‖ ≤ P.baseModulus / 2 + 8 →
      c0 ≤ traceSecondDeriv (logPoleBump P.transition P.bumpRadius) z) → c0 ≤ traceSecondDeriv (latticeSumInCoord P) Y) := by
  have hX := mem_latticeBumpSumDomain h hY
  have hψ := h.standardHypotheses.isAdmissible.isSmoothConvexRamp
  have hR := bumpRadius_pos h
  have hlap : traceSecondDeriv (latticeSumInCoord P) Y = traceSecondDeriv (latticeBumpSum P.transition P.bumpRadius (P.firstPeriod 6 P.baseBound) (P.secondPeriod 6 P.baseBound) (P.polePosition 6 P.baseBound))
      (Y + ((P.baseBound / 2 : ℝ) : ℂ)) := traceSecondDeriv_comp_add_const _ _ _
  obtain ⟨-, -, -, hU⟩ := h.latticeBumpSumProperties P.transition P.bumpRadius hψ hR
  obtain ⟨-, -, -, -, hUz, -⟩ := hU _ _ _ hX.1
  obtain ⟨-, hUl0, hUb, -⟩ := hUz _ hX
  rw [hlap]
  refine ⟨hUl0, fun hr c0 hc0 => ?_⟩
  set X := Y + ((P.baseBound / 2 : ℝ) : ℂ) with hXd
  set per := P.halfBaseModulus + P.baseBound with hper
  obtain ⟨hb, hP0p, hP0, hRv, hss, hl⟩ := parameter_bounds_of_baseBound_le h le_rfl
  obtain ⟨hs0, -, hs01⟩ := basePuncture_bounds h
  have hn : |X.re - per / 2 - ((0 : ℤ) : ℝ) * per| ≤ 1 := by
    have : X.re - per / 2 - ((0 : ℤ) : ℝ) * per = Y.re - P.halfBaseModulus / 2 := by simp [X, per]; ring
    rw [this]; exact hr
  have e4 := smoothStep_eq_one_of_one_le (by norm_num : (1 : ℝ) ≤ 6 - 4)
  have e2 := smoothStep_eq_one_of_one_le (by norm_num : (1 : ℝ) ≤ 6 - 2)
  have he1 : P.firstPeriod 6 P.baseBound = ((2 * per : ℝ) : ℂ) := by
    simp only [LengthIndependentData.firstPeriod, e4, per, hP0]; push_cast; ring
  have he2 : P.secondPeriod 6 P.baseBound = (per : ℂ) + 2 * π * I := by
    simp only [LengthIndependentData.secondPeriod, e4, e2, per, hP0]; push_cast; ring
  have hp : P.polePosition 6 P.baseBound = ((P.basePuncture + P.baseBound / 2 : ℝ) : ℂ) := by
    simp only [LengthIndependentData.polePosition, e4]; push_cast; ring
  have hd : |per / 2 - (P.basePuncture + P.baseBound / 2)| = P.baseModulus / 4 - P.basePuncture := by
    have : per / 2 - (P.basePuncture + P.baseBound / 2) = P.baseModulus / 4 - P.basePuncture := by simp only [per]; rw [hP0]; ring
    rw [this, abs_of_nonneg (by linarith)]
  obtain ⟨m, hm | hm⟩ := exists_norm_sub_latticePoint_near_neck_middle (per := per) (pr := P.basePuncture + P.baseBound / 2) X 0 hn
  · have h1 := (hUb m).1
    rw [he1, he2, hp] at h1 ⊢
    rw [hd] at hm
    have hc := hc0 _ (le_trans (by linarith) hm.1) (le_trans hm.2 (by linarith [Real.pi_lt_four]))
    linarith
  · have h1 := (hUb m).2
    rw [he1, he2, hp] at h1 ⊢
    rw [hd] at hm
    have hc := hc0 _ (le_trans (by linarith) hm.1) (le_trans hm.2 (by linarith [Real.pi_lt_four]))
    linarith

lemma isSmoothNear_modelPotential_and_traceSecondDeriv_pos (h : EndRegionHypotheses P) {τ' : ℝ} (h0 : 0 ≤ τ') (h1 : τ' ≤ (P.collarLength P.baseBound)⁻¹) {Y : ℂ} (hY : Y ∈ thickOffPunctures P) :
    IsSmoothNear (modelPotential P τ') Y ∧ 0 < traceSecondDeriv (modelPotential P τ') Y := by
  obtain ⟨hsm, hlap⟩ := traceSecondDeriv_twoLogCosecantProfile_comp_smoothing h h0 h1 hY.1
  have hUf := isSmoothNear_latticeSumInCoord h hY
  obtain ⟨hss, ha1, ha2, hAB⟩ := smoothing_add_sliceParam_mem_bounds h hY.1
  set a := P.smoothing (Y.re - P.halfBaseModulus / 2) + P.sliceParam with had
  have ha : 0 < a := by linarith
  have hLL : 0 < twoLogCosecantArgBound P := by linarith
  have hABp : 0 < P.collarLength P.baseBound := by linarith
  have hτa : τ' * a ≤ 1 / 5 := by
    have : τ' * a ≤ (P.collarLength P.baseBound)⁻¹ * twoLogCosecantArgBound P := mul_le_mul h1 ha2 (by linarith) (inv_nonneg.2 hABp.le)
    have e : (P.collarLength P.baseBound)⁻¹ * twoLogCosecantArgBound P ≤ 1 / 5 := by
      rw [inv_mul_le_iff₀ hABp]; linarith
    linarith
  obtain ⟨d1l, d1u⟩ := h.twoLogCosecantProfileProperties.deriv_nonpos_and_ge_neg_two_div τ' a h0 ha (by linarith)
  obtain ⟨-, d2⟩ := h.twoLogCosecantProfileProperties.deriv_deriv_eq_two_mul_exp τ' a h0 ha (by linarith)
  have e : modelPotential P τ' = fun y => (latticeSumInCoord P y + twoLogCosecantProfile τ' (P.smoothing (y.re - P.halfBaseModulus / 2) + P.sliceParam)) + (fun _ => P.massConst) y := rfl
  have hs2 : IsSmoothNear (fun y => latticeSumInCoord P y + twoLogCosecantProfile τ' (P.smoothing (y.re - P.halfBaseModulus / 2) + P.sliceParam)) Y := SmoothAt.add hUf hsm
  refine ⟨by rw [e]; exact SmoothAt.add hs2 (isSmoothNear_const _ _), ?_⟩
  rw [e, (h.traceSecondDerivRules.traceSecondDeriv_add_sub hs2 (isSmoothNear_const _ _)).1, h.traceSecondDerivRules.traceSecondDeriv_const, add_zero, (h.traceSecondDerivRules.traceSecondDeriv_add_sub hUf hsm).1, hlap]
  obtain ⟨hU0, hUc⟩ := traceSecondDeriv_latticeSumInCoord_nonneg h hY
  have hsq : 0 < 2 / a ^ 2 := by positivity
  rcases le_or_gt |Y.re - P.halfBaseModulus / 2| 1 with hr | hr
  · obtain ⟨c0, hc0p, hc0, C, hC, hCs⟩ := h.exists_pos_le_traceSecondDeriv_bump_on_annulus
    have hU := hUc hr c0 hc0
    have hsm2 := (h.standardHypotheses.isAdmissible.isSmoothAbs.abs_bounds_and_deriv_bounds (Y.re - P.halfBaseModulus / 2)).2.2.2
    have hCr := hC (Y.re - P.halfBaseModulus / 2)
    have hC0 : 0 ≤ C := le_trans hsm2 hCr
    have k1 : -2 / a * deriv (deriv P.smoothing) (Y.re - P.halfBaseModulus / 2) ≤
        deriv (twoLogCosecantProfile τ') a * deriv (deriv P.smoothing) (Y.re - P.halfBaseModulus / 2) := mul_le_mul_of_nonneg_right d1l hsm2
    have hna : -2 / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) ha.le
    have k2 : -2 / a * C ≤ -2 / a * deriv (deriv P.smoothing) (Y.re - P.halfBaseModulus / 2) :=
      mul_le_mul_of_nonpos_left hCr hna
    have k3 : 0 ≤ deriv (deriv (twoLogCosecantProfile τ')) a * deriv P.smoothing (Y.re - P.halfBaseModulus / 2) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have k4 : 2 / a ≤ 2 / P.sliceParam := div_le_div_of_nonneg_left (by norm_num) (by linarith) ha1
    have k5 : 2 / a * C ≤ 2 / P.sliceParam * C := mul_le_mul_of_nonneg_right k4 hC0
    have k6 : 2 / P.sliceParam * C = 2 * C / P.sliceParam := by ring
    have k7 : -2 / a * C = -(2 / a * C) := by ring
    linarith
  · obtain ⟨hs1, hs2'⟩ := deriv_smoothing_of_one_lt_abs h hr
    rw [hs1, hs2']
    nlinarith

end MonopoleEquations.CuspDensityMaxSubsolution
