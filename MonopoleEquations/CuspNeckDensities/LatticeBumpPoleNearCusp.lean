import MonopoleEquations.CuspNeckDensities.LogSincProfileBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityBounds
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma exp_neg_two_lt_quarter : Real.exp (-2) < 1 / 4 := by
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_gt_d9
  rw [Real.exp_neg, h, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith

lemma norm_le_exp_of_log_norm_le {z : ℂ} {c : ℝ} (hz : z ≠ 0) (h : Real.log ‖z‖ ≤ c) : ‖z‖ ≤ Real.exp c := by
  rwa [← Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)]

lemma exists_latticeBumpSum_pole_near_cusp (h : DensityHypotheses P) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) (hbe : P.constants.terminalDepth + 20 ≤ P.cuspDepthOfData x) (τ : ℝ) {B : ℝ}
    (hB : P.baseBound - 1 < B) : ∃ ζ : ℂ, ζ ≠ 0 ∧
      Real.log ‖ζ‖ ≤ -|logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))| - 2 * P.baseModulus + 3 ∧
      -|logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))| - 2 * P.baseModulus - 3 ≤ Real.log ‖ζ‖ ∧
      latticeBumpSum P.transition P.bumpRadius (P.firstPeriod τ B) (P.secondPeriod τ B) (P.polePosition τ B) (P.deformedCoordinateAtBaseModulus τ B x) =
        latticeBumpSum P.transition P.bumpRadius (P.firstPeriod τ B) (P.secondPeriod τ B) (P.polePosition τ B) (P.polePosition τ B + ζ) ∧
      ‖P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) (latticeReduce P.baseModulus x)‖ ≤ ‖ζ‖ + P.basePuncture := by
  set a := 1 - smoothStep (τ - 2)
  have h10 := ten_lt_baseModulus h
  have hl4 : (4:ℝ) ≤ P.baseModulus := by linarith
  have hs1 := h.isAdmissible.twenty_le_initialDepth; have hs3 := h.isAdmissible.initialDepth_add_two_le_terminalDepth
  have hne : P.cuspDepthOfData x ≠ 0 := by intro e; rw [e] at hbe; linarith
  obtain ⟨hr, -, -⟩ := h.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero x hx hne
  obtain ⟨hs0, hs0', he⟩ := basePuncture_pos_and_le_exp h
  set xr := latticeReduce P.baseModulus x with hxrdef
  have hxr : ‖xr‖ < 1 := by linarith
  have hdeep : P.cuspDepthOfData x = 2 * |logNorm (twistCoordOfLog P.baseModulus xr)| := (h.cuspDepthProperties.cuspDepth_le_two_mul_abs_logNorm x hxr).2 (Or.inr (by linarith))
  set L := |logNorm (twistCoordOfLog P.baseModulus xr)|
  have hL : 21 ≤ L := by linarith
  set Wr := P.twistedCoordinate P.baseModulus a xr
  have hWr1 : ‖Wr‖ < 1 := by
    have := ((h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint P.baseModulus a h10 xr 0 0).2.2.2.2.2.2).mp (by simpa [rectangularLatticePoint] using hxr)
    simpa [rectangularLatticePoint] using this
  have hWSf : P.twistedCoordinate P.baseModulus a x ∈ offPunctures P.baseModulus := ((h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint P.baseModulus a h10 x 0 0).2.2.2.2.2.1).mpr hx
  have hred : latticeReduce P.baseModulus (P.twistedCoordinate P.baseModulus a x) = Wr := (h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint P.baseModulus a h10 x 0 0).2.2.2.1
  have hWne : Wr ≠ (puncturePos P.baseModulus : ℂ) ∧ Wr ≠ -(puncturePos P.baseModulus : ℂ) := by rw [← hred]; exact hWSf
  have hv : ‖twistCoordOfLog P.baseModulus Wr‖ = ‖twistCoordOfLog P.baseModulus xr‖ := by
    rw [(h.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate P.baseModulus a h10 xr).1 hxr, modulusChange_self h hl4, LengthIndependentData.radialTwistMap, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hlgW : logNorm (twistCoordOfLog P.baseModulus Wr) = logNorm (twistCoordOfLog P.baseModulus xr) := by rw [logNorm, logNorm, hv]
  have hp := h.punctureEstimatesHold P.baseModulus h10
  have hc := hp.abs_logNorm_sub_le_three Wr (by linarith) hWne.1 hWne.2
  have hcx := hp.abs_logNorm_sub_le_three xr (by linarith) hx.1 hx.2
  have hX := deformedCoordinateAtBaseModulus_eq_latticeReduce_add h hB (τ := τ) x
  have hR : 0 < P.bumpRadius := by have := le_baseModulus h; simp only [LengthIndependentData.bumpRadius]; linarith
  have hUf := (h.latticeBumpSumProperties P.transition P.bumpRadius h.isAdmissible.isSmoothConvexRamp hR).2.2.2 _ _ (P.polePosition τ B) (im_secondPeriod_mul_conj_firstPeriod_ne_zero h τ B (pos_of_baseBound_sub_one_lt h hB).le)
  have hpp : P.polePosition τ B = ((P.basePuncture + smoothStep (τ - 4) * B / 2 : ℝ) : ℂ) := rfl
  have hcu := h.coordinateFamilySpec.eq_translate_near_punctures τ B hB xr hxr (Or.inl (by linarith))
  have hsm : Real.exp (-L - 2 * P.baseModulus + 3) < P.basePuncture := by
    have e1 : Real.exp (-L - 2 * P.baseModulus + 3) = Real.exp (-L + 3) * Real.exp (-(2 * P.baseModulus)) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-L + 3) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have := exp_neg_two_lt_quarter
    have := hp.puncturePos_bounds.1
    rw [e1]; simp only [LengthIndependentData.basePuncture]; nlinarith [Real.exp_pos (-(2 * P.baseModulus)), Real.exp_pos (-L + 3)]
  have hpun : (puncturePos P.baseModulus : ℝ) = P.basePuncture := rfl
  rcases le_or_gt (logNorm (twistCoordOfLog P.baseModulus xr)) 0 with hneg | hpos
  · have hL' : logNorm (twistCoordOfLog P.baseModulus xr) = -L := by simp only [L]; rw [abs_of_nonpos hneg]; ring
    have h1 := hc.1 (by rw [hlgW]; linarith)
    have h1x := hcx.1 (by linarith)
    rw [hlgW, hL'] at h1; rw [hL'] at h1x
    have hxn : xr - (puncturePos P.baseModulus : ℂ) ≠ 0 := sub_ne_zero.mpr hx.1
    have hxb := norm_le_exp_of_log_norm_le hxn (show Real.log ‖xr - (puncturePos P.baseModulus : ℂ)‖ ≤ -L - 2 * P.baseModulus + 3 by
      obtain ⟨a1, a2⟩ := abs_le.mp h1x; rw [logNorm] at a1 a2; linarith)
    rw [hpun] at hxb
    have hxre : 0 < xr.re := by
      have := Complex.abs_re_le_norm (xr - (puncturePos P.baseModulus : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re, hpun] at this
      rw [abs_le] at this; linarith [this.1]
    refine ⟨Wr - (P.basePuncture : ℂ), sub_ne_zero.mpr hWne.1, ?_, ?_, ?_, ?_⟩
    · show Real.log ‖Wr - ((puncturePos P.baseModulus : ℝ) : ℂ)‖ ≤ _
      obtain ⟨a1, a2⟩ := abs_le.mp h1; rw [logNorm] at a1 a2; linarith
    · show _ ≤ Real.log ‖Wr - ((puncturePos P.baseModulus : ℝ) : ℂ)‖
      obtain ⟨a1, a2⟩ := abs_le.mp h1; rw [logNorm] at a1 a2; linarith
    · rw [hX, hUf.1, (hcu.1 hxre).1, hpp]; congr 1; push_cast; ring
    · have := norm_sub_norm_le Wr (P.basePuncture : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hs0.le] at this; linarith
  · have hL' : logNorm (twistCoordOfLog P.baseModulus xr) = L := by simp only [L]; rw [abs_of_pos hpos]
    have h1 := hc.2 (by rw [hlgW]; linarith)
    have h1x := hcx.2 (by linarith)
    rw [hlgW, hL'] at h1; rw [hL'] at h1x
    have hxn : xr + (puncturePos P.baseModulus : ℂ) ≠ 0 := by
      intro e; apply hx.2; show latticeReduce P.baseModulus x = _; rw [← hxrdef]; linear_combination e
    have hxb := norm_le_exp_of_log_norm_le hxn (show Real.log ‖xr + (puncturePos P.baseModulus : ℂ)‖ ≤ -L - 2 * P.baseModulus + 3 by
      obtain ⟨a1, a2⟩ := abs_le.mp h1x; rw [logNorm] at a1 a2; linarith)
    rw [hpun] at hxb
    have hxre : xr.re ≤ 0 := by
      have := Complex.abs_re_le_norm (xr + (puncturePos P.baseModulus : ℂ))
      rw [Complex.add_re, Complex.ofReal_re, hpun] at this
      rw [abs_le] at this; linarith [this.2]
    have hWn : Wr + (puncturePos P.baseModulus : ℂ) ≠ 0 := by intro e; apply hWne.2; linear_combination e
    refine ⟨-Wr - (P.basePuncture : ℂ), ?_, ?_, ?_, ?_, ?_⟩
    · intro e; apply hWn; rw [hpun]; linear_combination -e
    · rw [show -Wr - (P.basePuncture : ℂ) = -(Wr + (puncturePos P.baseModulus : ℂ)) by rw [hpun]; ring, norm_neg]
      obtain ⟨a1, a2⟩ := abs_le.mp h1; rw [logNorm] at a1 a2; linarith
    · rw [show -Wr - (P.basePuncture : ℂ) = -(Wr + (puncturePos P.baseModulus : ℂ)) by rw [hpun]; ring, norm_neg]
      obtain ⟨a1, a2⟩ := abs_le.mp h1; rw [logNorm] at a1 a2; linarith
    · rw [hX, hUf.1, ← hUf.2.1, (hcu.2 hxre).1, hpp]; congr 1; push_cast; ring
    · have h1 := norm_sub_norm_le (-Wr) (-Wr - (P.basePuncture : ℂ))
      rw [show -Wr - (-Wr - (P.basePuncture : ℂ)) = (P.basePuncture : ℂ) by ring, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hs0.le] at h1
      linarith

end MonopoleEquations.CuspDensityBounds
