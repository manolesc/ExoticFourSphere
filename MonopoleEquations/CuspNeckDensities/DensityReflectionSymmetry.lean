import MonopoleEquations.CuspNeckDensities.TwistCoordinateDerivative
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityBounds
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma angularTwist_add_int_mul_two_pi (tw : TwistFunctions) (θ : ℝ) (k : ℤ) : tw.angularTwist (θ + k * (2 * π)) = tw.angularTwist θ + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := tw.angularTwist_add_two_pi (θ + n * (2 * π))
    push_cast at ih ⊢
    rw [show θ + (n + 1) * (2 * π) = θ + n * (2 * π) + 2 * π by ring, this, ih]; ring
  | pred n ih =>
    push_cast
    have := tw.angularTwist_add_two_pi (θ + (-(n:ℝ) - 1) * (2 * π))
    rw [show θ + (-(n:ℝ) - 1) * (2 * π) + 2 * π = θ + -(n:ℝ) * (2 * π) by ring] at this
    push_cast at ih
    linarith

lemma latticeBumpSum_neg_conj (h : DensityHypotheses P) (τ : ℝ) (hτ : 3 ≤ τ) {B : ℝ} (hB : 0 ≤ B) (X : ℂ) :
    latticeBumpSum P.transition P.bumpRadius (P.firstPeriod τ B) (P.secondPeriod τ B) (P.polePosition τ B) (-conj X) =
      latticeBumpSum P.transition P.bumpRadius (P.firstPeriod τ B) (P.secondPeriod τ B) (P.polePosition τ B) X := by
  have hR : 0 < P.bumpRadius := by have := le_baseModulus h; simp only [LengthIndependentData.bumpRadius]; linarith
  have hU := h.latticeBumpSumProperties P.transition P.bumpRadius h.isAdmissible.isSmoothConvexRamp hR
  have s2 : smoothStep (τ - 2) = 1 := smoothStep_of_one_le (by linarith)
  have hnd := im_secondPeriod_mul_conj_firstPeriod_ne_zero h τ B hB
  have c2 : (starRingEnd ℂ) (2:ℂ) = 2 := map_ofNat _ 2
  have hc2 : conj (P.secondPeriod τ B) = P.firstPeriod τ B - P.secondPeriod τ B := by
    apply Complex.ext <;> simp [LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, s2, c2] <;> ring
  have hc1 : conj (P.firstPeriod τ B) = P.firstPeriod τ B := by simp [LengthIndependentData.firstPeriod, c2]
  have hcp : conj (P.polePosition τ B) = P.polePosition τ B := by simp [LengthIndependentData.polePosition, c2]
  have hnd' : (conj (P.secondPeriod τ B) * conj (P.firstPeriod τ B)).im ≠ 0 := by
    have : conj (P.secondPeriod τ B) * conj (P.firstPeriod τ B) = conj (P.secondPeriod τ B * conj (P.firstPeriod τ B)) := by
      rw [map_mul, Complex.conj_conj, hc1]
    rw [this, Complex.conj_im]; exact neg_ne_zero.mpr hnd
  have hnd'' : ((P.firstPeriod τ B - P.secondPeriod τ B) * conj (P.firstPeriod τ B)).im ≠ 0 := by rwa [← hc2]
  have hrange : range (latticePoint (P.firstPeriod τ B) (P.firstPeriod τ B - P.secondPeriod τ B)) = range (latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B)) := by
    ext z; constructor
    · rintro ⟨m, rfl⟩; exact ⟨(m.1 + m.2, -m.2), by simp [latticePoint]; ring⟩
    · rintro ⟨m, rfl⟩; exact ⟨(m.1 + m.2, -m.2), by simp [latticePoint]; ring⟩
  have hb := (hU.2.2.2 _ _ (P.polePosition τ B) hnd).2.2.2.1 _ _ hrange hnd''
  have hcj := (hU.2.2.2 _ (conj (P.secondPeriod τ B)) (P.polePosition τ B) hnd').2.2.1 X
  rw [(hU.2.2.2 _ _ (P.polePosition τ B) hnd).2.1]
  rw [Complex.conj_conj, hc1, hcp, hc2, hb] at hcj
  exact hcj

lemma latticeNeckDensity_neg_conj (h : DensityHypotheses P) (τ : ℝ) (hτ : 3 ≤ τ) {B : ℝ} (hB : 0 ≤ B) (X : ℂ) :
    P.latticeNeckDensity τ B (-conj X) = P.latticeNeckDensity τ B X := by
  simp only [LengthIndependentData.latticeNeckDensity]
  rw [latticeBumpSum_neg_conj h τ hτ hB]
  congr 2
  have hQ := four_lt_neckPeriod h τ hB
  obtain ⟨C, -, hk⟩ := h.periodicCosecantProfileProperties P.smoothing h.isAdmissible.isSmoothAbs
  have hev := ((hk P.sliceParam h.isAdmissible.one_le_neckShift).2 _ hQ).1
  rw [show (-conj X).re - P.neckPeriod τ B / 2 = -(X.re - P.neckPeriod τ B / 2 + ((1:ℤ):ℝ) * P.neckPeriod τ B) by
    simp; ring, hev, periodicCosecantProfile_add_int_mul h hQ]

lemma localCoordAtOne_exp_neg_conj (ha : TwoArtanhHalfProperties) (W : ℂ) : localCoordAtOne (exp (-conj W)) = -conj (localCoordAtOne (exp W)) := by
  rw [(ha.localCoord_exp_neg_and_conj (conj W)).1, (ha.localCoord_exp_neg_and_conj W).2]

lemma cuspDensity_neg_conj (h : DensityHypotheses P) {l : ℝ} (hl : 10 < l) (t : ℝ) {W : ℂ} (hW : ‖W‖ < 1) (h1 : W ≠ (puncturePos l : ℂ))
    (h2 : W ≠ -(puncturePos l : ℂ)) : cuspDensity P.constants l t (-conj W) = cuspDensity P.constants l t W := by
  have hp := h.punctureEstimatesHold l hl
  have ha := h.twoArtanhHalfProperties
  have hW' : ‖-conj W‖ < 1 := by rwa [norm_neg, Complex.norm_conj]
  have h1' : -conj W ≠ (puncturePos l : ℂ) := by
    intro e; apply h2; have := congrArg (fun z => -conj z) e; simp at this; rw [this]
  have h2' : -conj W ≠ -(puncturePos l : ℂ) := by
    intro e; apply h1; have := congrArg (fun z => -conj z) e; simp at this; exact this
  have hv : twistCoordOfLog l (-conj W) = conj (twistCoordOfLog l W)⁻¹ := by
    have a1 := (hp.twistCoordOfLog_neg_and_conj (-W) (by rw [norm_neg]; linarith) (by intro e; apply h2; linear_combination -e)
      (by intro e; apply h1; linear_combination -e)).2
    have a2 := (hp.twistCoordOfLog_neg_and_conj W (by linarith) h1 h2).1
    rw [show -conj W = conj (-W) by simp, a1, a2, map_inv₀]
  have hlt : P.constants.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog l (-conj W))) = P.constants.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog l W)) := by
    rw [hv, triangularEndDepthSum_horizontalNeg_eq, triangularEndDepthSum_horizontalNeg_eq, Complex.conj_conj]
    simp only [logNorm, norm_inv, Complex.norm_conj, Real.log_inv]
    ring_nf
  obtain ⟨e1, e2⟩ := bubbleCoordinate_ne_half_and_neg_half ha hp (by linarith) (show ‖W‖ < 2 by linarith)
  obtain ⟨e1', e2'⟩ := bubbleCoordinate_ne_half_and_neg_half ha hp (by linarith) (show ‖-conj W‖ < 2 by linarith)
  have hE := exp_add_one_ne_zero_of_norm_lt_two ha (show ‖W‖ < 2 by linarith)
  have hE' := exp_add_one_ne_zero_of_norm_lt_two ha (show ‖-conj W‖ < 2 by linarith)
  have hr : deriv (twistCoordOfLog l) (-conj W) / twistCoordOfLog l (-conj W) = conj (deriv (twistCoordOfLog l) W / twistCoordOfLog l W) := by
    rw [deriv_twistCoordOfLog_div_eq l hE' (e1' h2') (e2' h1'), deriv_twistCoordOfLog_div_eq l hE (e1 h2) (e2 h1)]
    have hη : bubbleCoordinate l (-conj W) = -conj (bubbleCoordinate l W) := by
      simp only [bubbleCoordinate, localCoordAtOne_exp_neg_conj ha, map_mul, Complex.conj_ofReal]; ring
    have hx : exp (-conj W) = (conj (exp W))⁻¹ := by rw [Complex.exp_neg, ← Complex.exp_conj]
    have ha0 : conj (exp W) ≠ 0 := by rw [map_ne_zero]; exact Complex.exp_ne_zero W
    have ha1 : conj (exp W) + 1 ≠ 0 := by
      rw [show conj (exp W) + 1 = conj (exp W + 1) by simp]; rwa [map_ne_zero]
    have hb1 : 2 * conj (bubbleCoordinate l W) + 1 ≠ 0 := by
      rw [show 2 * conj (bubbleCoordinate l W) + 1 = conj (2 * bubbleCoordinate l W + 1) by simp [map_ofNat]]; rw [map_ne_zero]; exact e1 h2
    have hb2 : 2 * conj (bubbleCoordinate l W) - 1 ≠ 0 := by
      rw [show 2 * conj (bubbleCoordinate l W) - 1 = conj (2 * bubbleCoordinate l W - 1) by simp [map_ofNat]]; rw [map_ne_zero]; exact e2 h1
    have c2 : (starRingEnd ℂ) (2:ℂ) = 2 := map_ofNat _ 2
    have c16 : (starRingEnd ℂ) (16:ℂ) = 16 := map_ofNat _ 16
    rw [hη, hx]
    simp only [map_div₀, map_mul, map_pow, map_add, map_sub, map_one, c2, c16, Complex.conj_ofReal]
    generalize (starRingEnd ℂ) (cexp W) = a at *
    generalize (starRingEnd ℂ) (bubbleCoordinate l W) = b at *
    have e1 : a⁻¹ + 1 = (a + 1) / a := by field_simp; ring
    have n1 : 2 * -b + 1 ≠ 0 := by intro e; apply hb2; linear_combination -e
    have n2 : 2 * -b - 1 ≠ 0 := by intro e; apply hb1; linear_combination -e
    rw [e1, div_pow, div_eq_div_iff (by
      exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 ha1) (pow_ne_zero 2 ha0)) (mul_ne_zero n1 n2))
      (mul_ne_zero (pow_ne_zero 2 ha1) (mul_ne_zero hb1 hb2))]
    field_simp
    ring
  simp only [cuspDensity]
  rw [hlt, hr, logNorm, logNorm, Complex.norm_conj]

theorem density_reflection (h : DensityHypotheses P) : ∀ t τ B, 3 ≤ τ → P.baseBound - 1 < B → ∀ x ∈ offPunctures P.baseModulus,
    P.density t τ B (P.reflection x) = P.density t τ B x := by
  intro t τ B hτ hB x hx
  have s1 : smoothStep (τ - 1) = 1 := smoothStep_of_one_le (by linarith)
  have s2 : smoothStep (τ - 2) = 1 := smoothStep_of_one_le (by linarith)
  have hB0 := (pos_of_baseBound_sub_one_lt h hB).le
  have hr := h.coordinateFamilySpec.reflection_involutive x
  have h10 := ten_lt_baseModulus h
  simp only [LengthIndependentData.density, LengthIndependentData.cuspMaxDensity, s1, s2, sub_self, h.coordinateFamilySpec.twistedCoordinate_baseModulus_zero, hr.2.2.1, (hr.2.2.2 τ B hτ hB), latticeNeckDensity_neg_conj h τ hτ hB0,
    zero_mul, one_mul, zero_add]
  split_ifs with hlt
  · congr 1
    have hne : P.cuspDepthOfData x ≠ 0 := by intro e; rw [e] at hlt; simp only [LengthIndependentData.cuspDepthThreshold] at hlt; linarith [h.isAdmissible.initialDepth_add_two_le_terminalDepth, h.isAdmissible.twenty_le_initialDepth]
    obtain ⟨hxr, -, -⟩ := h.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero x hx hne
    obtain ⟨-, -, he⟩ := basePuncture_pos_and_le_exp h
    set xr := latticeReduce P.baseModulus x with hxrdef
    have hxr1 : ‖xr‖ < 1 := by linarith
    have hl4 : (4:ℝ) ≤ P.baseModulus := by linarith
    obtain ⟨j, k, hxe⟩ : ∃ j k : ℤ, x = xr + rectangularLatticePoint P.baseModulus j k := ⟨_, _, eq_latticeReduce_add_latticePoint P.baseModulus x⟩
    have hrf : P.reflection x = -conj xr + rectangularLatticePoint P.baseModulus (-j - k) k := by
      have him : x.im = xr.im + k * (2 * π) := by
        rw [hxe]; simp [rectangularLatticePoint]
      have hg : P.twists.angularTwist x.im = k := by
        have := abs_le.mp (le_trans (Complex.abs_im_le_norm xr) hxr1.le)
        have hg0 : P.twists.angularTwist xr.im = 0 := P.twists.angularTwist_eq_zero _ (by linarith [Real.pi_gt_three]) (by linarith)
        rw [him, angularTwist_add_int_mul_two_pi, hg0, zero_add]
      simp only [LengthIndependentData.reflection, hg]
      rw [hxe]
      apply Complex.ext <;> simp [rectangularLatticePoint] <;> ring
    have hred : latticeReduce P.baseModulus (P.reflection x) = -conj xr := by
      rw [hrf, latticeReduce_add_latticePoint h.twoArtanhHalfProperties hl4, latticeReduce_self_of_norm_lt_two h.twoArtanhHalfProperties hl4 (by rw [norm_neg, Complex.norm_conj]; linarith)]
    rw [hred]
    exact cuspDensity_neg_conj h h10 t hxr1 hx.1 hx.2
  · rfl

end MonopoleEquations.CuspDensityBounds
