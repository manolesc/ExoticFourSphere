import MonopoleEquations.CuspNeckDensities.FibreFactorSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeFibreFactor
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma thousand_le_exp_of_le {x : ℝ} (hx : 250 ≤ x) : 1000 ≤ Real.exp x := by
  have := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ x); nlinarith

lemma latticePoint_re (l : ℝ) (j k : ℤ) : (rectangularLatticePoint l j k).re = j * l := by simp [rectangularLatticePoint]

lemma norm_eq_exp_logNorm {z : ℂ} (hz : z ≠ 0) : ‖z‖ = Real.exp (logNorm z) := by
  unfold logNorm; rw [Real.exp_log (norm_pos_iff.2 hz)]

def latticeNeck (P : LengthIndependentData) (j k : ℤ) : Set ℂ := {y | ‖y - rectangularLatticePoint P.baseModulus j k‖ < 1 / 400 ∧
  Real.exp (-(2 * P.baseModulus) + P.baseModulus / 8) < ‖localCoordAtOne (exp (y - rectangularLatticePoint P.baseModulus j k))‖}

lemma localCoordAtOne_inv_conj {v : ℂ} (hv : v ≠ 0) (hv' : v + 1 ≠ 0) : localCoordAtOne (conj v)⁻¹ = -conj (localCoordAtOne v) := by
  unfold localCoordAtOne
  have hc : conj v ≠ 0 := by simpa using hv
  have hc' : conj v + 1 ≠ 0 := by
    intro e; apply hv'; simpa using congrArg conj e
  have hc'' : 1 + conj v ≠ 0 := by rwa [add_comm]
  rw [map_div₀, map_mul, map_sub, map_add, map_one, map_ofNat]
  field_simp
  ring

lemma fibreFactorHorizontalNeg_eq_of_mem_latticeNeck (h : AdmissibilityHypotheses P) {j k : ℤ} {y : ℂ} (hy : y ∈ latticeNeck P j k) :
    P.fibreFactorHorizontalNeg j k y = (unitVector (-localCoordAtOne (exp (y - rectangularLatticePoint P.baseModulus j k))))⁻¹ := by
  obtain ⟨hy1, hy2⟩ := hy
  have hl := two_thousand_le_baseModulus h
  have hs1 := (twenty_le_initialDepth_and_baseModulus_ge h).1
  set ζ := localCoordAtOne (exp (y - rectangularLatticePoint P.baseModulus j k)) with hζ
  set η : ℂ := (Real.exp (2 * P.baseModulus) : ℂ) * ζ with hη
  have hvη : twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k) = twistCoordinate η := rfl
  have hηn : 1000 ≤ ‖η‖ := by
    rw [hη, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have e : Real.exp (2 * P.baseModulus) * Real.exp (-(2 * P.baseModulus) + P.baseModulus / 8) = Real.exp (P.baseModulus / 8) := by
      rw [← Real.exp_add]; ring_nf
    have := thousand_le_exp_of_le (x := P.baseModulus / 8) (by linarith)
    nlinarith [Real.exp_pos (2 * P.baseModulus)]
  obtain ⟨h2η, hv1⟩ := norm_twistCoordinate_sub_one_le_of_le_norm hηn
  obtain ⟨hva, hvb⟩ := norm_twistCoordinate_bounds_of_le_norm hηn
  have hlg := abs_logNorm_twistCoordinate_le hηn
  have hη0 : η ≠ 0 := by intro e; rw [e, norm_zero] at hηn; linarith
  set v := twistCoordinate η with hv
  have hv0 : v ≠ 0 := by intro e; rw [e, norm_zero] at hva; linarith
  have hv' : v + 1 ≠ 0 := by
    intro e
    have : ‖v - 1‖ = 2 := by rw [show v - 1 = -2 by linear_combination e]; norm_num
    linarith
  have f1 : smoothRamp P.constants.initialDepth (2 * logNorm v) = 0 := smoothRamp_eq_zero_of_le (by rw [abs_le] at hlg; linarith)
  have f3 : P.twists.radialTwist (logNorm v) = 0 := P.twists.radialTwist_eq_zero _ (by linarith)
  have hu : ‖(conj v)⁻¹ - 1‖ ≤ cutoffRadius := by
    have e : (conj v)⁻¹ - 1 = conj ((1 - v) / v) := by
      rw [map_div₀, map_sub, map_one]; field_simp [show conj v ≠ 0 by simpa using hv0]
    rw [e, RCLike.norm_conj, norm_div, norm_sub_rev, div_le_iff₀ (by linarith), cutoffRadius]
    nlinarith
  have f2 : cutoffOneSubAtThreePoints (conj v)⁻¹ = conj (-1 / η) := by
    rw [MonopoleEquations.CutoffProfile.cutoffOneSub_eq_neg_localCoordAtOne _ hu, localCoordAtOne_inv_conj hv0 hv', neg_neg, hv, localCoordAtOne_twistCoordinate h2η hη0]
  have f2' : conj (unitVector (cutoffOneSubAtThreePoints (conj v)⁻¹)) = (unitVector (-ζ))⁻¹ := by
    rw [f2, unitVector_conj, Complex.conj_conj, show (-1 / η) = (-η)⁻¹ by rw [neg_div, one_div, inv_neg],
      unitVector_inv, hη, ← mul_neg, unitVector_ofReal_mul_of_pos _ (Real.exp_pos _)]
  rw [fibreFactorHorizontalNeg_eq, hvη, f1, f3, f2']
  simp

lemma fibreFactorHorizontalDeck_eq_of_mem_latticeNeck (h : AdmissibilityHypotheses P) {l : ℝ} (hl : P.baseModulus / 2 < l) {j k : ℤ} {y : ℂ} (hy : y ∈ latticeNeck P j k) :
    P.fibreFactorHorizontalDeck l j y = (unitVector (-localCoordAtOne (exp (y - rectangularLatticePoint P.baseModulus j k))))⁻¹ := by
  obtain ⟨hy1, hy2⟩ := hy
  have hl0 := two_thousand_le_baseModulus h
  have hs1 := (twenty_le_initialDepth_and_baseModulus_ge h).1
  have hl10 : 10 < l := by linarith
  have hl010 : 10 < P.baseModulus := by linarith
  set ζ := localCoordAtOne (exp (y - rectangularLatticePoint P.baseModulus j k)) with hζ
  have hζ0 : ζ ≠ 0 := by
    intro e; rw [e, norm_zero] at hy2; linarith [Real.exp_pos (-(2 * P.baseModulus) + P.baseModulus / 8)]
  have hζs : ‖ζ‖ ≤ 3 / 2 * ‖y - rectangularLatticePoint P.baseModulus j k‖ := (h.twoArtanhHalfProperties.norm_localCoord_exp_bounds _ (by linarith)).2
  obtain ⟨nr1, nr2⟩ := h.modulusChangeSpec.map_near_latticePoint P.baseModulus l hl010 hl10 y j k
  obtain ⟨hmod_eq, hXX⟩ := nr2 (by linarith)
  have hdist_lt_one : ‖P.modulusChange P.baseModulus l y - rectangularLatticePoint l j k‖ < 1 := nr1.1 (by linarith)
  set ξ := radialNeckMap P.profile P.profileInv P.baseModulus l ζ with hξ
  have hA : 0 < P.baseModulus := by linarith
  have hA' : 0 < l := by linarith
  obtain ⟨hξ0, hξlg, hξun⟩ := radialNeckRescale_ne_zero_and_polar h hA hA' hζ0
  have h2A : 0 < 2 * P.baseModulus := by linarith
  have h2A' : 0 < 2 * l := by linarith
  set M := min (2 * P.baseModulus) (2 * l) with hM
  have hM1 : P.baseModulus ≤ M := le_min (by linarith) (by linarith)
  have hM_le : M ≤ 2 * P.baseModulus := min_le_left _ _
  set t := -logNorm ζ with ht
  have hmono := strictMono_lineNeckRescale h h2A h2A'
  have hlgξ : logNorm ξ = -lineNeckRescale P.profile P.profileInv (2 * P.baseModulus) (2 * l) t := by rw [← hξlg]; ring
  have hξs : ‖ξ‖ ≤ 1 / 201 := by
    rw [norm_eq_exp_logNorm hξ0, hlgξ]
    rcases le_or_gt t (M / 4) with htM | htM
    · rw [lineNeckRescale_eq_self_of_le h h2A h2A' htM, ht, neg_neg, ← norm_eq_exp_logNorm hζ0]; linarith
    · have := hmono.monotone htM.le
      rw [lineNeckRescale_eq_self_of_le h h2A h2A' le_rfl] at this
      have e1 : Real.exp (-lineNeckRescale P.profile P.profileInv (2 * P.baseModulus) (2 * l) t) ≤ Real.exp (-500) :=
        Real.exp_le_exp.2 (by linarith)
      have e2 : Real.exp (-500) * Real.exp 500 = 1 := by rw [← Real.exp_add]; simp
      have e3 := thousand_le_exp_of_le (x := 500) (by norm_num)
      nlinarith [Real.exp_pos (-500 : ℝ)]
  have htl : t < 2 * P.baseModulus - P.baseModulus / 8 := by
    have := Real.log_lt_log (Real.exp_pos _) hy2
    rw [Real.log_exp] at this
    rw [ht]; unfold logNorm; linarith
  have hbig : 1000 ≤ ‖(Real.exp (2 * l) : ℂ) * ξ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_eq_exp_logNorm hξ0, hlgξ,
      ← Real.exp_add]
    apply thousand_le_exp_of_le
    rcases le_or_gt (2 * P.baseModulus - M / 4) t with htM | htM
    · rw [lineNeckRescale_eq_sub_add_of_le h h2A h2A' htM]; linarith
    · have := hmono.monotone htM.le
      rw [lineNeckRescale_eq_sub_add_of_le h h2A h2A' le_rfl] at this
      linarith
  have hred := (latticeReduce_eq_sub_latticePoint_of_norm_lt h (by linarith) (by linarith : ‖P.modulusChange P.baseModulus l y - rectangularLatticePoint l j k‖ < 2)).2.2
  have hW0 : P.twistedCoordinate l 1 y = P.modulusChange P.baseModulus l y := by
    refine (h.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate l 1 hl10 y).2.1 (fun _ => ?_)
    rw [hred]
    show |logNorm (twistCoordinate ((Real.exp (2 * l) : ℂ) * localCoordAtOne (exp (P.modulusChange P.baseModulus l y - rectangularLatticePoint l j k))))| ≤ 1
    rw [hXX]; have := abs_logNorm_twistCoordinate_le hbig; linarith
  have hw : exp (P.twistedCoordinate l 1 y - j * l) = exp (twoArtanhHalf ξ) := by
    rw [hW0, hmod_eq]; simp only [rectangularLatticePoint]
    rw [show (j : ℂ) * l + k * (2 * π * I) + twoArtanhHalf ξ - j * l = twoArtanhHalf ξ + k * (2 * π * I) by ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hξ2 : ‖ξ‖ < 2 := by linarith
  have hXXw : localCoordAtOne (exp (twoArtanhHalf ξ)) = ξ := (h.twoArtanhHalfProperties.localCoord_exp_twoArtanhHalf ξ hξ2).1
  have h2p : (2 : ℂ) + ξ ≠ 0 := by
    intro e; have : ξ = -2 := by linear_combination e
    rw [this] at hξs; norm_num at hξs
  have h2m : (2 : ℂ) - ξ ≠ 0 := by
    intro e; have : ξ = 2 := by linear_combination -e
    rw [this] at hξs; norm_num at hξs
  have hwe : exp (twoArtanhHalf ξ) = (2 + ξ) / (2 - ξ) := by
    unfold twoArtanhHalf; rw [Complex.exp_log (div_ne_zero h2p h2m)]
  have hw1 : ‖exp (twoArtanhHalf ξ) - 1‖ ≤ 1 / 100 := by
    rw [hwe, show (2 + ξ) / (2 - ξ) - 1 = 2 * ξ / (2 - ξ) by field_simp; ring, norm_div, norm_mul,
      Complex.norm_ofNat]
    have a := norm_sub_norm_le (2 : ℂ) ξ
    rw [Complex.norm_ofNat] at a
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hpp : cutoffOneSubAtThreePoints (exp (twoArtanhHalf ξ)) = -ξ := by
    rw [MonopoleEquations.CutoffProfile.cutoffOneSub_eq_neg_localCoordAtOne _ (by unfold cutoffRadius; exact hw1), hXXw]
  have hlgw : smoothRamp P.constants.initialDepth (2 * logNorm (exp (twoArtanhHalf ξ))) = 0 := by
    have a := norm_sub_norm_le (exp (twoArtanhHalf ξ)) 1
    have b := norm_sub_norm_le 1 (exp (twoArtanhHalf ξ))
    rw [norm_sub_rev] at b
    simp only [norm_one] at a b
    have := abs_logNorm_le_of_norm_mem (z := exp (twoArtanhHalf ξ)) (by linarith) (by linarith)
    rw [abs_le] at this
    exact smoothRamp_eq_zero_of_le (by linarith)
  have hbe : P.twists.areaTwist (y.re / P.baseModulus - j) = 0 := by
    apply P.twists.areaTwist_eq_zero
    have e : y.re / P.baseModulus - j = (y - rectangularLatticePoint P.baseModulus j k).re / P.baseModulus := by
      rw [Complex.sub_re, latticePoint_re]; field_simp
    rw [e, abs_div, abs_of_pos hA, div_le_iff₀ hA]
    have := Complex.abs_re_le_norm (y - rectangularLatticePoint P.baseModulus j k)
    linarith
  rw [fibreFactorHorizontalDeck_eq, hw, hlgw, hpp, hbe, unitVector_neg, hξun, ← unitVector_neg]
  simp

end MonopoleEquations.LatticeFibreFactor
