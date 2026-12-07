import MonopoleEquations.CuspNeckDensities.LatticePhaseFormOnNeck
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeFibreFactor
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma exp_ne_neg_one_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : exp w ≠ -1 := by
  intro e
  have h1 : exp (w - π * I) = 1 := by rw [Complex.exp_sub, e, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have him := congrArg Complex.im hn
  simp at him
  have hw' : |w.im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw
  rw [abs_lt] at hw'
  have hpi := Real.pi_gt_three
  rcases le_or_gt 0 n with hn0 | hn0
  · have : (0 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith

lemma localCoordAtOne_ne_zero {w : ℂ} (h1 : w ≠ 1) (h2 : w ≠ -1) : localCoordAtOne w ≠ 0 := by
  unfold localCoordAtOne
  refine div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 h1)) ?_
  intro e; exact h2 (by linear_combination e)

lemma latticePoint_zero_zero (l : ℝ) : rectangularLatticePoint l 0 0 = 0 := by simp [rectangularLatticePoint]

lemma realLatticeIndex_eq_and_mem_latticeNeck_of_onBubbleSide (h : AdmissibilityHypotheses P) {l : ℝ} (hl : P.baseModulus / 2 < l) (j : ℤ) {x : ℂ} (hB : OnBubbleSide P.baseModulus x)
    (hr : |x.re - j * P.baseModulus| < 3 / 4 * P.baseModulus) (hne : exp (P.twistedCoordinate l 1 x - j * l) ≠ 1)
    (hlg : -(3 / 2 * l) < logNorm (localCoordAtOne (exp (P.twistedCoordinate l 1 x - j * l)))) :
    realLatticeIndex P.baseModulus x = j ∧ x ∈ latticeNeck P j (imagLatticeIndex x) := by
  have hl0 := two_thousand_le_baseModulus h
  have hl10 : 10 < l := by linarith
  have hl010 : 10 < P.baseModulus := by linarith
  have hA : 0 < P.baseModulus := by linarith
  have hA' : 0 < l := by linarith
  obtain ⟨hB1, hB2⟩ := hB
  set J := realLatticeIndex P.baseModulus x with hJ
  set K := imagLatticeIndex x with hK
  set z := latticeReduce P.baseModulus x with hz
  have hxz : x = z + rectangularLatticePoint P.baseModulus J K := by simp [hz, latticeReduce, hJ, hK]
  have hzre : z.re = x.re - J * P.baseModulus := latticeReduce_re _ _
  have hzn := Complex.abs_re_le_norm z
  have hjJ : J = j := by
    rw [abs_lt] at hr
    have a : |((J - j : ℤ) : ℝ)| < 1 := by
      rw [abs_lt]; push_cast
      constructor <;> by_contra hc <;> push Not at hc <;> rw [abs_le] at hzn <;> nlinarith [abs_nonneg z.re]
    have : |J - j| < 1 := by exact_mod_cast a
    have := Int.abs_lt_one_iff.1 this
    omega
  refine ⟨hjJ, ?_⟩
  set ζ := localCoordAtOne (exp z) with hζ
  have hsz := (h.twoArtanhHalfProperties.norm_localCoord_exp_bounds z (by linarith)).1
  have hel : Real.exp (-P.baseModulus) ≤ 1 / 1000 := by
    have a := thousand_le_exp_of_le (x := P.baseModulus) (by linarith)
    have b : Real.exp (-P.baseModulus) * Real.exp P.baseModulus = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-P.baseModulus)]
  have hz400 : ‖z‖ < 1 / 400 := by linarith
  have hxc : x - rectangularLatticePoint P.baseModulus j K = z := by rw [hxz, hjJ]; ring
  refine ⟨by rw [hxc]; exact hz400, ?_⟩
  rw [hxc]
  by_contra hc
  push Not at hc
  have hdeck := (h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint l 1 hl10 z J K).1
  have hexp : exp (P.twistedCoordinate l 1 x - j * l) = exp (P.twistedCoordinate l 1 z) := by
    rw [hxz, hdeck, ← hjJ]; simp only [rectangularLatticePoint]
    rw [show P.twistedCoordinate l 1 z + (J * l + K * (2 * π * I)) - J * l = P.twistedCoordinate l 1 z + K * (2 * π * I) by ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp] at hne hlg
  have hWn : ‖P.twistedCoordinate l 1 z‖ < 1 := by
    have := ((h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint l 1 hl10 z 0 0).2.2.2.2.2.2).1
    simp only [latticePoint_zero_zero, sub_zero] at this
    exact this (by linarith)
  set ζ' := localCoordAtOne (exp (P.twistedCoordinate l 1 z)) with hζ'
  have hζ'0 : ζ' ≠ 0 := localCoordAtOne_ne_zero hne (exp_ne_neg_one_of_norm_lt_one hWn)
  have hζ'n : Real.exp (-(3 / 2 * l)) < ‖ζ'‖ := by
    unfold logNorm at hlg
    exact (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hζ'0)).1 hlg
  set η' : ℂ := (Real.exp (2 * l) : ℂ) * ζ' with hη'
  have hη'n : Real.exp (l / 2) < ‖η'‖ := by
    rw [hη', norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have e : Real.exp (2 * l) * Real.exp (-(3 / 2 * l)) = Real.exp (l / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [← e]; exact mul_lt_mul_of_pos_left hζ'n (Real.exp_pos _)
  have hel2 : 1000 ≤ Real.exp (l / 2) := thousand_le_exp_of_le (by linarith)
  have htw := (h.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate l 1 hl10 z).1 (by linarith)
  obtain ⟨-, hXX⟩ := (h.modulusChangeSpec.map_near_latticePoint P.baseModulus l hl010 hl10 z 0 0).2 (by simp only [latticePoint_zero_zero, sub_zero]; linarith)
  simp only [latticePoint_zero_zero, sub_zero] at hXX
  have hrad : radialNeckMap P.profile P.profileInv P.baseModulus l ζ = ζ * Real.exp (2 * P.baseModulus - 2 * l) := by
    apply radialNeckRescale_eq_mul_of_norm_le h hA hA'
    refine hc.trans (Real.exp_le_exp.2 ?_)
    have : P.baseModulus / 2 ≤ min P.baseModulus l := le_min (by linarith) (by linarith)
    linarith
  set η : ℂ := (Real.exp (2 * P.baseModulus) : ℂ) * ζ with hη
  have hvN : twistCoordOfLog l (P.modulusChange P.baseModulus l z) = twistCoordinate η := by
    show twistCoordinate ((Real.exp (2 * l) : ℂ) * localCoordAtOne (exp (P.modulusChange P.baseModulus l z))) = _
    rw [hXX, hrad, hη]
    congr 1
    rw [mul_comm (ζ : ℂ), ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf
  have hvv : twistCoordinate η' = twistCoordinate η * exp (((1 : ℝ) * P.twists.radialTwist (logNorm (twistCoordinate η)) : ℝ) * I) := by
    have : twistCoordOfLog l (P.twistedCoordinate l 1 z) = twistCoordinate η' := rfl
    rw [← this, htw, hvN]; rfl
  have hηn : ‖η‖ ≤ Real.exp (P.baseModulus / 8) := by
    rw [hη, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have e : Real.exp (2 * P.baseModulus) * Real.exp (-(2 * P.baseModulus) + P.baseModulus / 8) = Real.exp (P.baseModulus / 8) := by
      rw [← Real.exp_add]; ring_nf
    rw [← e]; exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
  have hlt : Real.exp (P.baseModulus / 8) < Real.exp (l / 2) := Real.exp_lt_exp.2 (by linarith)
  have h2η' := (norm_twistCoordinate_sub_one_le_of_le_norm (η := η') (by linarith)).1
  have hinv := eq_one_add_twistCoordinate_div h2η'
  set v := twistCoordinate η with hv
  rcases le_or_gt |logNorm v| 1 with hlv | hlv
  · have hbt : P.twists.radialTwist (logNorm v) = 0 := P.twists.radialTwist_eq_zero _ hlv
    rw [hbt] at hvv
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hvv
    rw [hvv] at hinv
    by_cases h2η : 2 * η + 1 = 0
    · have hv0 : v = 0 := by rw [hv]; unfold twistCoordinate; rw [h2η, div_zero]
      rw [hv0] at hinv
      have : ‖η'‖ = 1 / 2 := by rw [hinv]; norm_num
      linarith
    · rw [← eq_one_add_twistCoordinate_div h2η] at hinv
      rw [hinv] at hη'n
      linarith
  · have hv0 : v ≠ 0 := by intro e; rw [e] at hlv; simp [logNorm] at hlv; linarith
    set v' := twistCoordinate η' with hv'
    have hv'n : ‖v'‖ = ‖v‖ := by
      rw [hvv, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hn1 : ‖1 + v'‖ ≤ 1 + ‖v‖ := by rw [← hv'n]; simpa using norm_add_le (1 : ℂ) v'
    have hn2 : |1 - ‖v‖| ≤ ‖1 - v'‖ := by
      rw [← hv'n]; simpa using abs_norm_sub_norm_le (1 : ℂ) v'
    have hq : ‖η'‖ * (2 * ‖1 - v'‖) = ‖1 + v'‖ := by
      have h1v : 1 - v' ≠ 0 := by
        intro e; rw [e, mul_zero, div_zero] at hinv; rw [hinv, norm_zero] at hη'n; linarith
      conv_lhs => rw [hinv]
      rw [norm_div, norm_mul, Complex.norm_ofNat]
      field_simp [norm_ne_zero_iff.2 h1v]
    have he1 := Real.exp_one_gt_d9
    have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
    unfold logNorm at hlv
    rcases lt_abs.1 hlv with hl1 | hl1
    · have : Real.exp 1 < ‖v‖ := (Real.lt_log_iff_exp_lt hvp).1 hl1
      rw [abs_of_neg (by linarith)] at hn2
      nlinarith [norm_nonneg η']
    · have : ‖v‖ < Real.exp (-1) := (Real.log_lt_iff_lt_exp hvp).1 (by linarith)
      have : Real.exp (-1) < 1 / 2 := by
        have b : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (-1)]
      rw [abs_of_pos (by linarith)] at hn2
      nlinarith [norm_nonneg η']

end MonopoleEquations.LatticeFibreFactor
