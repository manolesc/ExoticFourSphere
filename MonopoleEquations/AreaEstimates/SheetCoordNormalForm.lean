import MonopoleEquations.AreaEstimates.GluingHypotheses
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SheetCoordNormalForm
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable (P : LengthIndependentData) (g : GluingData)

theorem eventually_mem_sheetRegion (hL : 10 < g.depth) (j : ℤ) (z : ℂ) (hz : z ∈ g.sheetRegion j) : ∀ᶠ y in 𝓝 z, y ∈ g.sheetRegion j := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hc : Continuous fun y : ℂ => exp (y - j * g.depth) := by fun_prop
  have e1 : ∀ᶠ y in 𝓝 z, |y.re - j * g.depth| < 3 / 5 * g.depth := by
    have : Continuous fun y : ℂ => |y.re - j * g.depth| := by fun_prop
    exact (this.tendsto z).eventually_lt_const h1
  have e3 : ∀ᶠ y in 𝓝 z, exp (y - j * g.depth) ≠ 1 := hc.continuousAt.eventually_ne h3
  have e2 : ∀ᶠ y in 𝓝 z, -(6 / 5 * g.depth) < logNorm (localCoordAtOne (exp (y - j * g.depth))) := by
    by_cases hm : exp (z - j * g.depth) = -1
    · have hc2 : Continuous fun y : ℂ => ‖exp (y - j * g.depth) + 1‖ := by fun_prop
      have : ∀ᶠ y in 𝓝 z, ‖exp (y - j * g.depth) + 1‖ < 1 :=
        (hc2.tendsto z).eventually_lt_const (by simp [hm])
      filter_upwards [this] with y hy
      have : 0 ≤ logNorm (localCoordAtOne (exp (y - j * g.depth))) := by
        by_cases hw : exp (y - j * g.depth) + 1 = 0
        · simp [logNorm, localCoordAtOne, hw]
        · unfold logNorm localCoordAtOne
          apply Real.log_nonneg
          rw [norm_div, norm_mul, le_div_iff₀ (norm_pos_iff.mpr hw)]
          have h4 : 2 ≤ ‖exp (y - j * g.depth) - 1‖ + ‖exp (y - j * g.depth) + 1‖ := by
            have := norm_sub_le (exp (y - j * g.depth) + 1) (exp (y - j * g.depth) - 1)
            rw [show exp (y - j * g.depth) + 1 - (exp (y - j * g.depth) - 1) = 2 by ring] at this
            simp at this; linarith
          simp only [Complex.norm_ofNat]; nlinarith
      linarith
    · have hw1 : exp (z - j * g.depth) + 1 ≠ 0 := by
        intro h; apply hm; linear_combination h
      have hcont : ContinuousAt (fun y : ℂ => logNorm (localCoordAtOne (exp (y - j * g.depth)))) z := by
        unfold logNorm localCoordAtOne
        refine ContinuousAt.log ?_ ?_
        · exact ContinuousAt.norm (ContinuousAt.div (by fun_prop) (by fun_prop) hw1)
        · rw [norm_ne_zero_iff]
          exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h3)) hw1
      exact hcont.tendsto.eventually_const_lt h2
  filter_upwards [e1, e2, e3] with y a b c using ⟨a, b, c⟩

theorem realLatticeIndex_eq_of_mem_sheetRegion (hL : 10 < g.depth) (j : ℤ) (y : ℂ) (hy : y ∈ g.sheetRegion j) (h : ‖latticeReduce g.depth y‖ < 1 / 2) :
    realLatticeIndex g.depth y = j := by
  obtain ⟨h1, -, -⟩ := hy
  have hre : (latticeReduce g.depth y).re = y.re - (realLatticeIndex g.depth y : ℝ) * g.depth := by simp [latticeReduce, rectangularLatticePoint]
  have h2 : |(latticeReduce g.depth y).re| < 1 / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm _) h
  rw [hre] at h2
  have key : ((realLatticeIndex g.depth y - j : ℤ) : ℝ) * g.depth = (y.re - j * g.depth) - (y.re - realLatticeIndex g.depth y * g.depth) := by
    push_cast; ring
  have a1 := abs_lt.mp h1
  have a2 := abs_lt.mp h2
  rcases lt_trichotomy (realLatticeIndex g.depth y - j) 0 with hm | hm | hm
  · have hm' : ((realLatticeIndex g.depth y - j : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : realLatticeIndex g.depth y - j ≤ -1)
    nlinarith
  · omega
  · have hm' : (1 : ℝ) ≤ ((realLatticeIndex g.depth y - j : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ realLatticeIndex g.depth y - j)
    nlinarith

theorem exp_latticeReduce_eq_of_mem_sheetRegion (hL : 10 < g.depth) (j : ℤ) (y : ℂ) (hy : y ∈ g.sheetRegion j) (h : ‖latticeReduce g.depth y‖ < 1 / 2) :
    exp (latticeReduce g.depth y) = exp (y - j * g.depth) := by
  have hj := realLatticeIndex_eq_of_mem_sheetRegion g hL j y hy h
  simp only [latticeReduce, rectangularLatticePoint, hj]
  rw [show y - ((j : ℂ) * (g.depth : ℂ) + (imagLatticeIndex y : ℂ) * (2 * (π : ℂ) * I)) =
    (y - (j : ℂ) * (g.depth : ℂ)) - (imagLatticeIndex y : ℂ) * (2 * (π : ℂ) * I) by ring, Complex.exp_sub,
    Complex.exp_int_mul_two_pi_mul_I, div_one]

theorem latticeTransplant_scaledBubbleTwist_eq_self (hTw : BubbleTwistProperties) (hAth : TwoArtanhHalfProperties) (hL : 10 < g.depth) (j : ℤ) (y : ℂ) (hy : y ∈ g.sheetRegion j) :
    latticeTransplant g.depth (scaledBubbleTwist P.twists.radialTwist g.depth 1) y = y := by
  unfold latticeTransplant
  split_ifs with h
  · have he := exp_latticeReduce_eq_of_mem_sheetRegion g hL j y hy h
    have hr : latticeReduce g.depth y = y - rectangularLatticePoint g.depth (realLatticeIndex g.depth y) (imagLatticeIndex y) := rfl
    obtain ⟨-, h2, h3⟩ := hy
    rw [← he] at h2 h3
    have hr0 : latticeReduce g.depth y ≠ 0 := by
      intro h0; apply h3; rw [h0, Complex.exp_zero]
    have hsz := (hAth.norm_localCoord_exp_bounds (latticeReduce g.depth y) (by linarith)).1
    have hζ0 : 0 < ‖localCoordAtOne (exp (latticeReduce g.depth y))‖ := by
      have := norm_pos_iff.mpr hr0; linarith
    have hζ : Real.exp (-(6 / 5 * g.depth)) < ‖localCoordAtOne (exp (latticeReduce g.depth y))‖ := by
      unfold logNorm at h2; exact (Real.lt_log_iff_exp_lt hζ0).mp h2
    have h3' : 3 ≤ ‖((Real.exp (2 * g.depth) : ℝ) : ℂ) * localCoordAtOne (exp (latticeReduce g.depth y))‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have e1 : Real.exp (2 * g.depth) * Real.exp (-(6 / 5 * g.depth)) = Real.exp (4 / 5 * g.depth) := by
        rw [← Real.exp_add]; ring_nf
      have e2 : 3 ≤ Real.exp (4 / 5 * g.depth) := by have := Real.add_one_le_exp (4 / 5 * g.depth); linarith
      nlinarith [Real.exp_pos (2 * g.depth)]
    obtain ⟨-, -, htw⟩ := hTw P.twists
    have ht := (htw 1 (((Real.exp (2 * g.depth) : ℝ) : ℂ) * localCoordAtOne (exp (latticeReduce g.depth y)))).2.2.1 h3'
    simp only [scaledBubbleTwist, ht]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show -(2 * g.depth) + 2 * g.depth = 0 by ring,
      Real.exp_zero, Complex.ofReal_one, one_mul, (hAth.twoArtanhHalf_localCoord_exp (latticeReduce g.depth y) (by linarith)).1, hr]
    ring
  · rfl

theorem abs_periodicNeckRescale_lt (hNk : NeckRescalingFamilyProperties) (hG : IsNeckCoordinate P.profile P.profileInv) (hl0 : 10 < P.baseModulus) (hll : P.baseModulus ≤ g.depth) (x : ℝ)
    (hx : |x| < 3 / 5 * g.depth) : |periodicNeckRescale P.profile P.profileInv g.depth P.baseModulus x| < 3 / 4 * P.baseModulus := by
  obtain ⟨-, -, -, -, H⟩ := hNk P.profile P.profileInv hG
  have hL0 : 0 < g.depth := by linarith
  have hl0' : 0 < P.baseModulus := by linarith
  obtain ⟨-, H2, -⟩ := H g.depth P.baseModulus hL0 hl0'
  have hmin : 0 < min g.depth P.baseModulus := lt_min hL0 hl0'
  have hmono : StrictMono (lineNeckRescale P.profile P.profileInv g.depth P.baseModulus) :=
    strictMono_of_deriv_pos fun x => (H2 x).2.2.1
  have key : ∀ x, 0 ≤ x → x < 3 / 5 * g.depth → |periodicNeckRescale P.profile P.profileInv g.depth P.baseModulus x| < 3 / 4 * P.baseModulus := by
    intro x hx0 hx1
    obtain ⟨-, -, -, -, -, -, -, -, -, hPR, -⟩ := H2 x
    rw [hPR (by linarith) (by linarith)]
    have h0 : lineNeckRescale P.profile P.profileInv g.depth P.baseModulus 0 = 0 := by simp [lineNeckRescale]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hup⟩ := H2 (3 / 5 * g.depth)
    have hup' := hup hll (by positivity) (by linarith)
    have e : 3 / 5 * g.depth / g.depth - 1 / 2 = 1 / 10 := by field_simp; ring
    rw [e, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10), abs_le] at hup'
    have hup2 : lineNeckRescale P.profile P.profileInv g.depth P.baseModulus (3 / 5 * g.depth) ≤ 6 / 10 * P.baseModulus := by
      have := hup'.2
      have h' : lineNeckRescale P.profile P.profileInv g.depth P.baseModulus (3 / 5 * g.depth) / P.baseModulus ≤ 6 / 10 := by linarith
      rwa [div_le_iff₀ hl0'] at h'
    have a := hmono.monotone hx0
    have b := hmono hx1
    rw [h0] at a
    rw [abs_lt]; constructor <;> linarith
  rcases le_total 0 x with h | h
  · exact key x h (abs_lt.mp hx).2
  · obtain ⟨-, -, -, -, -, hodd, -⟩ := H2 x
    have := key (-x) (by linarith) (by linarith [(abs_lt.mp hx).1])
    rw [hodd, abs_neg] at this
    exact this

theorem re_modulusChange_of_mem_sheetRegion (hNk : NeckRescalingFamilyProperties) (hT : P.GluingHypotheses g) (hl0 : 10 < P.baseModulus) (hll : P.baseModulus ≤ g.depth) (j : ℤ) (y : ℂ)
    (hy : y ∈ g.sheetRegion j) : |(P.modulusChange g.depth P.baseModulus y).re - j * P.baseModulus| < 3 / 4 * P.baseModulus ∧
      P.twists.areaTwist ((P.modulusChange g.depth P.baseModulus y).re / P.baseModulus - j) = g.twists.areaTwist (g.areaCoord (y.re - j * g.depth)) := by
  have hL : 10 < g.depth := by linarith
  have hl0' : 0 < P.baseModulus := by linarith
  have hspec := hT.standardHypotheses.modulusChangeSpec
  rcases lt_or_ge (‖latticeReduce g.depth y‖) (1 / 10) with h | h
  · have hj := realLatticeIndex_eq_of_mem_sheetRegion g hL j y hy (by linarith)
    have hr : ‖y - rectangularLatticePoint g.depth j (imagLatticeIndex y)‖ < 1 := by
      have : latticeReduce g.depth y = y - rectangularLatticePoint g.depth j (imagLatticeIndex y) := by simp only [latticeReduce, hj]
      rw [← this]; linarith
    have hN := ((hspec.map_near_latticePoint g.depth P.baseModulus hL hl0 y j (imagLatticeIndex y)).1.mp hr)
    have hre : |(P.modulusChange g.depth P.baseModulus y).re - j * P.baseModulus| < 1 := by
      have := lt_of_le_of_lt (Complex.abs_re_le_norm _) hN
      simpa [rectangularLatticePoint] using this
    refine ⟨by linarith, ?_⟩
    have hs : |y.re - j * g.depth| ≤ 1 := by
      have e : (latticeReduce g.depth y).re = y.re - j * g.depth := by simp [latticeReduce, rectangularLatticePoint, hj]
      have := Complex.abs_re_le_norm (latticeReduce g.depth y)
      rw [e] at this; linarith
    rw [g.twists.areaTwist_eq_zero _ (g.abs_areaCoord_le_of_abs_le_one _ hs), P.twists.areaTwist_eq_zero]
    have e : (P.modulusChange g.depth P.baseModulus y).re / P.baseModulus - j = ((P.modulusChange g.depth P.baseModulus y).re - j * P.baseModulus) / P.baseModulus := by
      field_simp
    rw [e, abs_div, abs_of_pos hl0', div_le_iff₀ hl0']
    linarith
  · obtain ⟨hf, -⟩ := hspec.eq_stripNeckRescale_of_far g.depth P.baseModulus hL hl0 y h
    have hG := hT.standardHypotheses.isAdmissible.isNeckCoordinate
    obtain ⟨-, -, -, -, H⟩ := hNk P.profile P.profileInv hG
    obtain ⟨-, H2, -⟩ := H g.depth P.baseModulus (by linarith) hl0'
    obtain ⟨-, -, -, -, -, -, hper, -⟩ := H2 (y.re - j * g.depth)
    have hre : (P.modulusChange g.depth P.baseModulus y).re - j * P.baseModulus = periodicNeckRescale P.profile P.profileInv g.depth P.baseModulus (y.re - j * g.depth) := by
      have hp := hper j
      rw [sub_add_cancel] at hp
      rw [hf]; simp only [stripNeckRescale, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
      linarith
    refine ⟨by rw [hre]; exact abs_periodicNeckRescale_lt P g hNk hG hl0 hll _ hy.1, ?_⟩
    rw [hT.twists_eq, hT.areaCoord_eq]
    congr 1
    unfold LengthIndependentData.normalizedScale
    rw [← hre]
    field_simp

theorem lengthFamily_baseData_zero (hP : P.PathParameterBounds g.depth) (hT : P.GluingHypotheses g) :
    ((P.lengthFamily g).baseData 0).coord = (fun y => P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus y)) ∧
    ((P.lengthFamily g).baseData 0).logDensity = (fun y => initialDensity P.constants g.depth (scaleParameter P.constants g.depth) (P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus y))) ∧
    ((P.lengthFamily g).baseData 0).phaseDifferential = fun y => (P.latticePhaseForm g.depth (P.modulusChange g.depth P.baseModulus y)).comp (fderiv ℝ (P.modulusChange g.depth P.baseModulus) y) := by
  have hAB := hP.collarLength_spec
  have htau := hP.rampTime_spec
  have htm := hP.scaleParameter_spec
  have ht0 := (htau 0).1 le_rfl
  have hl := (htau 0).2.2.2.2
  have hd1 := htm.2.2.2.1
  have hB := (hAB 0).2.2.2.1 (by unfold LengthIndependentData.totalDepth; linarith)
  have hτ : P.shiftedDepth g.depth 0 ≤ -2 := by rw [ht0]; linarith
  have hw := hT.standardHypotheses.coordinateFamilySpec
  refine ⟨?_, ?_, ?_⟩
  · funext y
    simp only [LengthIndependentData.lengthFamily, pullback, LengthIndependentData.fibreData, Function.comp]
    rw [(hw.complexCoordinate_eq_of_small_time _ _ (by rw [hB]; linarith) _).1 (by linarith), hl]
  · funext y
    simp only [LengthIndependentData.lengthFamily, pullback, LengthIndependentData.fibreData, Function.comp, LengthIndependentData.density]
    have hs1 : smoothStep (P.shiftedDepth g.depth 0 - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hs1, hl]
    ring
  · funext y
    simp only [LengthIndependentData.lengthFamily, pullback, LengthIndependentData.fibreData, LengthIndependentData.phaseForm]
    have hs1 : smoothStep (P.shiftedDepth g.depth 0) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hs1, hl]
    simp

theorem sheetCoordNormalForm_lengthFamily (hNk : NeckRescalingFamilyProperties) (hTw : BubbleTwistProperties) (hAth : TwoArtanhHalfProperties) (hT : P.GluingHypotheses g) (hP : P.PathParameterBounds g.depth)
    (hD : P.CoordinateCorrespondence g) (C : ℝ) : MonopoleEquations.BubbleGluing.BaseGeometryConditions.SheetCoordNormalForm P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C := by
  intro j z hz
  have hl0 : 10 < P.baseModulus := hP.scaleParameter_spec.2.2.2.2.1
  have hll : P.baseModulus ≤ g.depth := hP.scaleParameter_spec.2.2.2.2.2
  have hL : 10 < g.depth := by linarith
  have hW : ∀ y ∈ g.sheetRegion j, P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus y) = y := fun y hy => by
    rw [hD.twistedCoordinate_modulusChange]; exact latticeTransplant_scaledBubbleTwist_eq_self P g hTw hAth hL j y hy
  have hNs : ContDiff ℝ ∞ (P.modulusChange g.depth P.baseModulus) := hD.contDiff_modulusChange.1
  have hE : ∀ y ∈ g.sheetRegion j, IsSmoothNear (P.fibreFactorHorizontalDeck g.depth j) (P.modulusChange g.depth P.baseModulus y) ∧ P.fibreFactorHorizontalDeck g.depth j (P.modulusChange g.depth P.baseModulus y) ≠ 0 ∧
      P.latticePhaseForm g.depth (P.modulusChange g.depth P.baseModulus y) = LengthIndependentData.logDerivative (P.fibreFactorHorizontalDeck g.depth j) (P.modulusChange g.depth P.baseModulus y) -
        (j : ℂ) • fderiv ℝ (P.twistedCoordinate g.depth 1) (P.modulusChange g.depth P.baseModulus y) := by
    intro y hy
    have hw := hW y hy
    refine hT.standardHypotheses.phaseFormProperties.latticePhaseForm_eq_logDerivative_horizontalDeck g.depth j (by linarith) _ (re_modulusChange_of_mem_sheetRegion P g hNk hT hl0 hll j y hy).1 ?_ ?_
    · rw [hw]; exact hy.2.2
    · rw [hw]; linarith [hy.2.1]
  have hfC : ∀ y ∈ g.sheetRegion j, ContDiffAt ℝ ∞ (fun y => P.fibreFactorHorizontalDeck g.depth j (P.modulusChange g.depth P.baseModulus y)) y := fun y hy =>
    ((hE y hy).1.self_of_nhds).comp y hNs.contDiffAt
  have hev := eventually_mem_sheetRegion g hL j z hz
  set f : ℂ → ℂ := fun y => P.fibreFactorHorizontalDeck g.depth j (P.modulusChange g.depth P.baseModulus y) with hf_def
  have hfz : f z ≠ 0 := (hE z hz).2.1
  have hslit : ∀ᶠ y in 𝓝 z, f y * (f z)⁻¹ ∈ slitPlane := by
    have : ContinuousAt (fun y => f y * (f z)⁻¹) z := (hfC z hz).continuousAt.mul continuousAt_const
    have h1 : f z * (f z)⁻¹ ∈ slitPlane := by rw [mul_inv_cancel₀ hfz]; exact one_mem_slitPlane
    exact this.preimage_mem_nhds (isOpen_slitPlane.mem_nhds h1)
  set ph : ℂ → ℂ := fun y => Complex.log (f y * (f z)⁻¹) + Complex.log (f z) with hph_def
  have hphC : ∀ y, y ∈ g.sheetRegion j → f y * (f z)⁻¹ ∈ slitPlane → ContDiffAt ℝ ∞ ph y := by
    intro y hy hs
    have := ((Complex.contDiffAt_log hs).restrict_scalars ℝ).comp y ((hfC y hy).mul contDiffAt_const)
    exact this.add contDiffAt_const
  have hphD : ∀ y, y ∈ g.sheetRegion j → f y * (f z)⁻¹ ∈ slitPlane →
      fderiv ℝ ph y = (f y)⁻¹ • fderiv ℝ f y := by
    intro y hy hs
    have hf := ((hfC y hy).differentiableAt (by simp)).hasFDerivAt
    have h1 := (Complex.hasDerivAt_log hs).comp_hasFDerivAt y (hf.mul_const (f z)⁻¹)
    have h2 : HasFDerivAt ph _ y := h1.add_const (Complex.log (f z))
    rw [h2.fderiv, smul_smul, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ hfz, mul_one]
  have hW0d : ∀ x, DifferentiableAt ℝ (P.twistedCoordinate g.depth 1) x := by
    obtain ⟨g', hd⟩ := hT.standardHypotheses.coordinateFamilySpec.isSmoothDiffeoFamily_twistedCoordinate
    intro x
    have hO : {p : ℝ × ℝ | 10 < p.1} ×ˢ (univ : Set ℂ) ∈ 𝓝 ((g.depth, (1 : ℝ)), x) :=
      prod_mem_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds hL) univ_mem
    have h1 := hd.contDiffOn_map.contDiffAt hO
    have h2 : ContDiffAt ℝ ∞ (fun x : ℂ => ((g.depth, (1 : ℝ)), x)) x := contDiffAt_const.prodMk contDiffAt_id
    exact (h1.comp x h2).differentiableAt (by simp)
  obtain ⟨hZ, hU, hα⟩ := lengthFamily_baseData_zero P g hP hT
  have hd : ∀ w, deriv (fun w : ℂ => exp (w - j * g.depth)) w = exp (w - j * g.depth) := fun w => by
    have := ((hasDerivAt_id w).sub_const ((j : ℂ) * g.depth)).cexp
    have h2 := this.deriv
    simp only [id, mul_one] at h2
    exact h2
  refine ⟨ph, ?_, ?_, ?_⟩
  · filter_upwards [hev, hslit] with y hy hs using hphC y hy hs
  · filter_upwards [hev] with y hy
    have hfy := (hE y hy).2.1
    rw [hph_def]; dsimp only
    rw [Complex.exp_add, Complex.exp_log (mul_ne_zero hfy (inv_ne_zero hfz)), Complex.exp_log hfz, mul_assoc,
      inv_mul_cancel₀ hfz, mul_one]
    simp only [LengthIndependentData.fibreFactorHorizontalDeck, hW y hy]
    rw [(re_modulusChange_of_mem_sheetRegion P g hNk hT hl0 hll j y hy).2]
  · refine ⟨fun w => exp (w - j * g.depth), fun w => (j : ℂ) * w, by fun_prop, ?_, by fun_prop,
      Eventually.of_forall fun _ => contDiffAt_id, ?_⟩
    · rw [hd]; exact Complex.exp_ne_zero _
    filter_upwards [hev, hslit, hev.eventually_nhds] with y hy hs hy'
    have hZy : ((P.lengthFamily g).baseData 0).coord y = y := by rw [hZ]; exact hW y hy
    refine ⟨?_, ?_, ?_⟩
    · simp only [id, hZy]
    · simp only [id]
      rw [hZy, hd, hU]
      dsimp only
      rw [hW y hy]
      have hlg : logNorm (exp (y - j * g.depth)) = y.re - j * g.depth := by simp [logNorm, Complex.norm_exp]
      rw [hlg]
      have hy2 : y = (y - j * g.depth) + rectangularLatticePoint g.depth j 0 := by simp [rectangularLatticePoint]
      have hre : (y - j * g.depth).re = y.re - j * g.depth := by simp
      conv_rhs => rw [hy2]
      rw [hT.standardHypotheses.initialDensityProperties.initialDensity_add_latticePoint g.depth _ (by linarith), hT.standardHypotheses.initialDensityProperties.initialDensity_eq_basePotential_add_two_mul_re g.depth _ (by linarith) _ ?_ hy.2.2
        (by linarith [hy.2.1]), hP.scaleParameter_spec.2.1, hre]
      rw [hre]; linarith [hy.1]
    · show (fderiv ℝ ph (id y)).comp (fderiv ℝ id y) =
        ((P.lengthFamily g).baseData 0).phaseDifferential y + fderiv ℝ ((fun w => (j : ℂ) * w) ∘ ((P.lengthFamily g).baseData 0).coord) y
      rw [hα, hZ]
      simp only [id, fderiv_id, ContinuousLinearMap.comp_id]
      rw [hphD y hy hs]
      have hloc : (fun w => P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus w)) =ᶠ[𝓝 y] id := by
        filter_upwards [hy'] with w hw using hW w hw
      have e1 : fderiv ℝ ((fun w => (j : ℂ) * w) ∘ fun w => P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus w)) y =
          (j : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
        have : ((fun w => (j : ℂ) * w) ∘ fun w => P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus w)) =ᶠ[𝓝 y]
            fun w => (j : ℂ) * w := by
          filter_upwards [hloc] with w hw
          simp only [Function.comp, hw, id]
        rw [this.fderiv_eq]
        exact ((hasFDerivAt_id y).const_mul (j : ℂ)).fderiv
      have e2 : (fderiv ℝ (P.twistedCoordinate g.depth 1) (P.modulusChange g.depth P.baseModulus y)).comp (fderiv ℝ (P.modulusChange g.depth P.baseModulus) y) =
          ContinuousLinearMap.id ℝ ℂ := by
        rw [← fderiv_comp y (hW0d _) (hNs.differentiable (by simp) y)]
        have : (P.twistedCoordinate g.depth 1 ∘ P.modulusChange g.depth P.baseModulus) =ᶠ[𝓝 y] id := hloc
        rw [this.fderiv_eq, fderiv_id]
      have e3 : fderiv ℝ f y =
          (fderiv ℝ (P.fibreFactorHorizontalDeck g.depth j) (P.modulusChange g.depth P.baseModulus y)).comp (fderiv ℝ (P.modulusChange g.depth P.baseModulus) y) :=
        fderiv_comp y ((hE y hy).1.self_of_nhds.differentiableAt (by simp)) (hNs.differentiable (by simp) y)
      rw [e1, (hE y hy).2.2, ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp, e2, LengthIndependentData.logDerivative,
        ContinuousLinearMap.smul_comp, ← e3, sub_add_cancel]

end MonopoleEquations.SheetCoordNormalForm

namespace MonopoleEquations.SurfaceDegenerationHypotheses

theorem sheetNormalForm_of_depthParameterHypotheses [Fact DepthParameterHypotheses] [Fact GluingDictionary] [Fact NeckRescalingFamilyProperties] [Fact BubbleTwistProperties] [Fact TwoArtanhHalfProperties] : SheetNormalForm := by
  intro P g hT C
  exact SheetCoordNormalForm.sheetCoordNormalForm_lengthFamily P g (Fact.out : NeckRescalingFamilyProperties) (Fact.out : BubbleTwistProperties) (Fact.out : TwoArtanhHalfProperties) hT
    ((Fact.out : DepthParameterHypotheses) P g hT) ((Fact.out : GluingDictionary) P g hT) C

instance instFactSheetNormalForm [Fact DepthParameterHypotheses] [Fact GluingDictionary] [Fact NeckRescalingFamilyProperties]
    [Fact BubbleTwistProperties] [Fact TwoArtanhHalfProperties] : Fact SheetNormalForm := ⟨sheetNormalForm_of_depthParameterHypotheses⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
