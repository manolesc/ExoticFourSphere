import MonopoleEquations.ChartVolumeGradientBounds.BubbleGluingConditions
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace TerminalTimeFunctionGradient

def TerminalNumericalBounds (a : DeformationData) : Prop :=
  0 < a.radiusOffset - 5 * a.constant ∧ 1 ≤ a.depth ∧ 4 * π * a.depth ^ (1 / 5 : ℝ) * Real.exp a.defaultRadius ≤ a.depth

lemma eventually_atTop_mul_rpow_exp_le (C R : ℝ) : ∀ᶠ R₁ in atTop, ∀ᶠ L in atTop,
    0 < R₁ - 5 * C ∧ 1 ≤ L ∧ 4 * π * L ^ (1 / 5 : ℝ) * Real.exp (R₁ + C * (R + 3) + 10) ≤ L := by
  filter_upwards [eventually_gt_atTop (5 * C)] with R₁ hR₁
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).eventually_ge_atTop
    (4 * π * Real.exp (R₁ + C * (R + 3) + 10))
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht] with L hL hL'
  refine ⟨by linarith, hL, ?_⟩
  have hL0 : 0 < L := by linarith
  have h15 : 0 ≤ L ^ (1 / 5 : ℝ) := Real.rpow_nonneg hL0.le _
  calc 4 * π * L ^ (1 / 5 : ℝ) * Real.exp (R₁ + C * (R + 3) + 10)
      = L ^ (1 / 5 : ℝ) * (4 * π * Real.exp (R₁ + C * (R + 3) + 10)) := by ring
    _ ≤ L ^ (1 / 5 : ℝ) * L ^ (4 / 5 : ℝ) := by gcongr
    _ = L := by rw [← Real.rpow_add hL0]; norm_num

lemma secondComplexCoord_geometricChart (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (x : RealFourSpace) :
    secondComplexCoordinate (geometricChart c g be S cW y x) = secondComplexCoordinate x := by
  simp [secondComplexCoordinate, realFourSpaceToComplexPair, geometricChart]

lemma continuous_secondComplexCoord : Continuous secondComplexCoordinate := by
  have h : secondComplexCoordinate = fun x : RealFourSpace => ((x 2 : ℝ) : ℂ) + ((x 3 : ℝ) : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [secondComplexCoordinate, realFourSpaceToComplexPair]
  rw [h]; fun_prop

lemma le_sin_two_mul {v : ℝ} (h0 : 0 < v) (h1 : v < 11 * π / 40) : v ≤ Real.sin (2 * v) := by
  have hp := Real.pi_gt_three
  have hp' := Real.pi_lt_d2
  by_cases h : 2 * v ≤ π / 2
  · have := Real.mul_le_sin (by linarith : (0 : ℝ) ≤ 2 * v) h
    have : v ≤ 2 / π * (2 * v) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; nlinarith
    linarith
  · push Not at h
    rw [← Real.sin_pi_sub]
    have := Real.mul_le_sin (by linarith : (0 : ℝ) ≤ π - 2 * v) (by linarith)
    have : v ≤ 2 / π * (π - 2 * v) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; nlinarith
    linarith

lemma tan_le_two_mul {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ π / 3) : Real.tan v ≤ 2 * v := by
  have hc : 1 / 2 ≤ Real.cos v := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
  have := Real.sin_le h0
  have := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  nlinarith

def heightOfLogDepth (M u : ℝ) : ℝ := -Real.log (Real.tan (π * Real.exp u / (2 * M)))

lemma exists_hasDerivAt_heightOfLogDepth_abs_le_two {M u : ℝ} (hM : 0 < M) (hy : Real.exp u / M < 11 / 20) :
    ∃ d, HasDerivAt (heightOfLogDepth M) d u ∧ |d| ≤ 2 := by
  obtain ⟨v, hv⟩ : ∃ v, v = π * Real.exp u / (2 * M) := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; positivity
  have hv1 : v < 11 * π / 40 := by
    have : v = π / 2 * (Real.exp u / M) := by rw [hv]; field_simp
    rw [this]; nlinarith [Real.pi_pos]
  have hp := Real.pi_gt_three
  have hcos : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith)
  have htan : 0 < Real.tan v := by rw [Real.tan_eq_sin_div_cos]; positivity
  have hdv : HasDerivAt (fun u => π * Real.exp u / (2 * M)) (π * Real.exp u / (2 * M)) u :=
    ((Real.hasDerivAt_exp u).const_mul π).div_const (2 * M)
  have hcos' : Real.cos (π * Real.exp u / (2 * M)) ≠ 0 := by rw [← hv]; exact hcos.ne'
  have h0 := (Real.hasDerivAt_tan hcos').comp u hdv
  have h1 := h0.log (by rw [Function.comp_apply, ← hv]; exact htan.ne')
  refine ⟨_, h1.neg, ?_⟩
  simp only [Function.comp_apply]
  rw [← hv]
  have e : 1 / Real.cos v ^ 2 * v / Real.tan v = 2 * v / Real.sin (2 * v) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]; field_simp
  have h2 := le_sin_two_mul hv0 hv1
  have hs2 : 0 < Real.sin (2 * v) := by linarith
  rw [abs_neg, e, abs_of_pos (by positivity), div_le_iff₀ hs2]
  linarith

lemma widthAt_neg_one_eq_fullWidth (a : DeformationData) (hyy : a.constantData.widthExponent (-1) = 0) (y : RealFourSpace) : a.constantData.widthAt (-1) y = a.constantData.fullWidth := by
  simp [BubblingData.widthAt, BubblingData.widthOfDepth, hyy]

lemma geometricHeight_neg_one_eq_heightOfLogDepth (a : DeformationData) (hyy : a.constantData.widthExponent (-1) = 0) {y : RealFourSpace} (hpos : 0 < BubblingData.height y) :
    a.geometricHeight (-1) y = heightOfLogDepth a.constantData.fullWidth (Real.log (BubblingData.height y)) := by
  simp only [DeformationData.geometricHeight, heightOfLogDepth, widthAt_neg_one_eq_fullWidth a hyy, Real.exp_log hpos]

lemma logScales_zero_eq_log_height (a : DeformationData) (p : ℝ) (y : RealFourSpace) : a.constantData.logScales p 0 y = Real.log (BubblingData.height y) := rfl

lemma mem_cuspComplement_and_height_bounds_of_mem_gluingRegion (a : DeformationData) (hyy : a.constantData.widthExponent (-1) = 0) (hL0 : 0 ≤ a.constantData.gluing.depth)
    (hbe : ∀ z ∈ a.constantData.gluing.cuspComplement, 0 ≤ a.constantData.baseData.depth z) {y : RealFourSpace} (hy : y ∈ a.constantData.gluingRegion (-1)) :
    secondComplexCoordinate y ∈ a.constantData.gluing.cuspComplement ∧ 0 < BubblingData.height y ∧ BubblingData.height y / a.constantData.fullWidth < 11 / 20 ∧ 0 < a.constantData.fullWidth := by
  obtain ⟨hz, hah, hxx⟩ := hy
  have hpos : 0 < BubblingData.height y := lt_of_le_of_lt (Real.rpow_nonneg hL0 _) hah
  have hb : 0 ≤ a.constantData.baseDepth y := hbe _ hz
  rw [widthAt_neg_one_eq_fullWidth a hyy] at hxx
  have hxx' : BubblingData.height y < 11 / 20 * a.constantData.fullWidth := by
    have : BubblingData.height y ≤ a.constantData.shiftedHeight y := by unfold BubblingData.shiftedHeight; linarith
    linarith
  have hML : 0 < a.constantData.fullWidth := by linarith
  exact ⟨hz, hpos, by rw [div_lt_iff₀ hML]; linarith, hML⟩

lemma exists_hasFDerivAt_geometricHeight_comp_norm_le (a : DeformationData) (hyy : a.constantData.widthExponent (-1) = 0) (hL0 : 0 ≤ a.constantData.gluing.depth)
    (hbe : ∀ z ∈ a.constantData.gluing.cuspComplement, 0 ≤ a.constantData.baseData.depth z) {φ : RealFourSpace → RealFourSpace} {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1)
    (hmap : MapsTo φ (ball 0 1) (a.constantData.gluingRegion (-1)))
    (hcd : ContDiffOn ℝ ∞ (a.constantData.logScales (-1) 0 ∘ φ) (ball 0 1))
    (hder : ‖fderiv ℝ (a.constantData.logScales (-1) 0 ∘ φ) ξ‖ ≤ 1 / 10 ^ 6) :
    ∃ dh : RealFourSpace →L[ℝ] ℝ, HasFDerivAt (fun ξ' => a.geometricHeight (-1) (φ ξ')) dh ξ ∧ ‖dh‖ ≤ 2 / 10 ^ 6 := by
  have hL : HasFDerivAt (a.constantData.logScales (-1) 0 ∘ φ) (fderiv ℝ (a.constantData.logScales (-1) 0 ∘ φ) ξ) ξ :=
    ((hcd.contDiffAt (isOpen_ball.mem_nhds hξ)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨-, hpos, hy, hML⟩ := mem_cuspComplement_and_height_bounds_of_mem_gluingRegion a hyy hL0 hbe (hmap hξ)
  have hy' : Real.exp (Real.log (BubblingData.height (φ ξ))) / a.constantData.fullWidth < 11 / 20 := by rwa [Real.exp_log hpos]
  obtain ⟨d, hd, hd2⟩ := exists_hasDerivAt_heightOfLogDepth_abs_le_two hML hy'
  refine ⟨d • fderiv ℝ (a.constantData.logScales (-1) 0 ∘ φ) ξ, ?_, ?_⟩
  · have h1 := hd.comp_hasFDerivAt ξ hL
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hξ] with ξ' hξ'
    obtain ⟨-, hp', -, -⟩ := mem_cuspComplement_and_height_bounds_of_mem_gluingRegion a hyy hL0 hbe (hmap hξ')
    simp only [Function.comp_apply, logScales_zero_eq_log_height]
    exact geometricHeight_neg_one_eq_heightOfLogDepth a hyy hp'
  · rw [norm_smul, Real.norm_eq_abs]
    calc |d| * ‖fderiv ℝ (a.constantData.logScales (-1) 0 ∘ φ) ξ‖ ≤ 2 * (1 / 10 ^ 6) := by
          gcongr
      _ = 2 / 10 ^ 6 := by ring

lemma le_height_of_geometricHeight_le (a : DeformationData) (hyy : a.constantData.widthExponent (-1) = 0) (hL0 : 0 ≤ a.constantData.gluing.depth)
    (hbe : ∀ z ∈ a.constantData.gluing.cuspComplement, 0 ≤ a.constantData.baseData.depth z) {y : RealFourSpace} (hy : y ∈ a.constantData.gluingRegion (-1)) {Nv : ℝ}
    (h : a.geometricHeight (-1) y ≤ Nv) : a.constantData.fullWidth * Real.exp (-Nv) / π ≤ BubblingData.height y := by
  obtain ⟨-, hpos, hy, hML⟩ := mem_cuspComplement_and_height_bounds_of_mem_gluingRegion a hyy hL0 hbe hy
  have hp := Real.pi_gt_three
  obtain ⟨v, hv⟩ : ∃ v, v = π * BubblingData.height y / (2 * a.constantData.fullWidth) := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; positivity
  have hv1 : v ≤ π / 3 := by
    have : v = π / 2 * (BubblingData.height y / a.constantData.fullWidth) := by rw [hv]; field_simp
    rw [this]; nlinarith [Real.pi_pos]
  have hcos : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith)
  have htan : 0 < Real.tan v := by rw [Real.tan_eq_sin_div_cos]; positivity
  have h' : -Real.log (Real.tan v) ≤ Nv := by
    simp only [DeformationData.geometricHeight, widthAt_neg_one_eq_fullWidth a hyy] at h; rwa [hv]
  have h2 : Real.exp (-Nv) ≤ Real.tan v := by
    rw [← Real.exp_log htan]; exact Real.exp_le_exp.mpr (by linarith)
  have h3 := tan_le_two_mul hv0.le hv1
  have h4 : Real.exp (-Nv) ≤ π * BubblingData.height y / a.constantData.fullWidth := by
    have : 2 * v = π * BubblingData.height y / a.constantData.fullWidth := by rw [hv]; field_simp
    linarith
  rw [div_le_iff₀ Real.pi_pos]
  rw [le_div_iff₀ hML] at h4
  linarith

lemma radius_eq_norm_of_inStrip (a : DeformationData) (h3 : ∀ z ∈ a.constantData.gluing.cuspComplement, ∀ j k j' k', a.InStrip (a.deformationTime + 1) j k z → a.InStrip (a.deformationTime + 1) j' k' z →
      ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (z + a.constantData.gluing.torusLattice j k)).re = ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (z + a.constantData.gluing.torusLattice j' k')).re)
    {y : RealFourSpace} (hy : secondComplexCoordinate y ∈ a.constantData.gluing.cuspComplement) {j k : ℤ} (h : a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate y)) :
    a.radius y = ‖(⟨a.constantData.stripCoord (a.deformationTime + 1) j k y, a.geometricHeight (-1) (a.pathGeometricChart 1 y)⟩ : ℂ)‖ := by
  have hex : ∃ j : ℤ × ℤ, a.InStrip (a.deformationTime + 1) j.1 j.2 (secondComplexCoordinate y) := ⟨(j, k), h⟩
  rw [DeformationData.radius, dif_pos hex]
  have e := h3 _ hy _ _ _ _ hex.choose_spec h
  simp only [BubblingData.stripCoord, secondComplexCoordinate] at e ⊢
  rw [e]

lemma eventually_inStrip (a : DeformationData) {C : ℝ} (hb : BaseGeometry a.constantData.constants a.constantData.gluing a.collar.collarMap a.constantData.baseData C) {σ : ℝ} {j k : ℤ} {F : RealFourSpace → ℂ}
    {ξ : RealFourSpace} (hF : ContinuousAt F ξ) (hz : F ξ ∈ a.constantData.gluing.cuspComplement) (h : a.InStrip σ j k (F ξ)) :
    ∀ᶠ ξ' in 𝓝 ξ, a.InStrip σ j k (F ξ') := by
  have hw : F ξ + a.constantData.gluing.torusLattice j k ∈ a.constantData.gluing.cuspComplement := (hb.lattice_translate_coord_add σ j k _ hz).1
  have h1 : ContinuousAt (fun p : ℝ × ℂ => (a.constantData.baseData.baseData p.1).coord p.2) (σ, F ξ + a.constantData.gluing.torusLattice j k) :=
    hb.contDiffOn_coord.continuousOn.continuousAt (prod_mem_nhds univ_mem (hb.isOpen_cuspComplement.mem_nhds hw))
  have h2 : ContinuousAt (fun z : ℂ => (a.constantData.baseData.baseData σ).coord z) (F ξ + a.constantData.gluing.torusLattice j k) :=
    h1.comp (f := fun z : ℂ => (σ, z)) (Continuous.continuousAt (by fun_prop))
  have h3 : ContinuousAt (fun ξ' => |((a.constantData.baseData.baseData σ).coord (F ξ' + a.constantData.gluing.torusLattice j k)).re|) ξ :=
    continuous_abs.continuousAt.comp (Complex.continuous_re.continuousAt.comp
      (h2.comp (f := fun ξ' => F ξ' + a.constantData.gluing.torusLattice j k) (hF.add continuousAt_const)))
  exact h3.eventually_lt continuousAt_const h

lemma exists_hasFDerivAt_norm_mk_le {n h : RealFourSpace → ℝ} {dn dh : RealFourSpace →L[ℝ] ℝ} {ξ : RealFourSpace} (hn : HasFDerivAt n dn ξ)
    (hh : HasFDerivAt h dh ξ) (h0 : (⟨n ξ, h ξ⟩ : ℂ) ≠ 0) :
    ∃ dR : RealFourSpace →L[ℝ] ℝ, HasFDerivAt (fun ξ' => ‖(⟨n ξ', h ξ'⟩ : ℂ)‖) dR ξ ∧ ‖dR‖ ≤ ‖dn‖ + ‖dh‖ := by
  have eF : (fun ξ' => (⟨n ξ', h ξ'⟩ : ℂ)) = fun ξ' => n ξ' • (1 : ℂ) + h ξ' • Complex.I := by
    funext ξ'; apply Complex.ext <;> simp
  have hF : HasFDerivAt (fun ξ' => (⟨n ξ', h ξ'⟩ : ℂ)) (dn.smulRight (1 : ℂ) + dh.smulRight Complex.I) ξ := by
    rw [eF]; exact (hn.smul_const 1).add (hh.smul_const Complex.I)
  have hN : HasFDerivAt (fun z : ℂ => ‖z‖) (fderiv ℝ (fun z : ℂ => ‖z‖) (⟨n ξ, h ξ⟩ : ℂ)) (⟨n ξ, h ξ⟩ : ℂ) :=
    ((contDiffAt_norm ℝ h0 (n := 1)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨_, hN.comp ξ hF, ?_⟩
  have hN1 : ‖fderiv ℝ (fun z : ℂ => ‖z‖) (⟨n ξ, h ξ⟩ : ℂ)‖ ≤ 1 := by
    have := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := ℂ)) (x₀ := (⟨n ξ, h ξ⟩ : ℂ))
    simpa using this
  calc _ ≤ ‖fderiv ℝ (fun z : ℂ => ‖z‖) (⟨n ξ, h ξ⟩ : ℂ)‖ * ‖dn.smulRight (1 : ℂ) + dh.smulRight Complex.I‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖dn‖ + ‖dh‖) := by
        gcongr
        calc _ ≤ ‖dn.smulRight (1 : ℂ)‖ + ‖dh.smulRight Complex.I‖ := norm_add_le _ _
          _ = ‖dn‖ + ‖dh‖ := by
            rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]
            simp
    _ = ‖dn‖ + ‖dh‖ := one_mul _

theorem norm_fderiv_terminalTimeFunction_comp_le (a : DeformationData) {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hS : ScheduleProperties a) (hT : CollarTubeProperties a) (hO : SmallOscillationOnCharts a)
    (hR : CutoffFunctionProperties) (hn : TerminalNumericalBounds a) {s : ℝ} {x : RealFourSpace} {φ φ' : RealFourSpace → RealFourSpace} (hs : 5 / 6 ≤ s)
    (hg : IsSmoothLiftedChart a s x φ φ') {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) :
    ‖fderiv ℝ (a.terminalTimeFunction ∘ φ') ξ‖ ≤ (4 * a.constant)⁻¹ := by
  have hC : 1 ≤ a.constant := ok.constant_bounds.2.2.1
  have hR0 : 0 ≤ a.capRadius := ok.constant_bounds.2.2.2.2.1
  obtain ⟨hTsm, -, -, -, hTv⟩ := hR.timeProfile_properties a hC hR0
  have hpos : 0 < (4 * a.constant)⁻¹ := by positivity
  by_cases c1 : a.terminalTimeFunction (φ' ξ) = a.capRadius + 2
  · have hm : IsLocalMax (a.terminalTimeFunction ∘ φ') ξ := Filter.Eventually.of_forall fun y => by
      show a.timeOfRadius (a.radius (φ' y)) ≤ a.terminalTimeFunction (φ' ξ)
      rw [c1]; exact (hTv _).2.2.1
    rw [hm.fderiv_eq_zero, norm_zero]; exact hpos.le
  by_cases c2 : a.terminalTimeFunction (φ' ξ) = -9 / 2
  · have hm : IsLocalMin (a.terminalTimeFunction ∘ φ') ξ := Filter.Eventually.of_forall fun y => by
      show a.terminalTimeFunction (φ' ξ) ≤ a.timeOfRadius (a.radius (φ' y))
      rw [c2]; exact (hTv _).2.1
    rw [hm.fderiv_eq_zero, norm_zero]; exact hpos.le
  have hlt : a.radius (φ' ξ) < a.defaultRadius - 10 := by
    by_contra h; push Not at h; exact c1 ((hTv _).2.2.2.2.1 h)
  have hgt : a.radiusOffset - 5 * a.constant < a.radius (φ' ξ) := by
    by_contra h; push Not at h; exact c2 ((hTv _).2.2.2.1 h)
  have hex : ∃ j : ℤ × ℤ, a.InStrip (a.deformationTime + 1) j.1 j.2 (secondComplexCoordinate (φ' ξ)) := by
    by_contra h
    have : a.radius (φ' ξ) = a.defaultRadius := by rw [DeformationData.radius, dif_neg h]
    linarith
  obtain ⟨⟨j, k⟩, hjk⟩ := hex
  obtain ⟨-, ⟨kv, e', hq⟩, -, -, -, hth⟩ := hg
  have hq' := hq
  obtain ⟨h0, hcd, hmap, -, -, -, -, -, -, hLam, hnn⟩ := hq'
  obtain ⟨-, -, hsg, -, h46, h56, -⟩ := hS.2.2.2.2.2.2.2.2.2 s
  have hp : DeformationData.widthParameter s = -1 := (h46 (by linarith)).1
  have hsch1 := (hS.2.2.2.2.2.2.2.2.2 1).2.2.2.2.1 (by norm_num)
  have hyy : a.constantData.widthExponent (-1) = 0 := by have := hsch1.2; rwa [hsch1.1] at this
  have hΘ : a.pathGeometricChart s = a.pathGeometricChart 1 := by simp only [DeformationData.pathGeometricChart, hp, hsch1.1]
  have hsf : a.foldValue s = a.deformationTime + 1 := (h56 hs).1
  rw [hp] at hmap hLam
  have hL1 : 1 ≤ a.constantData.gluing.depth := hn.2.1
  have hL0 : 0 ≤ a.constantData.gluing.depth := by linarith
  have hbe : ∀ z ∈ a.constantData.gluing.cuspComplement, 0 ≤ a.constantData.baseData.depth z := fun z hz => (ok.lowest_order_estimate.2.2.2 z hz).2.1
  have hzeq : ∀ ξ' ∈ ball (0 : RealFourSpace) 1, secondComplexCoordinate (φ' ξ') = secondComplexCoordinate (φ ξ') := by
    intro ξ' h; rw [← hth ξ' h]; simp only [DeformationData.pathGeometricChart]; rw [secondComplexCoord_geometricChart]
  have hjk' : a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate (φ ξ)) := hzeq ξ hξ ▸ hjk
  have hcont : ContinuousAt (secondComplexCoordinate ∘ φ) ξ :=
    continuous_secondComplexCoord.continuousAt.comp (hcd.continuousOn.continuousAt (isOpen_ball.mem_nhds hξ))
  have hev := eventually_inStrip a ok.baseGeometry hcont (mem_cuspComplement_and_height_bounds_of_mem_gluingRegion a hyy hL0 hbe (hmap hξ)).1 hjk'
  have h3 := (hT 1).2.2.1 (a.deformationTime + 1) (by linarith)
  set Rf : RealFourSpace → ℝ := fun ξ' => ‖(⟨a.constantData.stripCoord (a.deformationTime + 1) j k (φ ξ'), a.geometricHeight (-1) (φ ξ')⟩ : ℂ)‖ with hRf
  have hrE : ∀ ξ' ∈ ball (0 : RealFourSpace) 1, a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate (φ ξ')) → a.radius (φ' ξ') = Rf ξ' := by
    intro ξ' h2 h1
    have hz := hzeq ξ' h2
    have hzb : secondComplexCoordinate (φ' ξ') ∈ a.constantData.gluing.cuspComplement := hz ▸ (mem_cuspComplement_and_height_bounds_of_mem_gluingRegion a hyy hL0 hbe (hmap h2)).1
    have hin : a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate (φ' ξ')) := hz ▸ h1
    have hnn' : a.constantData.stripCoord (a.deformationTime + 1) j k (φ' ξ') = a.constantData.stripCoord (a.deformationTime + 1) j k (φ ξ') := by
      simp only [BubblingData.stripCoord]; rw [show (realFourSpaceToComplexPair (φ' ξ')).2 = (realFourSpaceToComplexPair (φ ξ')).2 from hz]
    rw [radius_eq_norm_of_inStrip a h3 hzb hin, ← hΘ, hth ξ' h2, hnn']
  have heq : (a.terminalTimeFunction ∘ φ') =ᶠ[𝓝 ξ] (a.timeOfRadius ∘ Rf) := by
    filter_upwards [hev, isOpen_ball.mem_nhds hξ] with ξ' h1 h2
    show a.timeOfRadius (a.radius (φ' ξ')) = a.timeOfRadius (Rf ξ')
    rw [hrE ξ' h2 h1]
  have hRξ : a.radius (φ' ξ) = Rf ξ := hrE ξ hξ hjk'
  rw [hRξ] at hlt hgt
  have hRpos : 0 < Rf ξ := by linarith [hn.1]
  have hhle : a.geometricHeight (-1) (φ ξ) ≤ a.defaultRadius := by
    have : |a.geometricHeight (-1) (φ ξ)| ≤ Rf ξ := Complex.abs_im_le_norm (⟨a.constantData.stripCoord (a.deformationTime + 1) j k (φ ξ), a.geometricHeight (-1) (φ ξ)⟩ : ℂ)
    linarith [le_abs_self (a.geometricHeight (-1) (φ ξ))]
  have hah := le_height_of_geometricHeight_le a hyy hL0 hbe (hmap hξ) hhle
  have hx0 : φ 0 = a.pathGeometricChart s x := h0
  obtain ⟨-, hpos0, -, hML⟩ := mem_cuspComplement_and_height_bounds_of_mem_gluingRegion a hyy hL0 hbe (hmap (mem_ball_self one_pos))
  rw [hx0] at hpos0
  obtain ⟨-, hposξ, -, -⟩ := mem_cuspComplement_and_height_bounds_of_mem_gluingRegion a hyy hL0 hbe (hmap hξ)
  have hosc := (hO _ _ _ _ _ _ hq ξ hξ).1 0
  simp only [logScales_zero_eq_log_height] at hosc
  have hlog : Real.log (BubblingData.height (φ ξ) / 2) ≤ Real.log (BubblingData.height (a.pathGeometricChart s x)) := by
    rw [Real.log_div hposξ.ne' two_ne_zero]
    have h2 : (1 : ℝ) / 10 ^ 6 < Real.log 2 := by
      have := Real.log_two_gt_d9
      norm_num at this ⊢
      linarith
    have := (abs_le.mp hosc).2
    linarith
  have hhalf : BubblingData.height (φ ξ) / 2 ≤ BubblingData.height (a.pathGeometricChart s x) := (Real.log_le_log_iff (by positivity) hpos0).mp hlog
  have hA : 1 ≤ a.lengthOffset := ok.constant_bounds.2.2.2.2.2.2.2.1
  have hMLL : 2 * a.constantData.gluing.depth ≤ a.constantData.fullWidth := by
    show 2 * a.constantData.gluing.depth ≤ 2 * a.constantData.gluing.depth + 2 * a.constantData.constants.lengthOffset
    have : (1 : ℝ) ≤ a.constantData.constants.lengthOffset := hA
    linarith
  have hbig : 4 * a.depth ^ (1 / 5 : ℝ) ≤ BubblingData.height (a.pathGeometricChart s x) := by
    have h4 := hn.2.2
    have hE : Real.exp a.defaultRadius * Real.exp (-a.defaultRadius) = 1 := by rw [← Real.exp_add]; simp
    have hEp : 0 < Real.exp (-a.defaultRadius) := Real.exp_pos _
    have hp3 := Real.pi_gt_three
    have : 4 * a.depth ^ (1 / 5 : ℝ) ≤ a.depth * Real.exp (-a.defaultRadius) / π := by
      rw [le_div_iff₀ Real.pi_pos]
      have := mul_le_mul_of_nonneg_right h4 hEp.le
      calc 4 * a.depth ^ (1 / 5 : ℝ) * π = 4 * π * a.depth ^ (1 / 5 : ℝ) * (Real.exp a.defaultRadius * Real.exp (-a.defaultRadius)) := by
            rw [hE]; ring
        _ ≤ a.depth * Real.exp (-a.defaultRadius) := by linarith
    have h5 : a.depth * Real.exp (-a.defaultRadius) / π ≤ a.constantData.fullWidth * Real.exp (-a.defaultRadius) / π / 2 := by
      have hLL : a.depth = a.constantData.gluing.depth := rfl
      rw [div_div, le_div_iff₀ (by positivity), hLL]
      have : a.constantData.gluing.depth * Real.exp (-a.defaultRadius) / π * (π * 2) = 2 * a.constantData.gluing.depth * Real.exp (-a.defaultRadius) := by
        field_simp
      rw [this]; gcongr
    linarith
  have hwin : ∀ t ∈ Icc (BubblingData.height (a.pathGeometricChart s x) / 2) (2 * BubblingData.height (a.pathGeometricChart s x)), a.schedule s t = a.deformationTime + 1 := by
    intro t ht
    rw [← hsf]
    exact (hsg t).2.2.1 (Or.inr ⟨by linarith, by linarith [ht.1]⟩)
  have hnnξ := hnn (a.deformationTime + 1) (by show a.constantData.baseData.deformationTime ≤ a.constantData.baseData.deformationTime + 1; linarith) hwin ξ hξ j k hjk'
  have hnd : HasFDerivAt (fun ξ' => a.constantData.stripCoord (a.deformationTime + 1) j k (φ ξ'))
      (fderiv ℝ (a.constantData.stripCoord (a.deformationTime + 1) j k ∘ φ) ξ) ξ :=
    (hnnξ.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨dh, hhd, hdh⟩ := exists_hasFDerivAt_geometricHeight_comp_norm_le a hyy hL0 hbe hξ hmap (hLam 0).1 ((hLam 0).2.2 ξ hξ)
  have hne : (⟨a.constantData.stripCoord (a.deformationTime + 1) j k (φ ξ), a.geometricHeight (-1) (φ ξ)⟩ : ℂ) ≠ 0 := by
    intro h0; have : Rf ξ = 0 := by simp only [hRf, h0, norm_zero]
    linarith
  obtain ⟨dR, hRd, hdR⟩ := exists_hasFDerivAt_norm_mk_le hnd hhd hne
  have hTd : HasDerivAt a.timeOfRadius (deriv a.timeOfRadius (Rf ξ)) (Rf ξ) :=
    ((hTsm.differentiable (by simp)) _).hasDerivAt
  have hcomp := hTd.comp_hasFDerivAt ξ hRd
  rw [heq.fderiv_eq, hcomp.fderiv, norm_smul, Real.norm_eq_abs]
  have hT' := (hTv (Rf ξ)).1
  have hCi : 0 < a.constant⁻¹ := by positivity
  calc |deriv a.timeOfRadius (Rf ξ)| * ‖dR‖ ≤ a.constant⁻¹ * (1 / 10 ^ 6 + 2 / 10 ^ 6) := by
        gcongr
        linarith [hnnξ.2]
    _ ≤ (4 * a.constant)⁻¹ := by
        rw [mul_inv]
        have : (1 / 10 ^ 6 + 2 / 10 ^ 6 : ℝ) ≤ 4⁻¹ := by norm_num
        nlinarith

end TerminalTimeFunctionGradient

open TerminalTimeFunctionGradient in
theorem terminalTimeGradientSmall_of_fact [Fact SmallOscillationOnChartsHolds] [Fact CutoffFunctionProperties] [Fact SchedulePropertiesHold] [Fact CollarTubePropertiesHold] : TerminalTimeGradientSmall := by
  have hnum := HoldsForAdmissibleData.of_eventually_large (N := fun _ _ _ _ C _ R _ _ _ R₁ L =>
    0 < R₁ - 5 * C ∧ 1 ≤ L ∧ 4 * π * L ^ (1 / 5 : ℝ) * Real.exp (R₁ + C * (R + 3) + 10) ≤ L)
    (fun _ _ _ _ C _ R _ _ _ => eventually_atTop_mul_rpow_exp_le C R)
  have h := (Fact.out : SmallOscillationOnChartsHolds).and_const ((Fact.out : SchedulePropertiesHold).and_const ((Fact.out : CollarTubePropertiesHold).and_const hnum))
  refine h.mono ?_
  intro a C' C₁ _ ok hP
  obtain ⟨hO, hS, hT, C₂, -, hN⟩ := hP
  intro s x φ φ' hs hg ξ hξ
  exact norm_fderiv_terminalTimeFunction_comp_le a ok hS hT hO Fact.out hN hs hg hξ

instance instFactTerminalTimeGradientSmall [Fact SmallOscillationOnChartsHolds] [Fact CutoffFunctionProperties] [Fact SchedulePropertiesHold]
    [Fact CollarTubePropertiesHold] : Fact TerminalTimeGradientSmall := ⟨terminalTimeGradientSmall_of_fact⟩

end MonopoleEquations.BubbleGluing
