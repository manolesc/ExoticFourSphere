import MonopoleEquations.WeightedAnalysis.BallIntegralIdentities
open scoped Topology ENNReal
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace LocalScaleCoveringIntegrals
open WeightedPuncturedPlane

def LocalScaleComparability (C : ℝ) : Prop := 1 ≤ C ∧ (∀ z, 0 < lengthScale z ∧ 1 ≤ slowWeight z) ∧
  ∀ z ∈ originComplement, ∀ w, ‖w - z‖ ≤ lengthScale z / 4 → w ∈ originComplement ∧ lengthScale w ≤ C * lengthScale z ∧ lengthScale z ≤ C * lengthScale w ∧
    slowWeight w ≤ C * slowWeight z ∧ slowWeight z ≤ C * slowWeight w

def localEstimateWeight (p : ℝ) (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (slowWeight z ^ p / lengthScale z ^ 4)

def coveringLowerConstant (p C : ℝ) : ℝ := Real.pi / (C ^ |p| * C ^ 4 * (16 * C) ^ 2)
def coveringUpperConstant (p C : ℝ) : ℝ := C ^ |p| * C ^ 4 * (C / 8) ^ 2 * Real.pi

theorem ofReal_le_lintegral_indicator_localEstimateWeight {p C : ℝ} (hC : LocalScaleComparability C) {w : ℂ} (hw : w ∈ originComplement) :
    ENNReal.ofReal (coveringLowerConstant p C * (slowWeight w ^ p / lengthScale w ^ 2)) ≤
      ∫⁻ z, {z | z ∈ originComplement ∧ ‖w - z‖ < lengthScale z / 16}.indicator (localEstimateWeight p) z := by
  obtain ⟨hC1, hpos, hcov⟩ := hC
  have hC0 : 0 < C := by linarith
  have hl := (hpos w).1
  have hr : 0 < slowWeight w := by linarith [(hpos w).2]
  have hrp : 0 < slowWeight w ^ p := Real.rpow_pos_of_pos hr p
  have hCp : 0 < C ^ |p| := Real.rpow_pos_of_pos hC0 _
  set s := lengthScale w / (16 * C) with hs
  have hs0 : 0 ≤ s := by positivity
  set c := ENNReal.ofReal (slowWeight w ^ p / lengthScale w ^ 4 / (C ^ |p| * C ^ 4)) with hc
  have key : ∀ z ∈ ball w s, z ∈ {z | z ∈ originComplement ∧ ‖w - z‖ < lengthScale z / 16} ∧ c ≤ localEstimateWeight p z := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hle : ‖z - w‖ ≤ lengthScale w / 4 := by
      have : s ≤ lengthScale w / 4 := by
        rw [hs, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    obtain ⟨hzO, h1, h2, h3, h4⟩ := hcov w hw z hle
    have hlz := (hpos z).1
    have hrz : 0 < slowWeight z := by linarith [(hpos z).2]
    have hrzp : 0 < slowWeight z ^ p := Real.rpow_pos_of_pos hrz p
    refine ⟨⟨hzO, ?_⟩, ?_⟩
    · rw [norm_sub_rev]
      calc ‖z - w‖ < s := hz
        _ ≤ lengthScale z / 16 := by
          rw [hs, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    · apply ENNReal.ofReal_le_ofReal
      have A := rpow_le_pow_abs_mul_rpow (p := p) hr hrz hC1 h4 h3
      have B : lengthScale z ^ 4 ≤ C ^ 4 * lengthScale w ^ 4 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hlz.le h1 4
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc slowWeight w ^ p * lengthScale z ^ 4 ≤ (C ^ |p| * slowWeight z ^ p) * (C ^ 4 * lengthScale w ^ 4) :=
            mul_le_mul A B (by positivity) (by positivity)
        _ = _ := by ring
  calc ENNReal.ofReal (coveringLowerConstant p C * (slowWeight w ^ p / lengthScale w ^ 2)) = c * volume (ball w s) := by
        rw [Complex.volume_ball, hc, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
          ← ENNReal.ofReal_pow hs0, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ s ^ 2),
          ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ slowWeight w ^ p / lengthScale w ^ 4 / (C ^ |p| * C ^ 4))]
        congr 1
        rw [coveringLowerConstant, hs]; field_simp
    _ = ∫⁻ z, (ball w s).indicator (fun _ => c) z :=
        (lintegral_indicator_const measurableSet_ball c).symm
    _ ≤ _ := by
        apply lintegral_mono
        intro z
        by_cases hz : z ∈ ball w s
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (key z hz).1]; exact (key z hz).2
        · rw [Set.indicator_of_notMem hz]; exact zero_le

theorem lintegral_localEstimateWeight_le {p C : ℝ} (hC : LocalScaleComparability C) (w : ℂ) :
    ∫⁻ z, {z | z ∈ originComplement ∧ ‖w - z‖ < lengthScale z / 8}.indicator (localEstimateWeight p) z ≤
      ENNReal.ofReal (coveringUpperConstant p C * (slowWeight w ^ p / lengthScale w ^ 2)) := by
  obtain ⟨hC1, hpos, hcov⟩ := hC
  have hC0 : 0 < C := by linarith
  have hl := (hpos w).1
  have hr : 0 < slowWeight w := by linarith [(hpos w).2]
  have hrp : 0 < slowWeight w ^ p := Real.rpow_pos_of_pos hr p
  have hCp : 0 < C ^ |p| := Real.rpow_pos_of_pos hC0 _
  set s := C * lengthScale w / 8 with hs
  have hs0 : 0 ≤ s := by positivity
  set c := ENNReal.ofReal (C ^ |p| * C ^ 4 * (slowWeight w ^ p / lengthScale w ^ 4)) with hc
  have key : ∀ z ∈ {z | z ∈ originComplement ∧ ‖w - z‖ < lengthScale z / 8}, z ∈ ball w s ∧ localEstimateWeight p z ≤ c := by
    rintro z ⟨hzO, hz⟩
    have hlz := (hpos z).1
    have hrz : 0 < slowWeight z := by linarith [(hpos z).2]
    have hrzp : 0 < slowWeight z ^ p := Real.rpow_pos_of_pos hrz p
    obtain ⟨-, h1, h2, h3, h4⟩ := hcov z hzO w (by linarith)
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, norm_sub_rev]
      calc ‖w - z‖ < lengthScale z / 8 := hz
        _ ≤ s := by rw [hs]; linarith
    · apply ENNReal.ofReal_le_ofReal
      have A := rpow_le_pow_abs_mul_rpow (p := p) hrz hr hC1 h4 h3
      have B : lengthScale w ^ 4 ≤ C ^ 4 * lengthScale z ^ 4 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hl.le h1 4
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc slowWeight z ^ p * lengthScale w ^ 4 ≤ (C ^ |p| * slowWeight w ^ p) * (C ^ 4 * lengthScale z ^ 4) :=
            mul_le_mul A B (by positivity) (by positivity)
        _ = _ := by ring
  calc _ ≤ ∫⁻ z, (ball w s).indicator (fun _ => c) z := by
        apply lintegral_mono
        intro z
        by_cases hz : z ∈ {z | z ∈ originComplement ∧ ‖w - z‖ < lengthScale z / 8}
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (key z hz).1]; exact (key z hz).2
        · rw [Set.indicator_of_notMem hz]; exact zero_le
    _ = c * volume (ball w s) := lintegral_indicator_const measurableSet_ball c
    _ = _ := by
        rw [Complex.volume_ball, hc, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
          ← ENNReal.ofReal_pow hs0, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ s ^ 2),
          ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ C ^ |p| * C ^ 4 * (slowWeight w ^ p / lengthScale w ^ 4))]
        congr 1
        rw [coveringUpperConstant, hs]; field_simp

end LocalScaleCoveringIntegrals

open LocalScaleCoveringIntegrals WeightedPuncturedPlane

theorem localToGlobalWeightedEstimate [Fact ScaleFunctionsProperties] : LocalToGlobalWeightedEstimate := by
  obtain ⟨-, -, h3, -, ⟨C0, hC0⟩, hell, hrho, -⟩ := (Fact.out : ScaleFunctionsProperties)
  have hpos : ∀ z, 0 < lengthScale z ∧ 1 ≤ slowWeight z := fun z => ⟨(h3 z).1, (h3 z).2.2.1⟩
  have hCov : LocalScaleComparability (max C0 1) := by
    refine ⟨le_max_right _ _, hpos, fun z hz w hw => ?_⟩
    obtain ⟨h0, h1, h2, h4, h5⟩ := hC0 z hz w hw
    have hm := le_max_left C0 1
    have := (hpos z).1
    have := (hpos w).1
    have := (hpos z).2
    have := (hpos w).2
    exact ⟨h0, h1.trans (by nlinarith), h2.trans (by nlinarith), h4.trans (by nlinarith),
      h5.trans (by nlinarith)⟩
  set C := max C0 1 with hCdef
  intro p
  have hCpos : 0 < C := by linarith [hCov.1]
  have hkl : 0 < coveringLowerConstant p C := by unfold coveringLowerConstant; positivity
  have hku : 0 ≤ coveringUpperConstant p C := by unfold coveringUpperConstant; positivity
  refine ⟨(coveringLowerConstant p C)⁻¹ * coveringUpperConstant p C, fun F G hF hG hnn hGi hloc => ?_⟩
  have hρ : ContinuousOn slowWeight originComplement := hrho.contDiffOn.continuousOn
  have hℓ : ContinuousOn lengthScale originComplement := hell.contDiffOn.continuousOn
  have hwc : ∀ H : ℂ → ℝ, ContinuousOn H originComplement →
      Measurable (fun z => slowWeight z ^ p * H z / lengthScale z ^ 2) := by
    intro H hH
    exact measurable_of_continuousOn_compl_singleton 0
      (((hρ.rpow_const (fun z _ => Or.inl (by linarith [(hpos z).2]))).mul hH).div (hℓ.pow 2)
        (fun z _ => pow_ne_zero 2 (hpos z).1.ne'))
  have ha : Measurable (localEstimateWeight p) :=
    (measurable_of_continuousOn_compl_singleton 0
      ((hρ.rpow_const (fun z _ => Or.inl (by linarith [(hpos z).2]))).div (hℓ.pow 4)
        (fun z _ => pow_ne_zero 4 (hpos z).1.ne'))).ennreal_ofReal
  have hFm : Measurable F := measurable_of_continuousOn_compl_singleton 0 hF
  have hGm : Measurable G := measurable_of_continuousOn_compl_singleton 0 hG
  have hae : ∀ᵐ w : ℂ ∂volume, w ∈ originComplement := compl_mem_ae_iff.2 (measure_singleton 0)
  have hnn' : ∀ (H : ℂ → ℝ), (∀ w ∈ originComplement, 0 ≤ H w) →
      0 ≤ᵐ[volume] (fun z => slowWeight z ^ p * H z / lengthScale z ^ 2) := fun H hH => hae.mono fun w hw => by
    have := (hpos w).1
    have := Real.rpow_pos_of_pos (by linarith [(hpos w).2] : 0 < slowWeight w) p
    have := hH w hw
    positivity
  have hFnn := hnn' F (fun w hw => (hnn w hw).1)
  have hGnn := hnn' G (fun w hw => (hnn w hw).2)
  have hsub : ∀ z ∈ originComplement, ∀ r, r ≤ lengthScale z / 4 → closedBall z r ⊆ originComplement := fun z hz r hr w hw =>
    (hCov.2.2 z hz w (by rw [mem_closedBall, dist_eq_norm] at hw; linarith)).1
  have hloc' : ∀ z ∈ originComplement, ∫⁻ w in ball z (lengthScale z / 16), ENNReal.ofReal (F w) ≤
      ∫⁻ w in ball z (lengthScale z / 8), ENNReal.ofReal (G w) := by
    intro z hz
    have hl := (hpos z).1
    have hF' := setIntegral_ball_eq_toReal_lintegral hF (fun w hw => (hnn w hw).1) z (lengthScale z / 16) (hsub z hz _ (by linarith))
    have hG' := setIntegral_ball_eq_toReal_lintegral hG (fun w hw => (hnn w hw).2) z (lengthScale z / 8) (hsub z hz _ (by linarith))
    have := hloc z hz
    rw [hF'.1, hG'.1] at this
    exact (ENNReal.toReal_le_toReal hF'.2.ne hG'.2.ne).1 this
  set LF := ∫⁻ z, ENNReal.ofReal (slowWeight z ^ p * F z / lengthScale z ^ 2) with hLFdef
  set LG := ∫⁻ z, ENNReal.ofReal (slowWeight z ^ p * G z / lengthScale z ^ 2) with hLGdef
  have hmain : ENNReal.ofReal (coveringLowerConstant p C) * LF ≤ ENNReal.ofReal (coveringUpperConstant p C) * LG := by
    calc ENNReal.ofReal (coveringLowerConstant p C) * LF
        = ∫⁻ w, ENNReal.ofReal (coveringLowerConstant p C) * ENNReal.ofReal (slowWeight w ^ p * F w / lengthScale w ^ 2) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ w, ENNReal.ofReal (F w) *
            ∫⁻ z, {z | z ∈ originComplement ∧ ‖w - z‖ < lengthScale z / 16}.indicator (localEstimateWeight p) z := by
          apply lintegral_mono_ae
          filter_upwards [hae] with w hw
          rw [← ENNReal.ofReal_mul hkl.le, show coveringLowerConstant p C * (slowWeight w ^ p * F w / lengthScale w ^ 2) =
            F w * (coveringLowerConstant p C * (slowWeight w ^ p / lengthScale w ^ 2)) by ring, ENNReal.ofReal_mul (hnn w hw).1]
          exact mul_le_mul' le_rfl (ofReal_le_lintegral_indicator_localEstimateWeight hCov hw)
      _ = ∫⁻ z, originComplement.indicator (localEstimateWeight p) z * ∫⁻ w in ball z (lengthScale z / 16), ENNReal.ofReal (F w) :=
          (lintegral_mul_setLIntegral_ball_comm _ _ ha hFm.ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top) _
            (hℓ.div_const 16)).symm
      _ ≤ ∫⁻ z, originComplement.indicator (localEstimateWeight p) z * ∫⁻ w in ball z (lengthScale z / 8), ENNReal.ofReal (G w) := by
          apply lintegral_mono
          intro z
          dsimp only
          by_cases hz : z ∈ originComplement
          · rw [Set.indicator_of_mem hz]; exact mul_le_mul' le_rfl (hloc' z hz)
          · rw [Set.indicator_of_notMem hz, zero_mul, zero_mul]
      _ = ∫⁻ w, ENNReal.ofReal (G w) *
            ∫⁻ z, {z | z ∈ originComplement ∧ ‖w - z‖ < lengthScale z / 8}.indicator (localEstimateWeight p) z :=
          lintegral_mul_setLIntegral_ball_comm _ _ ha hGm.ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top) _ (hℓ.div_const 8)
      _ ≤ ∫⁻ w, ENNReal.ofReal (coveringUpperConstant p C) * ENNReal.ofReal (slowWeight w ^ p * G w / lengthScale w ^ 2) := by
          apply lintegral_mono_ae
          filter_upwards [hae] with w hw
          rw [← ENNReal.ofReal_mul hku, show coveringUpperConstant p C * (slowWeight w ^ p * G w / lengthScale w ^ 2) =
            G w * (coveringUpperConstant p C * (slowWeight w ^ p / lengthScale w ^ 2)) by ring, ENNReal.ofReal_mul (hnn w hw).2]
          exact mul_le_mul' le_rfl (lintegral_localEstimateWeight_le hCov w)
      _ = ENNReal.ofReal (coveringUpperConstant p C) * LG := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hLF : LF ≤ ENNReal.ofReal ((coveringLowerConstant p C)⁻¹ * coveringUpperConstant p C) * LG := by
    calc LF = ENNReal.ofReal (coveringLowerConstant p C)⁻¹ * (ENNReal.ofReal (coveringLowerConstant p C) * LF) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hkl.le), inv_mul_cancel₀ hkl.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (coveringLowerConstant p C)⁻¹ * (ENNReal.ofReal (coveringUpperConstant p C) * LG) := mul_le_mul' le_rfl hmain
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hkl.le)]
  have hLG : LG < ∞ := hGi.lintegral_lt_top
  have hLFt : LF < ∞ := lt_of_le_of_lt hLF (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLG)
  refine ⟨⟨(hwc F hF).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hFnn).2 hLFt⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hFnn (hwc F hF).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hGnn (hwc G hG).aestronglyMeasurable]
  calc LF.toReal ≤ (ENNReal.ofReal ((coveringLowerConstant p C)⁻¹ * coveringUpperConstant p C) * LG).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLG.ne) hLF
    _ = _ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hkl.le) hku)]

instance instFactLocalToGlobalWeightedEstimate [Fact ScaleFunctionsProperties] : Fact LocalToGlobalWeightedEstimate := ⟨localToGlobalWeightedEstimate⟩

end MonopoleEquations
