import MonopoleEquations.QuasiCharts.FundamentalDomainMeasurability
import MonopoleEquations.QuasiCharts.VolumeDensity
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal
open Set Metric Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
namespace FundamentalDomainVolume

theorem volumeDensity_eq_of_norm_lt [Fact IsRadialChange] [Fact IsModelMetric] (z : ℂ) (hz : z ≠ 0) (h8 : ‖z‖ < 1 / 8) :
    volumeDensity z = 48 * ‖z‖ ^ 2 := by
  have hev : modelCoordinate =ᶠ[𝓝 z] fun w : ℂ => ((8 : ℝ) * ‖w‖ ^ 2) • w := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h8)] with w hw
    exact modelCoordinate_eq_smul_of_norm_le w (mem_ball_zero_iff.1 hw).le
  have hzt : modelCoordinate z = ((8 : ℝ) * ‖z‖ ^ 2) • z := modelCoordinate_eq_smul_of_norm_le z h8.le
  have hn0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hnorm : ‖modelCoordinate z‖ = 8 * ‖z‖ ^ 3 := by
    rw [hzt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; ring
  have hsm := (Fact.out : IsModelMetric).eq_of_norm_le_half (modelCoordinate z) (by
    rw [hnorm]; nlinarith [pow_le_pow_left₀ hn0.le h8.le 3])
  have ht : 0 < 8 * ‖z‖ ^ 3 := by positivity
  have hexp : Real.exp (2 * (-(1 / 3) * Real.log (8 * ‖z‖ ^ 3))) = 1 / (4 * ‖z‖ ^ 2) := by
    rw [← pow_left_inj₀ (Real.exp_pos _).le (by positivity) (by norm_num : (3 : ℕ) ≠ 0),
      ← Real.exp_nat_mul,
      show ((3 : ℕ) : ℝ) * (2 * (-(1 / 3) * Real.log (8 * ‖z‖ ^ 3))) =
        -((2 : ℕ) * Real.log (8 * ‖z‖ ^ 3)) by push_cast; ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log ht]
    field_simp; ring
  unfold volumeDensity
  rw [hev.fderiv_eq, det_fderiv_norm_sq_smul_self, hsm.1, hsm.2.1, hsm.2.2, hnorm, hexp,
    abs_of_pos (by positivity : (0 : ℝ) < 192 * ‖z‖ ^ 4)]
  field_simp; ring

theorem exists_volumeDensity_le_of_norm_le [Fact IsRadialChange] [Fact IsModelMetric] (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → volumeDensity z ≤ C := by
  obtain ⟨C, hC⟩ := exists_volumeDensity_le_of_le_norm_of_norm_le R
  refine ⟨max 1 C, zero_le_one.trans (le_max_left _ _), fun z hz hR => ?_⟩
  rcases lt_or_ge ‖z‖ (1 / 8) with h | h
  · rw [volumeDensity_eq_of_norm_lt z hz h]
    have : ‖z‖ ^ 2 ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h.le 2
    exact le_trans (by nlinarith) (le_max_left _ _)
  · exact (hC z h hR).trans (le_max_right _ _)

end FundamentalDomainVolume

open FundamentalDomainVolume in
theorem volumeBounds_holds [Fact IsRadialChange] [Fact IsModelMetric] [Fact AdaptedChartFrameProperties] : VolumeBounds := by
  have hF : AdaptedChartFrameProperties := Fact.out
  refine ⟨fun R => ?_, measurableSet_fillingFundamentalDomain, fun l ε hl hε => ?_⟩
  · obtain ⟨C0, hC0, hb⟩ := exists_volumeDensity_le_of_norm_le R
    set M := (volume {y : RealFourSpace | ∀ i, y i ∈ Icc (![-|R|, 0, -|R|, 0] i) (![|R|, 8, |R|, 8] i)}).toReal
      with hM
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    refine ⟨C0 * (M + 1), by positivity, fun z hz hR => ⟨volumeDensity_nonneg z,
      (hb z hz hR).trans (le_mul_of_one_le_right hC0 (by linarith))⟩, measurableSet_adaptedFundamentalDomain R,
      fun k l ε hl hε => ?_⟩
    have hvol : ∀ x ∈ adaptedFundamentalDomain R, (adaptedFrame k l ε).volumeDensity x ≤ l * ε * C0 := fun x hx => by
      rw [(((hF k).2.2.2.2.2 l ε hl hε).2.2.2.2 x hx.1).1]
      exact mul_le_mul_of_nonneg_left (hb _ hx.1 hx.2.1) (by positivity)
    calc _ ≤ ENNReal.ofReal (l * ε * C0) * volume (adaptedFundamentalDomain R) := setLIntegral_ofReal_le_mul_volume (measurableSet_adaptedFundamentalDomain R) hvol
      _ ≤ ENNReal.ofReal (l * ε * C0) * ENNReal.ofReal M := by
          gcongr
          rw [hM, ENNReal.ofReal_toReal (volume_setOf_forall_mem_Icc_lt_top _ _).ne]
          exact measure_mono (adaptedFundamentalDomain_subset_box R)
      _ = ENNReal.ofReal (l * ε * C0 * M) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (mul_nonneg hl.le hε.le) hC0])
  · have hvol : ∀ y ∈ fillingFundamentalDomain, (fillingFrame l ε).volumeDensity y ≤ 9 / 4 * l * ε := fun y _ =>
      (((hF 0).2.2.2.2.2 l ε hl hε).2.2.2.1 y).le
    have hS : volume {y : RealFourSpace | ∀ i, y i ∈ Icc (![-1/100, 0, -1/100, 0] i) (![1/100, 8, 1/100, 8] i)} =
        ENNReal.ofReal (64 / 2500) := by
      rw [volume_setOf_forall_mem_Icc, Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    calc _ ≤ ENNReal.ofReal (9 / 4 * l * ε) * volume fillingFundamentalDomain := setLIntegral_ofReal_le_mul_volume measurableSet_fillingFundamentalDomain hvol
      _ ≤ ENNReal.ofReal (9 / 4 * l * ε) * ENNReal.ofReal (64 / 2500) := by
          gcongr; rw [← hS]; exact measure_mono fillingFundamentalDomain_subset_box
      _ = ENNReal.ofReal (9 / 4 * l * ε * (64 / 2500)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_pos hl hε])

instance instFactVolumeBounds [Fact IsRadialChange] [Fact IsModelMetric] [Fact AdaptedChartFrameProperties] :
    Fact VolumeBounds := ⟨volumeBounds_holds⟩

end TubeModelGeometry
end MonopoleEquations
