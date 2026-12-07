import MonopoleEquations.ThinTubeGluing.AnalyticEstimateStatements
open scoped Topology RealInnerProductSpace ContDiff ENNReal
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.CovariantJetNormEstimates

theorem finrank_realFourSpace : Module.finrank ℝ RealFourSpace = 4 := by simp

theorem lintegral_comp_smul_add (H : RealFourSpace → ℝ≥0∞) (hH : Measurable H) {r : ℝ} (hr : r ≠ 0) (a : RealFourSpace) :
    ∫⁻ y, H (r • y + a) = ENNReal.ofReal |(r ^ 4)⁻¹| * ∫⁻ z, H z := by
  have hm : Measurable fun z : RealFourSpace => H (z + a) := hH.comp (measurable_add_const a)
  have h1 : ∫⁻ y, H (r • y + a) = ∫⁻ z, H (z + a) ∂(Measure.map (r • ·) volume) := by
    rw [lintegral_map hm (measurable_const_smul r)]
  rw [h1, Measure.map_addHaar_smul volume hr, lintegral_smul_measure, finrank_realFourSpace, smul_eq_mul,
    lintegral_add_right_eq_self (μ := (volume : Measure RealFourSpace)) H a]

theorem lintegral_comp_smul_add_le_of_half_le (H : RealFourSpace → ℝ≥0∞) (hH : Measurable H) {s : ℝ} (hs : 1 / 2 ≤ s) (a : RealFourSpace) :
    ∫⁻ y, H (s • y + a) ≤ 16 * ∫⁻ z, H z := by
  have hs0 : 0 < s := by linarith
  rw [lintegral_comp_smul_add H hH hs0.ne' a]
  gcongr
  have : |(s ^ 4)⁻¹| ≤ 16 := by
    rw [abs_of_pos (by positivity)]
    have : (1/2 : ℝ) ^ 4 ≤ s ^ 4 := by gcongr
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num at this ⊢; linarith
  calc ENNReal.ofReal |(s ^ 4)⁻¹| ≤ ENNReal.ofReal 16 := ENNReal.ofReal_le_ofReal this
    _ = 16 := by norm_num

theorem measurable_comp_segment (H : RealFourSpace → ℝ≥0∞) (hH : Measurable H) :
    Measurable fun p : (RealFourSpace × RealFourSpace) × ℝ => H (p.1.2 + p.2 • (p.1.1 - p.1.2)) :=
  hH.comp (by fun_prop)

theorem lintegral_segment_average_le (K B : Set RealFourSpace) (H : RealFourSpace → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ x in K, ∫⁻ y in B, ∫⁻ t in Ioc (0:ℝ) 1, H (y + t • (x - y)) ≤
      8 * (volume K + volume B) * ∫⁻ z, H z := by
  set F : RealFourSpace → RealFourSpace → ℝ → ℝ≥0∞ := fun x y t => H (y + t • (x - y)) with hF
  have hF3 := measurable_comp_segment H hH
  set I1 := Ioc (0:ℝ) (1/2)
  set I2 := Ioc (1/2:ℝ) 1
  have hI : Ioc (0:ℝ) 1 = I1 ∪ I2 := (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have mxy : ∀ I : Set ℝ, Measurable fun p : RealFourSpace × RealFourSpace => ∫⁻ t in I, F p.1 p.2 t :=
    fun I => hF3.lintegral_prod_right'
  have my : ∀ (I : Set ℝ) x, Measurable fun y => ∫⁻ t in I, F x y t :=
    fun I x => (mxy I).comp (measurable_const.prodMk measurable_id)
  have mx : ∀ (I : Set ℝ), Measurable fun x => ∫⁻ y in B, ∫⁻ t in I, F x y t :=
    fun I => (mxy I).lintegral_prod_right'
  have step1 : ∫⁻ x in K, ∫⁻ y in B, ∫⁻ t in Ioc (0:ℝ) 1, F x y t ≤
      (∫⁻ x in K, ∫⁻ y in B, ∫⁻ t in I1, F x y t) + ∫⁻ x in K, ∫⁻ y in B, ∫⁻ t in I2, F x y t := by
    rw [← lintegral_add_left (mx I1)]
    refine lintegral_mono fun x => ?_
    rw [← lintegral_add_left (my I1 x)]
    refine lintegral_mono fun y => ?_
    rw [hI]; exact lintegral_union_le _ _ _
  have hvI : volume I1 = ENNReal.ofReal (1/2) ∧ volume I2 = ENNReal.ofReal (1/2) := by
    simp only [I1, I2, Real.volume_Ioc]; norm_num
  have part1 : ∫⁻ x in K, ∫⁻ y in B, ∫⁻ t in I1, F x y t ≤ volume K * (ENNReal.ofReal (1/2) * (16 * ∫⁻ z, H z)) := by
    have : ∀ x, ∫⁻ y in B, ∫⁻ t in I1, F x y t ≤ ENNReal.ofReal (1/2) * (16 * ∫⁻ z, H z) := by
      intro x
      rw [lintegral_lintegral_swap]
      · calc ∫⁻ t in I1, ∫⁻ y in B, F x y t ≤ ∫⁻ t in I1, 16 * ∫⁻ z, H z := by
              refine setLIntegral_mono (by fun_prop) fun t ht => ?_
              calc ∫⁻ y in B, F x y t ≤ ∫⁻ y, F x y t := setLIntegral_le_lintegral _ _
                _ = ∫⁻ y, H ((1 - t) • y + t • x) := by
                    congr 1; ext y; simp only [hF]; congr 1; rw [smul_sub, sub_smul, one_smul]; abel
                _ ≤ 16 * ∫⁻ z, H z := lintegral_comp_smul_add_le_of_half_le H hH (by have := ht.2; linarith) _
          _ = _ := by rw [setLIntegral_const, hvI.1, mul_comm]
      · exact (hF3.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
    calc ∫⁻ x in K, ∫⁻ y in B, ∫⁻ t in I1, F x y t ≤ ∫⁻ x in K, ENNReal.ofReal (1/2) * (16 * ∫⁻ z, H z) :=
          lintegral_mono this
      _ = _ := by rw [setLIntegral_const, mul_comm]
  have part2 : ∫⁻ x in K, ∫⁻ y in B, ∫⁻ t in I2, F x y t ≤ volume B * (ENNReal.ofReal (1/2) * (16 * ∫⁻ z, H z)) := by
    rw [lintegral_lintegral_swap ((mxy I2).aemeasurable)]
    have : ∀ y, ∫⁻ x in K, ∫⁻ t in I2, F x y t ≤ ENNReal.ofReal (1/2) * (16 * ∫⁻ z, H z) := by
      intro y
      rw [lintegral_lintegral_swap]
      · calc ∫⁻ t in I2, ∫⁻ x in K, F x y t ≤ ∫⁻ t in I2, 16 * ∫⁻ z, H z := by
              refine setLIntegral_mono (by fun_prop) fun t ht => ?_
              calc ∫⁻ x in K, F x y t ≤ ∫⁻ x, F x y t := setLIntegral_le_lintegral _ _
                _ = ∫⁻ x, H (t • x + (1 - t) • y) := by
                    congr 1; ext x; simp only [hF]; congr 1; rw [smul_sub, sub_smul, one_smul]; abel
                _ ≤ 16 * ∫⁻ z, H z := lintegral_comp_smul_add_le_of_half_le H hH (le_of_lt ht.1) _
          _ = _ := by rw [setLIntegral_const, hvI.2, mul_comm]
      · exact (hF3.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
    calc ∫⁻ y in B, ∫⁻ x in K, ∫⁻ t in I2, F x y t ≤ ∫⁻ y in B, ENNReal.ofReal (1/2) * (16 * ∫⁻ z, H z) :=
          lintegral_mono this
      _ = _ := by rw [setLIntegral_const, mul_comm]
  refine step1.trans ((add_le_add part1 part2).trans (le_of_eq ?_))
  have : ENNReal.ofReal (1/2) * 16 = 8 := by
    rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [← this]; ring

end MonopoleEquations.CovariantJetNormEstimates
