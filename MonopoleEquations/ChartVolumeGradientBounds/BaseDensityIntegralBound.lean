import MonopoleEquations.ChartVolumeGradientBounds.ChartRegionMeasurability
open scoped ContDiff Topology Real ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace GeometricChartVolume

theorem lintegral_baseDensity_div_height_sq_le (hPI : LIntegralProductFormulas) (Cg CB t₀ b : ℝ) (hC : 0 ≤ Cg) (hCB : 0 ≤ CB) (ht : 1 ≤ t₀) (hb : 0 ≤ b)
    (F ZB : Set ℂ) (be : ℂ → ℝ) (hZB : IsOpen ZB) (hFZ : F ⊆ ZB) (hF : MeasurableSet F)
    (hbe : ContinuousOn be ZB) (G : ℝ → ℂ → ℝ) (sg : ℝ → ℝ)
    (harea : ∀ σ, ∫⁻ z in F ∩ {z | b ≤ be z}, ENNReal.ofReal (G σ z) ≤ ENNReal.ofReal (CB / (1 + b))) :
    ∫⁻ y in {y : RealFourSpace | (realFourSpaceToComplexPair y).2 ∈ F ∧ b ≤ be (realFourSpaceToComplexPair y).2 ∧ y 1 ∈ Ico 0 (2 * π) ∧ t₀ ≤ BubblingData.height y},
      ENNReal.ofReal (Cg * G (sg (BubblingData.height y)) (realFourSpaceToComplexPair y).2 / BubblingData.height y ^ 2) ≤
    ENNReal.ofReal (2 * π * Cg * (CB / (1 + b)) / t₀) := by
  set F' := F ∩ {z | b ≤ be z} with hF'def
  have hF' : MeasurableSet F' := by
    have e : F' = F ∩ (ZB ∩ {z | b ≤ be z}) := by
      ext z; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, hFZ h1, h2⟩
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
    rw [e]; exact hF.inter (measurableSet_inter_le_of_continuousOn hZB hbe b)
  set S : Set (ℂ × ℂ) := {p | p.2 ∈ F ∧ b ≤ be p.2 ∧ p.1.im ∈ Ico 0 (2 * π) ∧ t₀ ≤ -p.1.re} with hSdef
  have hS : MeasurableSet S := by
    have e : S = Prod.snd ⁻¹' F' ∩ ({p : ℂ × ℂ | p.1.im ∈ Ico 0 (2 * π)} ∩ {p | t₀ ≤ -p.1.re}) := by
      ext p; simp only [hSdef, hF'def, mem_inter_iff, mem_preimage, mem_ofPred_eq, and_assoc]
    rw [e]
    exact (hF'.preimage measurable_snd).inter ((measurableSet_Ico.preimage (by fun_prop)).inter
      (measurableSet_le measurable_const (by fun_prop)))
  set E : Set RealFourSpace := {y : RealFourSpace | (realFourSpaceToComplexPair y).2 ∈ F ∧ b ≤ be (realFourSpaceToComplexPair y).2 ∧ y 1 ∈ Ico 0 (2 * π) ∧ t₀ ≤ BubblingData.height y}
    with hEdef
  have hE : E = measurableEquivComplexPair ⁻¹' S := rfl
  have hEm : MeasurableSet E := by rw [hE]; exact hS.preimage measurableEquivComplexPair.measurable
  set hf : ℂ × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal (Cg * G (sg (-p.1.re)) p.2 / (-p.1.re) ^ 2) with hfdef
  set H : ℂ × ℂ → ℝ≥0∞ := S.indicator hf with hHdef
  have hpres : MeasurePreserving measurableEquivComplexPair volume volume := hPI.measurePreserving_realFourSpaceToComplexPair.1
  set K : ℝ := CB / (1 + b) with hK
  set g1 : ℝ → ℝ≥0∞ := (Iic (-t₀)).indicator (fun t => ENNReal.ofReal (Cg / t ^ 2) * ENNReal.ofReal K)
    with hg1
  set h1 : ℝ → ℝ≥0∞ := (Ico 0 (2 * π)).indicator 1 with hh1
  have mg1 : Measurable g1 := Measurable.indicator (by fun_prop) measurableSet_Iic
  have mh1 : Measurable h1 := measurable_one.indicator measurableSet_Ico
  have step1 : ∫⁻ y in E, ENNReal.ofReal (Cg * G (sg (BubblingData.height y)) (realFourSpaceToComplexPair y).2 / BubblingData.height y ^ 2) =
      ∫⁻ p, H p := by
    rw [← lintegral_indicator hEm, hpres.lintegral_map_equiv H measurableEquivComplexPair]
    rfl
  have step2 : ∀ w : ℂ, ∫⁻ z, H (w, z) ≤ g1 w.re * h1 w.im := by
    intro w
    by_cases hw : w.im ∈ Ico 0 (2 * π) ∧ t₀ ≤ -w.re
    · have e1 : ∀ z, H (w, z) = F'.indicator
          (fun z => ENNReal.ofReal (Cg / (-w.re) ^ 2) * ENNReal.ofReal (G (sg (-w.re)) z)) z := by
        intro z
        by_cases hz : z ∈ F'
        · have hm : (w, z) ∈ S := ⟨hz.1, hz.2, hw.1, hw.2⟩
          rw [hHdef, Set.indicator_of_mem hm, Set.indicator_of_mem hz, hfdef]
          dsimp only
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        · have hm : (w, z) ∉ S := fun h => hz ⟨h.1, h.2.1⟩
          rw [hHdef, Set.indicator_of_notMem hm, Set.indicator_of_notMem hz]
      have hre : w.re ∈ Iic (-t₀) := by simp only [mem_Iic]; linarith [hw.2]
      rw [lintegral_congr e1, hg1, hh1, Set.indicator_of_mem hre, Set.indicator_of_mem hw.1]
      refine (lintegral_indicator_le _ _).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Pi.one_apply, mul_one, neg_sq]
      exact mul_le_mul' le_rfl (harea _)
    · have e0 : ∀ z, H (w, z) = 0 := fun z =>
        Set.indicator_of_notMem (fun h => hw ⟨h.2.2.1, h.2.2.2⟩) _
      simp only [e0, lintegral_zero, zero_le]
  have step3 : ∫⁻ t, g1 t = ENNReal.ofReal Cg * ENNReal.ofReal K * ENNReal.ofReal (1 / t₀) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp mg1]
    have e : ∀ t : ℝ, g1 (-t) = (Ici t₀).indicator
        (fun t => ENNReal.ofReal Cg * ENNReal.ofReal K * ENNReal.ofReal (1 / t ^ 2)) t := by
      intro t
      by_cases h : t₀ ≤ t
      · have h' : -t ∈ Iic (-t₀) := by simp only [mem_Iic]; linarith
        rw [hg1, Set.indicator_of_mem h', Set.indicator_of_mem (show t ∈ Ici t₀ from h), neg_sq,
          show Cg / t ^ 2 = Cg * (1 / t ^ 2) by ring, ENNReal.ofReal_mul hC]
        ring
      · have h' : -t ∉ Iic (-t₀) := by simp only [mem_Iic]; intro h2; exact h (by linarith)
        rw [hg1, Set.indicator_of_notMem h', Set.indicator_of_notMem (show t ∉ Ici t₀ from h)]
    rw [lintegral_congr e, lintegral_indicator measurableSet_Ici, lintegral_const_mul' _ _
      (by simp [ENNReal.mul_eq_top]), hPI.lintegral_Ici_inv_sq t₀ (by linarith)]
  have step4 : ∫⁻ t, h1 t = ENNReal.ofReal (2 * π) := by
    rw [hh1, lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, sub_zero]
  calc ∫⁻ y in E, ENNReal.ofReal (Cg * G (sg (BubblingData.height y)) (realFourSpaceToComplexPair y).2 / BubblingData.height y ^ 2)
      = ∫⁻ p, H p ∂((volume : Measure ℂ).prod volume) := by rw [step1, Measure.volume_eq_prod]
    _ ≤ ∫⁻ w, ∫⁻ z, H (w, z) := lintegral_prod_le H
    _ ≤ ∫⁻ w : ℂ, g1 w.re * h1 w.im := lintegral_mono step2
    _ = (∫⁻ t, g1 t) * ∫⁻ t, h1 t := hPI.lintegral_re_mul_im_eq_mul g1 h1 mg1 mh1
    _ = ENNReal.ofReal (2 * π * Cg * K / t₀) := by
      have hK0 : 0 ≤ K := div_nonneg hCB (by linarith)
      have ht0 : 0 ≤ 1 / t₀ := by positivity
      rw [step3, step4, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hC hK0),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC hK0) ht0)]
      congr 1
      field_simp
    _ = ENNReal.ofReal (2 * π * Cg * (CB / (1 + b)) / t₀) := rfl

end GeometricChartVolume
end MonopoleEquations.BubbleGluing
