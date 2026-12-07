import MonopoleEquations.CuspNeckDensities.UniformChartLatticeReduction
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.UniformChartAssembly
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem periodLatticePoint_six_re_im (P : LengthIndependentData) (hs : P.StandardHypotheses) (B : ℝ) (j k : ℤ) :
    (P.periodLatticePoint 6 B j k).re = (2 * j + k) * (P.halfBaseModulus + B) ∧
      (P.periodLatticePoint 6 B j k).im = 2 * π * k - (2 * j + k) * (4 * π / 3) := by
  have h1 : P.rampedModulus 6 = P.baseModulus := (hs.coordinateFamilySpec.contDiff_rampedModulus.2 6).2.1 (by norm_num)
  have s4 : smoothStep (6 - 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have s2 : smoothStep (6 - 4) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hφ : LengthIndependentData.rotationAngle 6 = 4 * π / 3 := by
    have s5 : smoothStep (6 - 5) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [LengthIndependentData.rotationAngle, s5]; ring
  simp only [LengthIndependentData.periodLatticePoint, h1, s4, s2, hφ, LengthIndependentData.halfBaseModulus]
  constructor <;> simp <;> ring

theorem exists_periodLatticePoint_translate_im_le (P : LengthIndependentData) (hs : P.StandardHypotheses) (B : ℝ) (hB : P.baseBound ≤ B) (x : ℂ) : ∃ j k : ℤ,
    |(P.complexCoordinate 6 B (x + rectangularLatticePoint P.baseModulus j k)).re| ≤ P.collarLength B / 2 - P.collarMargin ∨
      (P.complexCoordinate 6 B (x + rectangularLatticePoint P.baseModulus j k) - ((B / 2 : ℝ) : ℂ) ∈ P.thickStrip 3 ∧
        |(P.complexCoordinate 6 B (x + rectangularLatticePoint P.baseModulus j k)).im| ≤ 2 * π) := by
  have hl := le_baseModulus_of_standardHypotheses P hs
  have hB0 := hs.isAdmissible.ten_mul_radius_le_stretchThreshold
  have hss := hs.isAdmissible.one_le_neckShift
  have hR : P.bumpRadius = P.baseModulus + 10 := rfl
  have hP0 : P.halfBaseModulus = P.baseModulus / 2 := rfl
  set s := P.collarLength B / 2 - P.collarMargin with hsdef
  have hs2 : B / 2 = s + P.bumpRadius + P.sliceParam + 2 := by
    simp only [s, LengthIndependentData.collarLength, LengthIndependentData.collarMargin, LengthIndependentData.halfBaseModulus]; ring
  have hPp : 0 < P.halfBaseModulus + B := by rw [hP0]; nlinarith
  set u := (P.complexCoordinate 6 B x).re
  set v := (P.complexCoordinate 6 B x).im
  set n : ℤ := ⌊(u + |s|) / (P.halfBaseModulus + B)⌋ with hn
  set w := v - 2 * π * n / 3
  set m : ℤ := ⌊(w + 2 * π) / (4 * π)⌋ with hm
  refine ⟨m, -n - 2 * m, ?_⟩
  rw [(hs.coordinateFamilySpec.complexCoordinate_map_add_latticePoint 6 B (by linarith) x m (-n - 2 * m)).1]
  obtain ⟨hre, him⟩ := periodLatticePoint_six_re_im P hs B m (-n - 2 * m)
  simp only [LengthIndependentData.thickStrip, Set.mem_ofPred_eq, Complex.sub_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, hre, him]
  push_cast
  have hn1 : (n : ℝ) ≤ (u + |s|) / (P.halfBaseModulus + B) := Int.floor_le _
  have hn2 : (u + |s|) / (P.halfBaseModulus + B) < n + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hPp] at hn1
  rw [div_lt_iff₀ hPp] at hn2
  have hπ : 0 < 4 * π := by positivity
  have hm1 : (m : ℝ) ≤ (w + 2 * π) / (4 * π) := Int.floor_le _
  have hm2 : (w + 2 * π) / (4 * π) < m + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hπ] at hm1
  rw [div_lt_iff₀ hπ] at hm2
  have eu : u + (2 * (m : ℝ) + (-(n : ℝ) - 2 * m)) * (P.halfBaseModulus + B) = u - n * (P.halfBaseModulus + B) := by ring
  have ev : v + (2 * π * (-(n : ℝ) - 2 * m) - (2 * m + (-(n : ℝ) - 2 * m)) * (4 * π / 3)) =
      w - 4 * π * m := by simp only [w]; ring
  rw [eu, ev]
  have hlo : -|s| ≤ u - n * (P.halfBaseModulus + B) := by nlinarith
  have hhi : u - n * (P.halfBaseModulus + B) < -|s| + (P.halfBaseModulus + B) := by nlinarith
  by_cases hst : |u - n * (P.halfBaseModulus + B)| ≤ s
  · exact Or.inl hst
  right
  push Not at hst
  have hsu : s ≤ u - n * (P.halfBaseModulus + B) := by
    rcases le_or_gt 0 s with h0 | h0
    · rw [abs_of_nonneg h0] at hlo
      rcases lt_abs.mp hst with h | h <;> linarith
    · rw [abs_of_neg h0] at hlo; linarith
  have hsa := le_abs_self s
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith
  · linarith
  · rw [abs_le]; constructor <;> nlinarith

theorem hasEndCharts_of_charts (P : LengthIndependentData) (hs : P.StandardHypotheses) [Fact HasUniformChartSpec] [Fact SmoothDiffeoFamilyClosure] [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold]
    (hcu : P.HasCuspCharts) (het : P.HasEndThickCharts) (hen : P.HasEndNeckCharts) : P.HasEndCharts := by
  obtain ⟨b, Ccu, hCcu, hcu⟩ := hcu
  set b' := max b 1 with hb'
  have hb1 : (1 : ℝ) ≤ b' := le_max_right _ _
  have hbb : b ≤ b' := le_max_left _ _
  obtain ⟨Cet, hCet, het⟩ := het b'
  obtain ⟨Cen, hCen, hen⟩ := hen
  set C := max Ccu (max Cet Cen) with hC
  have c1 : Ccu ≤ C := by simp [C]
  have c2 : Cet ≤ C := by simp [C]
  have c3 : Cen ≤ C := by simp [C]
  have hA := hs.isAdmissible.one_le_lengthOffset
  have hl := le_baseModulus_of_standardHypotheses P hs
  have hX : 0 < P.constants.lengthOffset + b' + 1 := by linarith
  have hpun := (Fact.out : PunctureEstimatesHold) P.baseModulus (by linarith)
  refine ⟨C, min (scaleOfModulus P.constants P.baseModulus) (1 / (2 * (P.constants.lengthOffset + b' + 1))), by linarith, ?_, ?_⟩
  · apply lt_min
    · simp only [scaleOfModulus]; apply inv_pos.mpr; linarith
    · positivity
  intro t ht0 ht1 B hB x₀ hx₀ htb
  have hTm : P.InScaleRange t := ⟨ht0, ht1.trans (min_le_left _ _)⟩
  have htb' : t * (P.constants.lengthOffset + b' + 1) ≤ 1 / 2 := by
    have h := ht1.trans (min_le_right _ _)
    calc t * (P.constants.lengthOffset + b' + 1) ≤ 1 / (2 * (P.constants.lengthOffset + b' + 1)) * (P.constants.lengthOffset + b' + 1) :=
          mul_le_mul_of_nonneg_right h hX.le
      _ = 1 / 2 := by field_simp
  have hbe0 := hs.cuspDepthProperties.cuspDepth_nonneg x₀
  have hCA : C ≤ C * (P.constants.lengthOffset + P.cuspDepthOfData x₀) := le_mul_of_one_le_right (by linarith) (by linarith)
  have hD : ∀ σ ∈ ({0} : Set ℝ), ∃ τ B', P.baseBound - 1 < B' ∧ (fun _ => P.fibreData t 6 B) σ = P.fibreData t τ B' :=
    fun _ _ => ⟨6, B, by linarith, rfl⟩
  have h0 : (0 : ℝ) ∈ ({0} : Set ℝ) := Set.mem_singleton 0
  by_cases hcusp : b' ≤ P.cuspDepthOfData x₀
  · obtain ⟨hySf, hbey, -, -⟩ := latticeReduce_mem_and_cuspDepth_eq P hs hx₀
    have hne : P.cuspDepthOfData x₀ ≠ 0 := by intro h; linarith
    have hy1 : ‖latticeReduce P.baseModulus x₀‖ < 1 := lt_of_le_of_lt (hs.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero x₀ hx₀ hne).1 (three_mul_exp_neg_two_mul_baseModulus_lt_one P hs)
    have h1 := hcu t hTm _ hySf hy1 (by rw [hbey]; linarith) (by rw [hbey]; exact htb)
      (fun _ => (6, B)) 0 {0} (fun _ => ⟨hB, fun h => absurd h (lt_irrefl _)⟩)
    have h2 := hasUniformChart_add_latticePoint P hs (Dd := fun _ => P.fibreData t 6 B) hD h0 (realLatticeIndex P.baseModulus x₀) (imagLatticeIndex x₀) (hasUniformChart_of_const_le h1 hCcu c1)
    rw [latticeReduce_add_latticePoint] at h2
    refine ⟨_, h2, Or.inl ?_⟩
    rw [hbey]; exact mul_le_mul_of_nonneg_right c1 (by linarith)
  push Not at hcusp
  obtain ⟨j, k, h⟩ := exists_periodLatticePoint_translate_im_le P hs B hB x₀
  have hx1 : x₀ + rectangularLatticePoint P.baseModulus j k ∈ offPunctures P.baseModulus := (hpun.isOpen_offPunctures_and_invariant.2 x₀ j k).1.mpr hx₀
  have hbe1 : P.cuspDepthOfData (x₀ + rectangularLatticePoint P.baseModulus j k) = P.cuspDepthOfData x₀ := hs.cuspDepthProperties.cuspDepth_add_latticePoint x₀ j k
  have back : ∀ m, P.HasSymmetricChart t C B (x₀ + rectangularLatticePoint P.baseModulus j k) m → P.HasSymmetricChart t C B x₀ m := by
    intro m hm
    have := hasUniformChart_add_latticePoint P hs (Dd := fun _ => P.fibreData t 6 B) hD h0 (-j) (-k) hm
    rwa [latticePoint_neg, add_neg_cancel_right] at this
  rcases h with hst | ⟨hy, him⟩
  · refine ⟨_, back _ (hasUniformChart_of_const_le (hen t B hB _ hst) hCen c3), Or.inr ⟨j, k, hst, ?_⟩⟩
    have hmg : 0 ≤ P.collarMargin := by simp only [LengthIndependentData.collarMargin, LengthIndependentData.bumpRadius]; linarith [hs.isAdmissible.one_le_neckShift]
    exact mul_le_mul_of_nonneg_right c3 (by linarith [abs_nonneg (P.complexCoordinate 6 B (x₀ + rectangularLatticePoint P.baseModulus j k)).re])
  · exact ⟨_, back _ (hasUniformChart_of_const_le (het t hTm htb' B hB _ hx1 (by rw [hbe1]; exact hcusp.le) hy him) hCet c2),
      Or.inl (c2.trans hCA)⟩

end MonopoleEquations.UniformChartAssembly
