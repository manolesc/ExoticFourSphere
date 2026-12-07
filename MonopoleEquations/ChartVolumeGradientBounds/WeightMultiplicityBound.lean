import MonopoleEquations.ChartVolumeGradientBounds.WeightChoiceEstimates
open scoped ContDiff Topology Real ComplexConjugate Manifold ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace WeightChoice
open MonopoleEquations.StripHeightEstimates

set_option maxHeartbeats 1600000 in
theorem weight_mul_two_mul_le_one (a : DeformationData) (C₁ C' : ℝ) (ok : a.IsAdmissible C₁) (hS : ScheduleProperties a) (hT : DepthMapProperties a) (hU : CollarTubeProperties a)
    (hL : TimeFunctionLocalization a C') (hR : CutoffFunctionProperties) (hN : ParameterInequalities a.lengthOffset a.boundConstant a.constant a.capRadius a.radiusOffset a.depth) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ a.innerRegion, -2 ≤ a.timeFunction s x → ∀ (n : ℕ) (m : ℝ),
      (n : ℝ) ≤ (1 + BubblingData.height (a.pathGeometricChart s x)) * m →
      a.constantData.BaseMultiplicityBound a.boundConstant (a.schedule s (BubblingData.height (a.pathGeometricChart s x))) (secondComplexCoordinate x) m → a.weight s * (2 * n : ℕ) ≤ 1 := by
  intro s _ x hx hτ n m hn hm
  obtain ⟨hCB, -, hC, -, hR0, -, -, hA, -, -⟩ := ok.constant_bounds
  obtain ⟨hL1, hLA, c1, c2, c3, c4, c5, c6⟩ := hN hA hCB hC hR0
  have hL0 : 0 < a.depth := by linarith
  have hxU : x ∈ a.domainAwayFromTube := (ok.domain_estimate a.collar ok.isAdaptedExtendedCollar).2.1 hx
  obtain ⟨-, -, -, -, -, -, -, -, -, hSs⟩ := hS
  obtain ⟨hyy, hsf, hsgt, -, hp46, hp56, hst6, -, -, hlL3, -⟩ := hSs s
  have hzB : secondComplexCoordinate x ∈ a.constantData.gluing.cuspComplement := hx.1.1
  set ah := BubblingData.height (a.pathGeometricChart s x) with hah
  obtain ⟨hah20, hXX⟩ := (hT s).2 x hx
  have hah0 : 0 < ah := lt_of_lt_of_le (by positivity) hah20
  have hcast : (((2 * n : ℕ) : ℝ)) = 2 * (n : ℝ) := by push_cast; ring
  rw [hcast]
  set E := Real.exp (a.constant * (a.capRadius + 4) + 1) with hE
  have hloc : -2 ≤ a.initialTimeFunction x → ah ≤ a.depth ^ (1 / 4 : ℝ) * E := by
    intro h
    have h1 := (hL x hxU).1 h
    have h2 : logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.depth / 10 ^ 7 := by linarith
    have h3 := ((hT s).1 x hxU).2.2.2.1 (Or.inl h2)
    rw [hah, h3]; exact h1
  have hl0 : 0 < a.periodScale s := lt_of_lt_of_le (by positivity) hlL3
  have hsgsf := schedule_le_foldValue a C₁ ok s ah
  have hmb : m ≤ a.boundConstant * max a.depth (π / a.periodScale s) :=
    le_mul_max_of_baseMultiplicityBound a.constantData (by linarith) hm hl0 (fun hd => ok.baseGeometry.antitoneOn_length.1 hd hsf.1 hsgsf)
  have hE0 : 0 ≤ a.depth ^ (1 / 4 : ℝ) * E := by positivity
  by_cases hs56 : s ≤ 5 / 6
  · have hτb : -2 ≤ a.initialTimeFunction x := by
      have h6 := hst6 hs56
      simpa [DeformationData.timeFunction, h6] using hτ
    have hahb := hloc hτb
    have hW : a.weight s = min a.depth⁻¹ (a.periodScale s) * a.depth ^ (-1 / 3 : ℝ) := by simp [DeformationData.weight, hs56]
    have hmm : min a.depth⁻¹ (a.periodScale s) * max a.depth (π / a.periodScale s) ≤ π := by
      rcases le_total a.depth (π / a.periodScale s) with h | h
      · rw [max_eq_right h]
        calc min a.depth⁻¹ (a.periodScale s) * (π / a.periodScale s) ≤ a.periodScale s * (π / a.periodScale s) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = π := by field_simp
      · rw [max_eq_left h]
        calc min a.depth⁻¹ (a.periodScale s) * a.depth ≤ a.depth⁻¹ * a.depth :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hL0.le
          _ = 1 := by field_simp
          _ ≤ π := by linarith [Real.pi_gt_three]
    have hn2 : (n : ℝ) ≤ (1 + a.depth ^ (1 / 4 : ℝ) * E) * (a.boundConstant * max a.depth (π / a.periodScale s)) := by
      calc (n : ℝ) ≤ (1 + ah) * m := hn
        _ ≤ (1 + ah) * (a.boundConstant * max a.depth (π / a.periodScale s)) := by gcongr
        _ ≤ (1 + a.depth ^ (1 / 4 : ℝ) * E) * (a.boundConstant * max a.depth (π / a.periodScale s)) := by
            gcongr
    rw [hW]
    have hmin0 : 0 ≤ min a.depth⁻¹ (a.periodScale s) := le_min (by positivity) hl0.le
    have hp : 0 ≤ a.depth ^ (-1 / 3 : ℝ) := by positivity
    calc min a.depth⁻¹ (a.periodScale s) * a.depth ^ (-1 / 3 : ℝ) * (2 * n)
        ≤ min a.depth⁻¹ (a.periodScale s) * a.depth ^ (-1 / 3 : ℝ) *
          (2 * ((1 + a.depth ^ (1 / 4 : ℝ) * E) * (a.boundConstant * max a.depth (π / a.periodScale s)))) := by gcongr
      _ = 2 * a.boundConstant * (1 + a.depth ^ (1 / 4 : ℝ) * E) * a.depth ^ (-1 / 3 : ℝ) *
          (min a.depth⁻¹ (a.periodScale s) * max a.depth (π / a.periodScale s)) := by ring
      _ ≤ 2 * a.boundConstant * (1 + a.depth ^ (1 / 4 : ℝ) * E) * a.depth ^ (-1 / 3 : ℝ) * π := by
          gcongr
      _ = 2 * π * a.boundConstant * (1 + a.depth ^ (1 / 4 : ℝ) * E) * a.depth ^ (-1 / 3 : ℝ) := by ring
      _ ≤ 1 := c2
  · have hs56' : 5 / 6 ≤ s := le_of_lt (not_le.mp hs56)
    have hW : a.weight s = Real.exp (a.radiusOffset / 2) / a.depth ^ 4 := by simp [DeformationData.weight, hs56]
    obtain ⟨hsfd, hlL⟩ := hp56 hs56'
    obtain ⟨hpp, hyy0⟩ := hp46 (by linarith)
    have he0 : 0 ≤ Real.exp (a.radiusOffset / 2) := (Real.exp_pos _).le
    have hmax : m ≤ a.boundConstant * (π * a.depth ^ 3) := by
      refine hmb.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by linarith))
      · have : a.depth ≤ a.depth ^ 3 := by
          calc a.depth = a.depth ^ 1 := (pow_one _).symm
            _ ≤ a.depth ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
        nlinarith [Real.pi_gt_three]
      · rw [hlL, div_inv_eq_mul]
    have key_small : ah ≤ a.depth ^ (1 / 4 : ℝ) * E + 2 * a.depth ^ (1 / 5 : ℝ) →
        a.weight s * (2 * n) ≤ 1 := by
      intro hsm
      refine mul_two_mul_le_one_of_le hW he0 ?_ c3
      calc (n : ℝ) ≤ (1 + ah) * m := hn
        _ ≤ (1 + ah) * (a.boundConstant * (π * a.depth ^ 3)) := by gcongr
        _ ≤ _ := by gcongr
    have h15 : 0 ≤ a.depth ^ (1 / 5 : ℝ) := by positivity
    rcases le_initialTimeFunction_or_le_terminalTimeFunction a s x hτ with hb | ht
    · exact key_small ((hloc hb).trans (by linarith))
    by_cases hsm : ah ≤ a.depth ^ (1 / 4 : ℝ) * E + 2 * a.depth ^ (1 / 5 : ℝ)
    · exact key_small hsm
    replace hsm := lt_of_not_ge hsm
    have h2a : 2 * a.depth ^ (1 / 5 : ℝ) ≤ ah := by linarith
    have hσ : a.schedule s ah = a.deformationTime + 1 := ((hsgt ah).2.2.1 (Or.inr ⟨by linarith, h2a⟩)).trans hsfd
    rw [hσ] at hm
    have hz : (realFourSpaceToComplexPair (a.pathGeometricChart s x)).2 = secondComplexCoordinate x := by simp [DeformationData.pathGeometricChart, geometricChart, realFourSpaceToComplexPair, secondComplexCoordinate]
    have hbe : 0 ≤ a.constantData.baseDepth (a.pathGeometricChart s x) := by
      show 0 ≤ a.constantData.baseData.depth (realFourSpaceToComplexPair (a.pathGeometricChart s x)).2
      rw [hz]; exact (ok.lowest_order_estimate.2.2.2 _ hzB).2.1
    have hyy1 : a.constantData.widthExponent (-1) = 0 := by rw [← hpp]; exact hyy0
    have hMM : ∀ y, a.constantData.widthAt (-1) y = a.constantData.fullWidth := by intro y; simp [BubblingData.widthAt, BubblingData.widthOfDepth, hyy1]
    have hML : a.constantData.fullWidth = 2 * a.depth + 2 * a.lengthOffset := rfl
    rw [hpp, hMM] at hXX
    have hahML : ah ≤ a.constantData.fullWidth / 2 := by
      have : a.constantData.shiftedHeight (a.pathGeometricChart s x) = ah + a.constantData.baseDepth (a.pathGeometricChart s x) / 2 := rfl
      linarith
    have hahLA : ah ≤ a.depth + a.lengthOffset := by rw [hML] at hahML; linarith
    have hcount : ∀ B, m ≤ B → 0 ≤ B → (n : ℝ) ≤ (1 + (a.depth + a.lengthOffset)) * B := by
      intro B hB hB0
      calc (n : ℝ) ≤ (1 + ah) * m := hn
        _ ≤ (1 + ah) * B := by gcongr
        _ ≤ (1 + (a.depth + a.lengthOffset)) * B := by gcongr
    rcases hm with ⟨hm1, -⟩ | ⟨-, j, k, hjk, hm2⟩
    · exact mul_two_mul_le_one_of_le hW he0 (hcount _ hm1 (by positivity)) c4
    rcases hjk.lt_or_eq with hlt | heq
    swap
    · have hmg := ok.baseGeometry.threshold_margin_bounds.2.2.2
      have : m ≤ a.boundConstant * a.boundConstant := by
        rw [heq] at hm2
        calc m ≤ _ := hm2
          _ = a.boundConstant * a.constantData.baseData.stripMargin := by ring
          _ ≤ a.boundConstant * a.boundConstant := by gcongr
      exact mul_two_mul_le_one_of_le hW he0 (hcount _ this (by positivity)) c5
    have hmg1 : 1 ≤ a.constantData.baseData.stripMargin := ok.baseGeometry.threshold_margin_bounds.2.2.1
    have hell : a.constantData.baseData.periodScale (a.deformationTime + 1) = (a.depth ^ 3)⁻¹ := ok.baseGeometry.antitoneOn_length.2.2
    set X := ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate x + a.constantData.gluing.torusLattice j k)).re with hXdef
    have hIn : a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x) := hlt
    have hex : ∃ jk : ℤ × ℤ, a.InStrip (a.deformationTime + 1) jk.1 jk.2 (secondComplexCoordinate x) := ⟨(j, k), hIn⟩
    have hre := (hU s).2.2.1 (a.deformationTime + 1) (by linarith) (secondComplexCoordinate x) hzB j k hex.choose.1 hex.choose.2 hIn
      hex.choose_spec
    have hΘ1 : a.pathGeometricChart 1 = a.pathGeometricChart s := by
      have hp1 := ((hSs 1).2.2.2.2.1 (by norm_num)).1
      show geometricChart _ _ _ _ _ (a.constantData.widthExponent (DeformationData.widthParameter 1)) = geometricChart _ _ _ _ _ (a.constantData.widthExponent (DeformationData.widthParameter s))
      rw [hp1, hpp]
    have hhG : a.geometricHeight (-1) (a.pathGeometricChart 1 x) = -Real.log (Real.tan (π * ah / (2 * a.constantData.fullWidth))) := by
      rw [hΘ1]
      show -Real.log (Real.tan (π * BubblingData.height (a.pathGeometricChart s x) / (2 * a.constantData.widthAt (-1) (a.pathGeometricChart s x)))) = _
      rw [hMM]
    have hnvX : a.constantData.stripCoord (a.deformationTime + 1) hex.choose.1 hex.choose.2 x =
        Real.arsinh (Real.tan (a.constantData.baseData.periodScale (a.deformationTime + 1) * X / 2)) := by
      rw [hXdef, hre]; rfl
    obtain ⟨hh0, hahh⟩ := neg_log_tan_nonneg_and_le_mul_exp hah0 hahML
    set hh := -Real.log (Real.tan (π * ah / (2 * a.constantData.fullWidth))) with hhdef
    set nv := Real.arsinh (Real.tan (a.constantData.baseData.periodScale (a.deformationTime + 1) * X / 2)) with hnv
    have hrE : a.radius x = ‖(⟨nv, hh⟩ : ℂ)‖ := by
      unfold DeformationData.radius; rw [dif_pos hex, hhG, hnvX]
    have hrE1 : a.radiusOffset - 2 * a.constant ≤ a.radius x := ((hR.timeProfile_properties a hC hR0).2.2.2.2 (a.radius x)).2.2.2.2.2 ht
    have hrE2 : a.radius x ≤ |nv| + hh := by
      rw [hrE]
      have := Complex.norm_le_abs_re_add_abs_im (⟨nv, hh⟩ : ℂ)
      simpa [abs_of_nonneg hh0] using this
    have hℓ0 : 0 < a.constantData.baseData.periodScale (a.deformationTime + 1) := by rw [hell]; positivity
    have hXlt : |X| < π / a.constantData.baseData.periodScale (a.deformationTime + 1) := by linarith
    have hst := pi_div_sub_abs_le_mul_exp_neg_abs_arsinh_tan hℓ0 hXlt
    rw [← hnv] at hst
    have hπℓ : 2 * π / a.constantData.baseData.periodScale (a.deformationTime + 1) = 2 * π * a.depth ^ 3 := by rw [hell, div_inv_eq_mul]
    rw [hπℓ] at hst
    set M1 := a.boundConstant * (2 * π * a.depth ^ 3) * Real.exp (-|nv|) with hM1
    have hm1 : m ≤ M1 := by
      calc m ≤ a.boundConstant * (π / a.constantData.baseData.periodScale (a.deformationTime + 1) - |X|) := hm2
        _ ≤ a.boundConstant * (2 * π * a.depth ^ 3 * Real.exp (-|nv|)) := by gcongr
        _ = M1 := by ring
    have hM10 : 0 ≤ M1 := by positivity
    have hexp1 : Real.exp (-|nv|) ≤ 1 :=
      (Real.exp_le_exp.mpr (by linarith [abs_nonneg nv] : -|nv| ≤ 0)).trans_eq Real.exp_zero
    have hexp2 : Real.exp (-|nv|) * Real.exp (-hh) ≤ Real.exp (2 * a.constant - a.radiusOffset) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    refine mul_two_mul_le_one_of_le hW he0 ?_ c6
    have e1 : M1 ≤ a.boundConstant * (2 * π * a.depth ^ 3) := by
      calc M1 = a.boundConstant * (2 * π * a.depth ^ 3) * Real.exp (-|nv|) := rfl
        _ ≤ a.boundConstant * (2 * π * a.depth ^ 3) * 1 := by gcongr
        _ = _ := by ring
    have e2 : a.constantData.fullWidth * Real.exp (-hh) * M1 = (2 * a.depth + 2 * a.lengthOffset) * (a.boundConstant * (2 * π * a.depth ^ 3)) *
        (Real.exp (-|nv|) * Real.exp (-hh)) := by rw [hML, hM1]; ring
    have e3 : (2 * a.depth + 2 * a.lengthOffset) * (a.boundConstant * (2 * π * a.depth ^ 3)) * (Real.exp (-|nv|) * Real.exp (-hh)) ≤
        (2 * a.depth + 2 * a.lengthOffset) * (a.boundConstant * (2 * π * a.depth ^ 3)) * Real.exp (2 * a.constant - a.radiusOffset) := by
      gcongr
    calc (n : ℝ) ≤ (1 + ah) * m := hn
      _ = m + ah * m := by ring
      _ ≤ M1 + ah * M1 := by gcongr
      _ ≤ M1 + a.constantData.fullWidth * Real.exp (-hh) * M1 := by gcongr
      _ ≤ _ := by linarith

end WeightChoice

open MonopoleEquations.BubbleGluing.WeightChoice in
theorem weightTimesMultiplicityLeOne_of_properties [Fact SchedulePropertiesHold] [Fact GeometricChartPropertiesHold] [Fact CollarTubePropertiesHold] [Fact TimeFunctionLocalizationHolds] [Fact CutoffFunctionProperties] : WeightTimesMultiplicityLeOne := by
  have h1 : HoldsForAdmissibleData fun a _ => ScheduleProperties a ∧ DepthMapProperties a := HoldsForAdmissibleData.and_const (Fact.out : SchedulePropertiesHold) (Fact.out : GeometricChartPropertiesHold)
  have h2 : HoldsForAdmissibleData fun a _ => (ScheduleProperties a ∧ DepthMapProperties a) ∧ CollarTubeProperties a := HoldsForAdmissibleData.and_const h1 (Fact.out : CollarTubePropertiesHold)
  have h3 := HoldsForAdmissibleData.and h2 (Fact.out : TimeFunctionLocalizationHolds)
  have hnum := HoldsForAdmissibleData.of_eventually_large (N := fun c _ CB _ C _ R _ _ _ R₁ L => MonopoleEquations.StripHeightEstimates.ParameterInequalities c.lengthOffset CB C R R₁ L)
    (fun c _ CB _ C _ R _ _ _ => MonopoleEquations.StripHeightEstimates.eventually_parameterInequalities c.lengthOffset CB C R)
  have h4 := HoldsForAdmissibleData.and h3 hnum
  refine HoldsForAdmissibleData.mono h4 ?_
  intro a C' C₁ _ ok h
  obtain ⟨D₁, _, _, _, _, _, ⟨_, C₂, _, _, _, _, ⟨⟨hS, hT⟩, hU⟩, hL⟩, ⟨_, _, hN⟩⟩ := h
  exact weight_mul_two_mul_le_one a C₁ C₂ ok hS hT hU hL Fact.out hN

instance instFactWeightTimesMultiplicityLeOne [Fact SchedulePropertiesHold] [Fact GeometricChartPropertiesHold] [Fact CollarTubePropertiesHold]
    [Fact TimeFunctionLocalizationHolds] [Fact CutoffFunctionProperties] : Fact WeightTimesMultiplicityLeOne := ⟨weightTimesMultiplicityLeOne_of_properties⟩

end MonopoleEquations.BubbleGluing
