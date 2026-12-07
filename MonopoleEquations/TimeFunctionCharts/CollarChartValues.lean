import MonopoleEquations.TimeFunctionCharts.BubbleGluingConditions
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.CollarChartBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem complexPairToRealFourSpace_apply_zero (z w : ℂ) : complexPairToRealFourSpace (z, w) 0 = z.re := by simp [complexPairToRealFourSpace]

theorem secondComplexCoord_complexPairToRealFourSpace (z w : ℂ) : secondComplexCoordinate (complexPairToRealFourSpace (z, w)) = w := by
  apply Complex.ext <;> simp [secondComplexCoordinate, realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem torusLattice_zero_zero (g : GluingData) : g.torusLattice 0 0 = 0 := by simp [GluingData.torusLattice]

theorem exp_two_le_thousand : Real.exp 2 ≤ 1000 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith [Real.exp_pos 1]

theorem inv_sixty_thousand_le_exp_neg_eleven : 1 / 60000 ≤ Real.exp (-11) := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 11 = Real.exp 1 ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
  have h11 : Real.exp 11 ≤ 60000 := by
    rw [e]
    calc Real.exp 1 ^ 11 ≤ (2.7182818286 : ℝ) ^ 11 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h.le 11
      _ ≤ 60000 := by norm_num
  rw [Real.exp_neg]
  rw [div_le_iff₀ (by norm_num), ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos 11)]
  linarith

theorem depth_bounds_of_largeParameters (a : DeformationData) (C₁ : ℝ) (hB : LargeParameters a C₁) :
    1 ≤ a.depth ∧ a.depth ^ (7 / 2 : ℝ) ≤ a.depth ^ 4 / 10 ^ 8 ∧ a.depth ^ (1 / 5 : ℝ) ≤ a.depth / 10 ^ 8 ∧
      a.lengthOffset * Real.exp 3 ≤ a.constantData.kappa * √a.depth ∧ a.lengthOffset + C₁ ≤ a.depth / 10 ^ 8 := by
  obtain ⟨ok, -, hN, hL, hA, -, hpq⟩ := hB
  obtain ⟨-, -, hC, hC1, hR, -, -, hA1, hk0, hk⟩ := ok.constant_bounds
  have hCB : 1 ≤ a.boundConstant := ok.constant_bounds.1
  have hX3 : Real.exp 3 ≤ Real.exp (a.constant * (a.capRadius + 8) + a.defaultRadius + 30) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have hX1 : 1 ≤ Real.exp (a.constant * (a.capRadius + 8) + a.defaultRadius + 30) :=
    le_trans (Real.one_le_exp (by norm_num)) hX3
  have hKB1 : a.lengthOffset + C₁ ≤ a.dominatingConstant C₁ := by
    unfold DeformationData.dominatingConstant; nlinarith
  have hKB3 : a.lengthOffset * Real.exp 3 ≤ a.dominatingConstant C₁ := by
    unfold DeformationData.dominatingConstant; nlinarith [Real.exp_pos 3]
  have hKB : 1 ≤ a.dominatingConstant C₁ := by
    have : (1:ℝ) ≤ a.lengthOffset + C₁ := by linarith
    linarith
  have hL0 : 0 < a.depth := by linarith
  have p1 := hpq (7 / 2) 4 (by norm_num)
  have p2 := hpq (1 / 5) 1 (by norm_num)
  have p3 := hpq 0 (1 / 2) (by norm_num)
  have p4 := hpq 0 1 (by norm_num)
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at p1
  rw [Real.rpow_one] at p2 p4
  rw [Real.rpow_zero, mul_one] at p3 p4
  rw [← Real.sqrt_eq_rpow] at p3
  have q1 : 0 ≤ a.depth ^ (7 / 2 : ℝ) := Real.rpow_nonneg hL0.le _
  have q2 : 0 ≤ a.depth ^ (1 / 5 : ℝ) := Real.rpow_nonneg hL0.le _
  have q3 : 0 ≤ a.depth ^ 4 := by positivity
  refine ⟨hL, ?_, ?_, by linarith, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

theorem abs_arctanSinh_lt_of_abs_lt (hgd : ArctanSinhProperties) {n : ℝ} (hn : |n| < 12) : |TubeModelGeometry.arctanSinh n| < TubeModelGeometry.arctanSinh 12 := by
  have hm := hgd.2.1
  have hodd := ((hgd.2.2.1 12).1)
  rw [abs_lt] at hn ⊢
  exact ⟨by rw [← hodd]; exact hm hn.1, hm hn.2⟩

theorem one_div_le_half_sub_arctanSinh_div_pi (hgd : ArctanSinhProperties) {h : ℝ} (hh : h < 11) : 1 / 200000 ≤ 1 / 2 - TubeModelGeometry.arctanSinh h / π := by
  have h1 := ((hgd.2.2.1 11).2.2.2.2 (by norm_num)).1
  have h2 : TubeModelGeometry.arctanSinh h < TubeModelGeometry.arctanSinh 11 := hgd.2.1 hh
  have h3 := inv_sixty_thousand_le_exp_neg_eleven
  have hp := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  have : 1 / 2 - TubeModelGeometry.arctanSinh h / π = (π / 2 - TubeModelGeometry.arctanSinh h) / π := by field_simp
  rw [this, le_div_iff₀ (by linarith)]
  nlinarith

theorem collarChartValues_of_largeParameters (hgd : ArctanSinhProperties) (hhh : CollarHeightSpec) (a : DeformationData) (C₁ : ℝ) (hB : LargeParameters a C₁) (hS : ScheduleProperties a)
    (hG : GeometricProperties a) : CollarChartValues a := by
  obtain ⟨hL1, hL72, hL15, hAk, hAC⟩ := depth_bounds_of_largeParameters a C₁ hB
  have ok := hB.1
  have hA1 : 1 ≤ a.lengthOffset := ok.constant_bounds.2.2.2.2.2.2.2.1
  have hL0 : 0 < a.depth := by linarith
  intro s y hy
  obtain ⟨hy0, hy2l, hy2u⟩ := hy
  have hr0 : TubeModelGeometry.invTubeRadius = 1 / 1000 := rfl
  rw [hr0] at hy2l
  have hy0' : |y 0| < 12 := by linarith
  set x := a.collar.collarChart y with hxdef
  have hx0 : x 0 = collarHeight a.constantData.constants a.depth (y 2) := by
    rw [hxdef, ExtendedCollar.collarChart, complexPairToRealFourSpace_apply_zero, ok.isAdaptedExtendedCollar.1]; simp; rfl
  have hz : secondComplexCoordinate x = a.collar.collarMap (y 1, y 0) := by rw [hxdef, ExtendedCollar.collarChart, secondComplexCoord_complexPairToRealFourSpace]
  have hzB' : secondComplexCoordinate x ∈ a.constantData.gluing.cuspComplementBoundedLog := by rw [hz]; exact (ok.isAdaptedExtendedCollar.2 (y 1) (y 0) hy0).1
  have hbe : a.constantData.baseData.depth (secondComplexCoordinate x) = 0 := by rw [hz]; exact (ok.isAdaptedExtendedCollar.2 (y 1) (y 0) hy0).2
  have hZA : x ∈ chartCuspComplement a.constantData.gluing := hzB'.1
  obtain ⟨-, -, -, -, -, -, hth, hwidthOne, -, -, -⟩ := hG
  obtain ⟨-, -, hbeT, -, -, hHH, -, -⟩ := hth s x hZA
  obtain ⟨-, -, -, -, -, -, -, -, -, hS'⟩ := hS
  obtain ⟨hyy, hsf, hsg, hpp, -⟩ := hS' s
  set x' := a.pathGeometricChart s x with hx'
  set M := a.constantData.widthOfDepth (DeformationData.widthParameter s) 0 with hMdef
  have hMM : a.constantData.widthAt (DeformationData.widthParameter s) x' = M := by unfold BubblingData.widthAt; rw [hbeT, hbe]
  have hXX : a.constantData.shiftedHeight x' = BubblingData.height x' := by unfold BubblingData.shiftedHeight; rw [hbeT, hbe]; ring
  have habs : |y 2| ≤ 11 := by rw [abs_le]; constructor <;> linarith
  have h1 : BubblingData.height x' = M * (1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π) := by
    have := ((hHH (y 2) habs).2).1 hx0
    rw [hXX, hMM] at this; exact this
  have hML : 2 * a.depth ≤ a.constantData.fullWidth := by
    show 2 * a.depth ≤ 2 * a.constantData.gluing.depth + 2 * a.constantData.constants.lengthOffset
    have : a.depth = a.constantData.gluing.depth := rfl
    have : (1:ℝ) ≤ a.constantData.constants.lengthOffset := hA1
    linarith
  have hM : a.constantData.fullWidth ≤ M := by
    rw [hMdef]; unfold BubblingData.widthOfDepth
    have h0 : 0 ≤ a.constantData.widthExponent (DeformationData.widthParameter s) * smoothStep (Real.log (a.constantData.kappa * a.constantData.gluing.depth / (a.constantData.constants.lengthOffset + 0)) / (Real.log a.constantData.gluing.depth / 2)) :=
      mul_nonneg hyy (Real.smoothTransition.nonneg _)
    have := Real.one_le_exp h0
    have hp : 0 ≤ a.constantData.fullWidth := by linarith
    nlinarith
  have hMpos : 0 < M := by linarith
  have hc := one_div_le_half_sub_arctanSinh_div_pi hgd hy2u
  set c := 1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π with hcdef
  have hah0 : 0 < BubblingData.height x' := by rw [h1]; exact mul_pos hMpos (by linarith)
  have eL : a.depth = a.constantData.gluing.depth := rfl
  have eA : a.lengthOffset = a.constantData.constants.lengthOffset := rfl
  have hk0 : 0 < a.constantData.kappa := ok.constant_bounds.2.2.2.2.2.2.2.2.1
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold DeformationData.geometricHeight; rw [hMM, h1]
    have e : π * (M * c) / (2 * M) = π * c / 2 := by field_simp
    rw [e]; exact (hgd.2.2.1 (y 2)).2.2.2.1
  · set σ := a.foldValue s with hσdef
    have hcol := ok.baseGeometry.coord_collar_eq σ hsf.1
    have hell := (ok.baseGeometry.length_bounds_and_period σ hsf.1).1
    have hZre : ((a.constantData.baseData.baseData σ).coord (secondComplexCoordinate x + a.constantData.gluing.torusLattice 0 0)).re = 2 * (TubeModelGeometry.arctanSinh (y 0) / a.constantData.baseData.periodScale σ) := by
      rw [torusLattice_zero_zero, add_zero, hz, hcol.1 (y 1) (y 0) hy0']; simp
    unfold DeformationData.InStrip; rw [hZre]
    have hg := abs_arctanSinh_lt_of_abs_lt hgd hy0'
    rw [abs_lt] at hg ⊢
    have q1 : 2 * TubeModelGeometry.arctanSinh (y 0) / a.constantData.baseData.periodScale σ < 2 * TubeModelGeometry.arctanSinh 12 / a.constantData.baseData.periodScale σ :=
      (div_lt_div_iff_of_pos_right hell).mpr (by linarith)
    have q2 : -(2 * TubeModelGeometry.arctanSinh 12) / a.constantData.baseData.periodScale σ < 2 * TubeModelGeometry.arctanSinh (y 0) / a.constantData.baseData.periodScale σ :=
      (div_lt_div_iff_of_pos_right hell).mpr (by linarith)
    have k1 : 2 * (TubeModelGeometry.arctanSinh (y 0) / a.constantData.baseData.periodScale σ) = 2 * TubeModelGeometry.arctanSinh (y 0) / a.constantData.baseData.periodScale σ := by ring
    have k2 : -(2 * TubeModelGeometry.arctanSinh 12) / a.constantData.baseData.periodScale σ = -(TubeModelGeometry.arctanSinh 12 * 2 / a.constantData.baseData.periodScale σ) := by ring
    have k3 : 2 * TubeModelGeometry.arctanSinh 12 / a.constantData.baseData.periodScale σ = TubeModelGeometry.arctanSinh 12 * 2 / a.constantData.baseData.periodScale σ := by ring
    have hc2 := hcol.2
    constructor <;> linarith
  · set σ := a.foldValue s with hσdef
    have hcol := ok.baseGeometry.coord_collar_eq σ hsf.1
    have hell := (ok.baseGeometry.length_bounds_and_period σ hsf.1).1
    have hZre : ((a.constantData.baseData.baseData σ).coord (secondComplexCoordinate x + a.constantData.gluing.torusLattice 0 0)).re = 2 * (TubeModelGeometry.arctanSinh (y 0) / a.constantData.baseData.periodScale σ) := by
      rw [torusLattice_zero_zero, add_zero, hz, hcol.1 (y 1) (y 0) hy0']; simp
    show Real.arsinh (Real.tan (a.constantData.baseData.periodScale σ * ((a.constantData.baseData.baseData σ).coord (secondComplexCoordinate x + a.constantData.gluing.torusLattice 0 0)).re / 2)) = y 0
    rw [hZre]
    have e : a.constantData.baseData.periodScale σ * (2 * (TubeModelGeometry.arctanSinh (y 0) / a.constantData.baseData.periodScale σ)) / 2 = TubeModelGeometry.arctanSinh (y 0) := by field_simp
    rw [e]; exact (hgd.2.2.1 (y 0)).2.2.1
  · intro t ht
    apply (hsg t).2.2.1
    have ht1 : M * c / 4 ≤ t := by rw [← h1]; exact ht.1
    by_cases hsixth : s ≤ 1 / 6
    · left
      have hp1 := (hpp (by linarith)).1
      have hMeq : M = a.constantData.fullWidth * a.depth ^ 3 := by rw [hMdef, hp1]; exact hwidthOne 1 le_rfl
      have hdepth_le : 2 * a.depth ^ 4 ≤ M := by rw [hMeq]; nlinarith [pow_pos hL0 3]
      have := mul_le_mul hdepth_le hc (by norm_num) hMpos.le
      linarith
    · right
      refine ⟨by linarith, ?_⟩
      have := mul_le_mul (hML.trans hM) hc (by norm_num) hMpos.le
      linarith
  · have hh0 := (ok.lowest_order_estimate.2.2.2 (secondComplexCoordinate x) hzB'.1).2.2.2.1
    unfold heightExcess at hh0; rw [hbe] at hh0
    have hH := ((hhh a.constantData.constants a.depth hA1 hB.2.2.2.2.1).2.1 (y 2)).2.2.2.2 hy2u
    show a.depth / 10 ^ 6 ≤ piecewiseDepth a.constantData.constants a.constantData.gluing (secondComplexCoordinate x) - x 0
    rw [hx0]
    linarith
  · unfold DeformationData.geometricCutoff
    have hwS : s ≤ 1 / 6 → a.seamCutoff x' = 0 := by
      intro hsixth; unfold DeformationData.seamCutoff
      have hp1 := (hpp (by linarith)).1
      have hMeq : M = a.constantData.fullWidth * a.depth ^ 3 := by rw [hMdef, hp1]; exact hwidthOne 1 le_rfl
      have hdepth_le : 2 * a.depth ^ 4 ≤ M := by rw [hMeq]; nlinarith [pow_pos hL0 3]
      have hmc := mul_le_mul hdepth_le hc (by norm_num) hMpos.le
      have hq : 0 ≤ a.depth ^ (7 / 2 : ℝ) := Real.rpow_nonneg hL0.le _
      have he := mul_le_mul_of_nonneg_right exp_two_le_thousand hq
      have hge : Real.exp 2 * a.depth ^ (7 / 2 : ℝ) ≤ BubblingData.height x' := by rw [h1]; linarith
      have h0 : smoothStep (7 / 2 * Real.log a.depth + 2 - Real.log (BubblingData.height x')) = 0 := by
        apply Real.smoothTransition.zero_of_nonpos
        have hlog := Real.log_le_log (mul_pos (Real.exp_pos 2) (Real.rpow_pos_of_pos hL0 _)) hge
        rw [Real.log_mul (Real.exp_pos 2).ne' (Real.rpow_pos_of_pos hL0 _).ne', Real.log_exp,
          Real.log_rpow hL0] at hlog
        linarith
      rw [h0]; ring
    have hwK : a.dislocationCutoff (DeformationData.widthParameter s) x' = 0 := by
      unfold DeformationData.dislocationCutoff
      have h0 : smoothStep (Real.log ((a.lengthOffset + a.constantData.baseDepth x') / (a.constantData.kappa * √a.depth)) + 3) = 0 := by
        apply Real.smoothTransition.zero_of_nonpos
        rw [hbeT, hbe, add_zero]
        have hsq : 0 < √a.depth := Real.sqrt_pos.mpr hL0
        have hden : 0 < a.constantData.kappa * √a.depth := mul_pos hk0 hsq
        rw [Real.log_div (by linarith) hden.ne']
        have hlog := Real.log_le_log (mul_pos (by linarith) (Real.exp_pos 3)) hAk
        rw [Real.log_mul (by linarith) (Real.exp_pos 3).ne', Real.log_exp] at hlog
        linarith
      rw [h0]; ring
    by_cases h6 : s ≤ 1 / 6
    · rw [if_pos h6, if_pos (by linarith), hwS h6, hwK]; ring
    · rw [if_neg h6]; split_ifs <;> simp [hwK]

end MonopoleEquations.CollarChartBounds

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.CollarChartBounds

theorem collarChartValuesForAdmissible_holds [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible] [Fact ArctanSinhProperties] [Fact SchedulePropertiesHold] [Fact CollarHeightSpec] : CollarChartValuesForAdmissible := by
  have hb : HoldsForAdmissibleData fun a _ => ∃ C₁, LargeParameters a C₁ := (Fact.out : LargeParametersForAdmissible)
  have hg : HoldsForAdmissibleData fun a _ => GeometricProperties a := (Fact.out : GeometricPropertiesForAdmissible)
  have hs : HoldsForAdmissibleData fun a _ => ScheduleProperties a := (Fact.out : SchedulePropertiesHold)
  have h := HoldsForAdmissibleData.and_const (HoldsForAdmissibleData.and_const hb hg) hs
  exact HoldsForAdmissibleData.mono h fun a _ _ _ _ hh =>
    collarChartValues_of_largeParameters Fact.out Fact.out a hh.1.1.choose hh.1.1.choose_spec hh.2 hh.1.2

instance instFactCollarChartValuesForAdmissible [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible] [Fact ArctanSinhProperties]
    [Fact SchedulePropertiesHold] [Fact CollarHeightSpec] : Fact CollarChartValuesForAdmissible := ⟨collarChartValuesForAdmissible_holds⟩

end MonopoleEquations.BubbleGluing
