import MonopoleEquations.TimeFunctionCharts.EndpointChartPreimageChoice
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.EndpointChartConstruction
open MonopoleEquations MonopoleEquations.BubbleGluing

def prongBaseCoord (l : ℝ) (y : RealFourSpace) : ℂ :=
  2 * ((TubeModelGeometry.arctanSinh (y 0) / l : ℝ) + (y 1 + 2 / 3 * TubeModelGeometry.argStep (y 0) : ℝ) * Complex.I)

lemma re_prongBaseCoord (l : ℝ) (y : RealFourSpace) : (prongBaseCoord l y).re = 2 * (TubeModelGeometry.arctanSinh (y 0) / l) := by simp [prongBaseCoord]

def geometricChartPoint (M : ℝ) (S : Set ℂ) (Zf : ℂ → ℂ) (l : ℝ) (y : RealFourSpace) : RealFourSpace :=
  complexPairToRealFourSpace (⟨-(M * (1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π)), y 3⟩, preimageChoice S Zf (prongBaseCoord l y))

lemma contDiff_prongBaseCoord (hgd : ArctanSinhProperties) (hA : TubeModelGeometry.ArgumentFormProperties) (l : ℝ) : ContDiff ℝ ∞ (prongBaseCoord l) := by
  have hg := hgd.1
  have hS := hA.contDiff.2
  have c0 := contDiff_coord 0
  have c1 := contDiff_coord 1
  unfold prongBaseCoord
  have e1 : ContDiff ℝ ∞ (fun y : RealFourSpace => ((TubeModelGeometry.arctanSinh (y 0) / l : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((hg.comp c0).div_const l)
  have e2 : ContDiff ℝ ∞ (fun y : RealFourSpace => ((y 1 + 2 / 3 * TubeModelGeometry.argStep (y 0) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (c1.add (contDiff_const.mul (hS.comp c0)))
  exact contDiff_const.mul (e1.add (e2.mul contDiff_const))

lemma isOpen_truncatedSlab (N : ℝ) : IsOpen (truncatedSlab N) := by
  have c0 := (contDiff_coord 0).continuous
  have c2 := (contDiff_coord 2).continuous
  exact (isOpen_lt (continuous_abs.comp c0) continuous_const).and
    ((isOpen_lt continuous_const c2).and (isOpen_lt c2 continuous_const))

theorem exists_endpointChartCoords_of_largeParameters (a : DeformationData) (C₁ : ℝ) (hB : LargeParameters a C₁) (hS : ScheduleProperties a) (hG : GeometricProperties a) (hT : CollarChartValues a)
    (hSt : RadiusCutoffStripFormula a) (hgd : ArctanSinhProperties) (hA : TubeModelGeometry.ArgumentFormProperties) : ∃ ψ, EndpointChartCoords a ψ := by
  obtain ⟨hadm, -, hN12, hL1, -, hκL, hnum⟩ := hB
  obtain ⟨hCB, -, hC1, hC₁, hR0, -, -, hA1, hκ0, hκ8⟩ := hadm.constant_bounds
  have base := hadm.baseGeometry
  obtain ⟨-, -, -, -, -, -, -, -, -, hS1⟩ := hS
  obtain ⟨-, -, -, -, h46, h56, -⟩ := hS1 1
  obtain ⟨hpp, hyy⟩ := h46 (by norm_num)
  obtain ⟨hsf, hl⟩ := h56 (by norm_num)
  obtain ⟨-, -, -, -, -, -, hG7, -, hwidth, -, hinvZ⟩ := hG
  obtain ⟨hZAo, -, hdep⟩ := hadm.depth_estimate a.stepFunctions a.constantData.kappa hκL (by linarith [show (1 : ℝ) / 10 ^ 8 ≤ 1 / 10 ^ 6 by norm_num])
  obtain ⟨⟨Ti, hTism, hTi⟩, -⟩ := hdep 0 le_rfl
  have hΘ : a.pathGeometricChart 1 = geometricChart a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa 0 := by
    show geometricChart _ _ _ _ _ (a.constantData.widthExponent (DeformationData.widthParameter 1)) = _; rw [hyy]
  have hd1 : 1 ≤ a.deformationTime := base.threshold_margin_bounds.1
  have hlval : a.periodScale 1 = a.constantData.baseData.periodScale (a.deformationTime + 1) := by show a.constantData.baseData.periodScale (a.foldValue 1) = _; rw [hsf]
  have hell : a.constantData.baseData.periodScale (a.deformationTime + 1) = (a.depth ^ 3)⁻¹ := hlval ▸ hl
  obtain ⟨hstrip1, hstrip2⟩ := base.coord_surjOn_strip (a.deformationTime + 1) (by have : a.deformationTime = a.constantData.baseData.deformationTime := rfl; linarith)
  have hmg : a.constantData.baseData.stripMargin ≤ a.boundConstant := base.threshold_margin_bounds.2.2.2
  have hlat0 : a.constantData.gluing.torusLattice 0 0 = 0 := by simp [GluingData.torusLattice]
  have hML : a.constantData.fullWidth = 2 * a.depth + 2 * a.lengthOffset := rfl
  have hL0 : 0 < a.depth := by linarith
  have hE' : Real.exp a.defaultRadius ≤ Real.exp (a.constant * (a.capRadius + 8) + a.defaultRadius + 30) := Real.exp_le_exp.mpr (by nlinarith)
  have hKB1 : (a.lengthOffset + 1) * Real.exp a.defaultRadius ≤ a.dominatingConstant C₁ :=
    mul_le_mul (by linarith) hE' (Real.exp_pos _).le (by linarith)
  have hKB2 : a.boundConstant * Real.exp a.defaultRadius < a.dominatingConstant C₁ :=
    calc a.boundConstant * Real.exp a.defaultRadius < (a.lengthOffset + a.boundConstant + C₁ + 1) * Real.exp a.defaultRadius :=
          mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
      _ ≤ a.dominatingConstant C₁ := mul_le_mul_of_nonneg_left hE' (by linarith)
  have hL3 : 0 < a.depth ^ 3 := by positivity
  have hbig : a.boundConstant * Real.exp a.defaultRadius < a.depth ^ 3 := by
    have h := hnum 0 3 (by norm_num)
    rw [Real.rpow_zero, mul_one, show a.depth ^ (3 : ℝ) = a.depth ^ 3 by exact_mod_cast Real.rpow_natCast a.depth 3] at h
    nlinarith
  have hr16 : 1 ≤ a.depth ^ (1 / 16 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hXE : (a.lengthOffset + 1) * a.depth ^ (1 / 16 : ℝ) * Real.exp a.defaultRadius ≤ a.depth / 10 ^ 8 := by
    have h := hnum (1 / 16) 1 (by norm_num)
    rw [Real.rpow_one] at h
    nlinarith
  have hX : a.lengthOffset + a.depth ^ (1 / 16 : ℝ) ≤ (a.lengthOffset + 1) * a.depth ^ (1 / 16 : ℝ) := by nlinarith
  have hamL : sixteenthRoot a.depth ≤ a.depth / 10 ^ 7 := by
    show a.depth ^ (1 / 16 : ℝ) ≤ _
    have h1 : 1 ≤ Real.exp a.defaultRadius := Real.one_le_exp (by linarith)
    nlinarith
  set Zf := (a.constantData.baseData.baseData (a.deformationTime + 1)).coord with hZf
  set S := a.constantData.gluing.cuspComplementBoundedLog with hSdef
  set w := geometricChartPoint a.constantData.fullWidth S Zf (a.periodScale 1) with hwdef
  have hST : S ⊆ a.constantData.gluing.cuspComplement := fun z hz => hz.1
  have hre : ∀ y ∈ truncatedSlab a.defaultRadius, |(prongBaseCoord (a.periodScale 1) y).re| < π / a.constantData.baseData.periodScale (a.deformationTime + 1) - a.constantData.baseData.stripMargin := by
    intro y hy
    rw [re_prongBaseCoord, hlval]
    exact prong_strip_bound_of_abs_lt hgd hell hL1 (by linarith) hmg hbig hy.1
  have hex : ∀ y ∈ truncatedSlab a.defaultRadius, ∃ z ∈ S, Zf z = prongBaseCoord (a.periodScale 1) y := fun y hy => hstrip1 _ (hre y hy).le
  have hz : ∀ y ∈ truncatedSlab a.defaultRadius, preimageChoice S Zf (prongBaseCoord (a.periodScale 1) y) ∈ S ∧ Zf (preimageChoice S Zf (prongBaseCoord (a.periodScale 1) y)) = prongBaseCoord (a.periodScale 1) y :=
    fun y hy => preimageChoice_mem_and_apply_eq (hex y hy)
  have hwz : ∀ y, secondComplexCoordinate (w y) = preimageChoice S Zf (prongBaseCoord (a.periodScale 1) y) := fun y => by
    simp only [hwdef, geometricChartPoint, secondComplexCoordinate, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have hwA : ∀ y ∈ truncatedSlab a.defaultRadius, w y ∈ chartCuspComplement a.constantData.gluing := fun y hy => by
    show secondComplexCoordinate (w y) ∈ a.constantData.gluing.cuspComplement; rw [hwz]; exact hST (hz y hy).1
  have hw0 : ∀ y, BubblingData.height (w y) = a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π) := fun y => by
    simp [hwdef, geometricChartPoint, BubblingData.height, complexPairToRealFourSpace]
  have hw1 : ∀ y, w y 1 = y 3 := fun y => by simp [hwdef, geometricChartPoint, complexPairToRealFourSpace]
  have hx : ∀ y ∈ truncatedSlab a.defaultRadius, a.pathGeometricChart 1 (Ti (w y)) = w y ∧ secondComplexCoordinate (Ti (w y)) = secondComplexCoordinate (w y) ∧ Ti (w y) 1 = y 3 := by
    intro y hy
    obtain ⟨-, h2, h3, h4⟩ := hTi _ (hwA y hy)
    exact ⟨by rw [hΘ]; exact h2, h3, h4.trans (hw1 y)⟩
  have hxA : ∀ y ∈ truncatedSlab a.defaultRadius, Ti (w y) ∈ chartCuspComplement a.constantData.gluing := fun y hy => by
    show secondComplexCoordinate (Ti (w y)) ∈ a.constantData.gluing.cuspComplement; rw [(hx y hy).2.1]; exact hwA y hy
  have hbe : ∀ y ∈ truncatedSlab a.defaultRadius, a.constantData.baseData.depth (secondComplexCoordinate (Ti (w y))) = 0 := fun y hy => by
    rw [(hx y hy).2.1, hwz]
    exact (hstrip2 _ (hST (hz y hy).1) (by rw [(hz y hy).2]; exact (hre y hy).le)).1
  have hMM : ∀ x, a.constantData.widthAt (DeformationData.widthParameter 1) x = a.constantData.fullWidth := fun x => by
    show a.constantData.widthOfDepth (DeformationData.widthParameter 1) _ = _; rw [hpp]; exact hwidth _ _ (by norm_num)
  have hMM' : ∀ x, a.constantData.widthAt (-1) x = a.constantData.fullWidth := fun x => hwidth _ _ (by norm_num)
  have hXX : ∀ y ∈ truncatedSlab a.defaultRadius, a.constantData.shiftedHeight (a.pathGeometricChart 1 (Ti (w y))) = a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π) := by
    intro y hy
    obtain ⟨-, -, hb, -⟩ := hG7 1 _ (hxA y hy)
    show BubblingData.height _ + a.constantData.baseDepth _ / 2 = _
    rw [hb, hbe y hy, (hx y hy).1, hw0]; ring
  have hM0 : 0 < a.constantData.fullWidth := by rw [hML]; linarith
  have hUA : ∀ y ∈ truncatedSlab a.defaultRadius, Ti (w y) ∈ domainWithoutTube a.constantData.constants a.constantData.gluing := by
    intro y hy
    obtain ⟨-, -, -, -, -, hcmp, hlam, -⟩ := hG7 1 _ (hxA y hy)
    refine ⟨hxA y hy, ?_, ?_⟩
    · obtain ⟨hc1, hc2⟩ := hcmp (-(TubeModelGeometry.invTubeRadius / 2)) (by norm_num [TubeModelGeometry.invTubeRadius, abs_le])
      rw [hMM, hXX y hy] at hc1 hc2
      have hodd : collarHeight a.constantData.constants a.constantData.gluing.depth (-(TubeModelGeometry.invTubeRadius / 2)) = -collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2) := by
        have h' := (hgd.2.2.1 (TubeModelGeometry.invTubeRadius / 2)).1
        simp only [collarHeight, h']; ring
      rw [← hodd]
      rcases lt_trichotomy (Ti (w y) 0) (collarHeight a.constantData.constants a.constantData.gluing.depth (-(TubeModelGeometry.invTubeRadius / 2))) with h | h | h
      · exfalso
        have h' := lt_of_mul_lt_mul_left (hc1.mp h) hM0.le
        have h2 : TubeModelGeometry.arctanSinh (y 2) / π < TubeModelGeometry.arctanSinh (-(TubeModelGeometry.invTubeRadius / 2)) / π := by linarith
        have h3 := hgd.2.1.lt_iff_lt.mp ((div_lt_div_iff_of_pos_right Real.pi_pos).mp h2)
        linarith [hy.2.1]
      · exfalso
        have h' := mul_left_cancel₀ hM0.ne' (hc2.mp h)
        have h2 : TubeModelGeometry.arctanSinh (-(TubeModelGeometry.invTubeRadius / 2)) / π = TubeModelGeometry.arctanSinh (y 2) / π := by linarith
        have h3 := hgd.2.1.injective ((div_left_inj' Real.pi_ne_zero).mp h2)
        linarith [hy.2.1]
      · exact h
    · have hc := hlam (sixteenthRoot a.depth) hamL
      rw [(hx y hy).1, hw0] at hc
      exact hc.mpr (add_rpow_lt_mul_sub_arctanSinh_div_pi hgd (by linarith) (by rw [hML]; linarith) hL0 hy.2.2 (by linarith) hX hXE)
  have hInS : ∀ y ∈ truncatedSlab a.defaultRadius, a.InStrip (a.deformationTime + 1) 0 0 (secondComplexCoordinate (Ti (w y))) := by
    intro y hy
    show |(Zf (secondComplexCoordinate (Ti (w y)) + a.constantData.gluing.torusLattice 0 0)).re| < _
    rw [hlat0, add_zero, (hx y hy).2.1, hwz, (hz y hy).2]; exact hre y hy
  have hZc : ∀ y ∈ truncatedSlab a.defaultRadius, Zf (secondComplexCoordinate (Ti (w y))) = prongBaseCoord (a.periodScale 1) y := fun y hy => by
    rw [(hx y hy).2.1, hwz, (hz y hy).2]
  have hrE : ∀ y ∈ truncatedSlab a.defaultRadius, a.radius (Ti (w y)) = evenCoordsNorm y := by
    intro y hy
    obtain ⟨h1, -⟩ := hSt _ (hUA y hy)
    obtain ⟨-, -, -, hr, -⟩ := h1 0 0 (hInS y hy)
    rw [hr]
    show ‖_‖ = ‖TubeModelGeometry.evenCoordsToComplex y‖
    congr 1
    apply Complex.ext
    · show BubblingData.arsinhTanHalf (a.constantData.baseData.periodScale (a.deformationTime + 1)) (Zf (secondComplexCoordinate (Ti (w y)) + a.constantData.gluing.torusLattice 0 0)).re = y 0
      rw [hlat0, add_zero, hZc y hy, re_prongBaseCoord, hlval]
      have hl0 : a.constantData.baseData.periodScale (a.deformationTime + 1) ≠ 0 := by rw [hell]; exact inv_ne_zero (pow_ne_zero _ hL0.ne')
      show Real.arsinh (Real.tan (_ * _ / 2)) = _
      rw [show a.constantData.baseData.periodScale (a.deformationTime + 1) * (2 * (TubeModelGeometry.arctanSinh (y 0) / a.constantData.baseData.periodScale (a.deformationTime + 1))) / 2 = TubeModelGeometry.arctanSinh (y 0) by
        field_simp]
      exact (hgd.2.2.1 (y 0)).2.2.1
    · show -Real.log (Real.tan (π * BubblingData.height (a.pathGeometricChart 1 (Ti (w y))) / (2 * a.constantData.widthAt (-1) (a.pathGeometricChart 1 (Ti (w y)))))) = y 2
      rw [hMM', (hx y hy).1, hw0]
      rw [show π * (a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π)) / (2 * a.constantData.fullWidth) =
        π * (1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π) / 2 by field_simp]
      exact (hgd.2.2.1 (y 2)).2.2.2.1
  have hcd : ∀ y ∈ truncatedSlab a.defaultRadius, ContDiffAt ℝ ∞ (fun y => Ti (w y)) y := by
    intro y hy
    have hTi' : ContDiffAt ℝ ∞ Ti (w y) := hTism.contDiffAt (hZAo.mem_nhds (hwA y hy))
    refine hTi'.comp y ?_
    have hsmZ : ContDiffOn ℝ ∞ Zf a.constantData.gluing.cuspComplement :=
      base.contDiffOn_coord.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨mem_univ _, hz⟩)
    have hZi : ContDiffAt ℝ ∞ (preimageChoice S Zf) (prongBaseCoord (a.periodScale 1) y) := by
      refine contDiffAt_preimageChoice hST base.isOpen_cuspComplement (base.injOn_coord_cuspComplement _) hsmZ ?_
        (hinvZ _ ⟨by linarith, le_rfl⟩ _ (hz y hy).1)
      have hopen : IsOpen {Z : ℂ | |Z.re| < π / a.constantData.baseData.periodScale (a.deformationTime + 1) - a.constantData.baseData.stripMargin} :=
        isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
      filter_upwards [hopen.mem_nhds (hre y hy)] with Z hZ
      exact hstrip1 Z (le_of_lt hZ)
    have hc := hZi.comp y (contDiff_prongBaseCoord hgd hA (a.periodScale 1)).contDiffAt
    refine (contDiffAt_piLp 2).2 fun i => ?_
    fin_cases i
    · have e : (fun x => w x 0) = fun x => -(a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (x 2) / π)) :=
        funext fun x => by simp [hwdef, geometricChartPoint, complexPairToRealFourSpace]
      show ContDiffAt ℝ ∞ (fun x => w x 0) y
      rw [e]
      exact ((contDiff_const.mul (contDiff_const.sub ((hgd.1.comp (contDiff_coord 2)).div_const π))).neg).contDiffAt
    · have e : (fun x => w x 1) = fun x => x 3 := funext hw1
      show ContDiffAt ℝ ∞ (fun x => w x 1) y
      rw [e]; exact (contDiff_coord 3).contDiffAt
    · have e : (fun x => w x 2) = fun x => (preimageChoice S Zf (prongBaseCoord (a.periodScale 1) x)).re :=
        funext fun x => by simp [hwdef, geometricChartPoint, complexPairToRealFourSpace]
      show ContDiffAt ℝ ∞ (fun x => w x 2) y
      rw [e]; exact Complex.reCLM.contDiff.contDiffAt.comp y hc
    · have e : (fun x => w x 3) = fun x => (preimageChoice S Zf (prongBaseCoord (a.periodScale 1) x)).im :=
        funext fun x => by simp [hwdef, geometricChartPoint, complexPairToRealFourSpace]
      show ContDiffAt ℝ ∞ (fun x => w x 3) y
      rw [e]; exact Complex.imCLM.contDiff.contDiffAt.comp y hc
  have hTP : ∀ y ∈ prongChartDomain, Ti (w y) = a.collar.collarChart y := by
    intro y hy
    obtain ⟨hy0, hy2, hy3⟩ := hy
    have hy11 : y ∈ truncatedSlab 11 := ⟨by linarith, hy2, by linarith⟩
    have hyN : y ∈ truncatedSlab a.defaultRadius := ⟨by linarith, hy2, by linarith⟩
    have htA : a.collar.collarChart y ∈ chartCuspComplement a.constantData.gluing := ((hadm.relative_estimate.2.2 a.collar hadm.isAdaptedExtendedCollar).1 y hy11).1
    obtain ⟨h1, -, -, -⟩ := hTi _ htA
    rw [← h1]
    congr 1
    rw [← hΘ]
    obtain ⟨hzA, hx1, -⟩ := hG7 1 _ htA
    have htz : secondComplexCoordinate (a.collar.collarChart y) = a.collar.collarMap (y 1, y 0) := by simp [ExtendedCollar.collarChart, secondComplexCoordinate, realFourSpaceToComplexPair_complexPairToRealFourSpace]
    have hcol := (base.coord_collar_eq (a.deformationTime + 1) (by have : a.deformationTime = a.constantData.baseData.deformationTime := rfl; linarith)).1 (y 1) (y 0)
      (by linarith)
    apply eq_of_coord_eq_of_secondComplexCoord_eq
    · have h0 := (hT 1 y hy11).1
      rw [hpp, hwidth _ _ (by norm_num)] at h0
      have h0' := hw0 y
      simp only [BubblingData.height] at h0 h0'
      linarith
    · rw [hw1, hx1]; simp [ExtendedCollar.collarChart, complexPairToRealFourSpace]
    · rw [hwz, hzA, htz]
      exact preimageChoice_eq_of_injOn hST (base.injOn_coord_cuspComplement _) (hex y hyN) (hST (base.collar.mem_cuspComplementBoundedLog _ _ (by linarith)))
        (hcol.trans (by rw [prongBaseCoord, hlval]))
  refine ⟨fun y => Ti (w y), fun y hy => hTP y hy, fun y hy =>
    ⟨?_, hUA y hy, (hx y hy).2.2, hInS y hy, hZc y hy, ?_, hrE y hy⟩⟩
  · filter_upwards [(isOpen_truncatedSlab a.defaultRadius).mem_nhds hy] with y' hy' using hcd y' hy'
  · show BubblingData.height (a.pathGeometricChart 1 (Ti (w y))) = _
    rw [(hx y hy).1, hw0]

end MonopoleEquations.EndpointChartConstruction

namespace MonopoleEquations.BubbleGluing

theorem existsEndpointChartCoordsForAdmissible_holds [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible] [Fact ArctanSinhProperties] [Fact SchedulePropertiesHold] [Fact CollarChartValuesForAdmissible] [Fact RadiusCutoffStripFormulaForAdmissible]
    [Fact TubeModelGeometry.ArgumentFormProperties] : ExistsEndpointChartCoordsForAdmissible := by
  have h := ((((Fact.out : LargeParametersForAdmissible).and_const (Fact.out : GeometricPropertiesForAdmissible)).and_const (Fact.out : SchedulePropertiesHold)).and_const
    (Fact.out : CollarChartValuesForAdmissible)).and_const (Fact.out : RadiusCutoffStripFormulaForAdmissible)
  refine h.mono fun a _ _ _ _ hP => ?_
  obtain ⟨⟨⟨⟨⟨C₁, hB⟩, hG⟩, hS⟩, hT⟩, hSt⟩ := hP
  exact EndpointChartConstruction.exists_endpointChartCoords_of_largeParameters a C₁ hB hS hG hT hSt Fact.out Fact.out

instance instFactEndpointChartCoordsForAdmissible
    [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible] [Fact ArctanSinhProperties] [Fact SchedulePropertiesHold] [Fact CollarChartValuesForAdmissible] [Fact RadiusCutoffStripFormulaForAdmissible]
    [Fact TubeModelGeometry.ArgumentFormProperties] : Fact ExistsEndpointChartCoordsForAdmissible := ⟨existsEndpointChartCoordsForAdmissible_holds⟩

end MonopoleEquations.BubbleGluing
