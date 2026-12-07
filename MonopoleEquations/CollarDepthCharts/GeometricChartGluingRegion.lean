import MonopoleEquations.CollarDepthCharts.GeometricChartHeight
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GeometricChartDepth
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hS : ScheduleProperties a) (hH : CollarHeightSpec)
  (hN : LargeParameterInequalities a.constantData.constants.lengthOffset a.constantData.kappa a.boundConstant C₁ a.constantData.gluing.depth)
include ok hS hH hN

theorem abs_div_lengthScale_le_of_abs_lt {t : ℝ} (ht : |t| < a.constantData.gluing.depth / 1000) : |t / lengthScale a.constantData.constants a.constantData.gluing.depth| ≤ 1 / 2 - 1 / 10 ^ 5 := by
  obtain ⟨-, -, -, hML, -, -⟩ := collarHeight_half_invTubeRadius_bounds ok hS hH hN
  have hL : 1 < a.constantData.gluing.depth := hN.1
  have hMLpos : 0 < lengthScale a.constantData.constants a.constantData.gluing.depth := by linarith
  rw [abs_div, abs_of_pos hMLpos, div_le_iff₀ hMLpos]
  linarith

theorem geometricChart_mem_gluingRegion (s : ℝ) {x : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) : a.pathGeometricChart s x ∈ a.constantData.gluingRegion (DeformationData.widthParameter s) := by
  obtain ⟨h1, h2, hy⟩ := kappa_bounds_and_widthExponent_nonneg ok hS hN s
  have hD := ok.depth_estimate
  have hA : 1 ≤ a.constantData.constants.lengthOffset := ok.constant_bounds.2.2.2.2.2.2.2.1
  obtain ⟨hHp, hHl, hHr, hML, -, -⟩ := collarHeight_half_invTubeRadius_bounds ok hS hH hN
  have hL : 1 < a.constantData.gluing.depth := hN.1
  have hMLpos : 0 < lengthScale a.constantData.constants a.constantData.gluing.depth := by linarith
  have hxZ : x ∈ chartCuspComplement a.constantData.gluing := hx.1.1
  refine ⟨by rw [snd_realFourSpaceToComplexPair_geometricChart]; exact hx.1.1, ?_, ?_⟩
  · rw [height_geometricChart]
    have hlow := min_logConformalFactor_le_geometricDepth (S := a.stepFunctions) hD h1 h2 hy hxZ
    have hl : sixteenthRoot a.constantData.gluing.depth < logConformalFactor a.constantData.constants a.constantData.gluing x := hx.1.2.2
    unfold sixteenthRoot at hl
    have p20 := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ a.constantData.gluing.depth) (1 / 20 : ℝ)
    have p16 := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ a.constantData.gluing.depth) (1 / 16 : ℝ)
    have h4 := hN.2.2.2.2.1
    have h5 := hN.2.2.2.2.2.1
    have : a.constantData.gluing.depth ^ (1 / 20 : ℝ) ≤ min (logConformalFactor a.constantData.constants a.constantData.gluing x) (a.constantData.gluing.depth / 10 ^ 7) :=
      le_min (by linarith) (by linarith)
    linarith
  · rw [shiftedHeight_geometricChart, widthAt_geometricChart]
    have hup := add_geometricDepth_add_half_le_widthScale_mul (S := a.stepFunctions) hD h1 h2 hy hxZ (t := -collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2)) hx.1.2.1.le
      (by rw [neg_div, abs_neg, abs_of_pos (div_pos hHp hMLpos)]; exact hHr)
    have hq : collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2) / lengthScale a.constantData.constants a.constantData.gluing.depth < 1 / 20 := by
      rw [div_lt_iff₀ hMLpos]; linarith
    have hMW := lengthScale_le_widthScale hD a.stepFunctions h1 h2 hy hxZ (be := a.constantData.baseData.depth)
    have hMWpos : 0 < widthScale a.constantData.constants a.constantData.gluing.depth a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) (a.constantData.baseData.depth (secondComplexCoordinate x)) := by linarith
    have := mul_lt_mul_of_pos_left hq hMWpos
    have e : widthScale a.constantData.constants a.constantData.gluing.depth a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) (a.constantData.baseData.depth (secondComplexCoordinate x)) *
        (1 / 2 - -collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2) / lengthScale a.constantData.constants a.constantData.gluing.depth) =
        widthScale a.constantData.constants a.constantData.gluing.depth a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) (a.constantData.baseData.depth (secondComplexCoordinate x)) / 2 +
        widthScale a.constantData.constants a.constantData.gluing.depth a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) (a.constantData.baseData.depth (secondComplexCoordinate x)) *
          (collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2) / lengthScale a.constantData.constants a.constantData.gluing.depth) := by ring
    linarith
end
end MonopoleEquations.GeometricChartDepth
