import MonopoleEquations.CollarDepthCharts.GeometricChartCoordinates
import MonopoleEquations.CollarDepthCharts.LargeParameterInequalities
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GeometricChartDepth
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable (a : DeformationData) (s : ℝ)

theorem height_geometricChart (x : RealFourSpace) : BubblingData.height (a.pathGeometricChart s x) =
    a.constantData.constants.lengthOffset + geometricDepth a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) x := by
  show -(geometricChart a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) x 0) = _
  rw [geometricChart_apply_zero]; ring
theorem snd_realFourSpaceToComplexPair_geometricChart (x : RealFourSpace) : (realFourSpaceToComplexPair (a.pathGeometricChart s x)).2 = secondComplexCoordinate x := secondComplexCoord_geometricChart _ _ _ _ _ _ x
theorem baseDepth_geometricChart (x : RealFourSpace) : a.constantData.baseDepth (a.pathGeometricChart s x) = a.constantData.baseData.depth (secondComplexCoordinate x) := congrArg a.constantData.baseData.depth (snd_realFourSpaceToComplexPair_geometricChart a s x)
theorem widthAt_geometricChart (x : RealFourSpace) : a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) =
    widthScale a.constantData.constants a.constantData.gluing.depth a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) (a.constantData.baseData.depth (secondComplexCoordinate x)) := by
  show a.constantData.widthOfDepth (DeformationData.widthParameter s) (a.constantData.baseDepth (a.pathGeometricChart s x)) = _
  rw [baseDepth_geometricChart]; rfl
theorem shiftedHeight_geometricChart (x : RealFourSpace) : a.constantData.shiftedHeight (a.pathGeometricChart s x) =
    a.constantData.constants.lengthOffset + geometricDepth a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) x + a.constantData.baseData.depth (secondComplexCoordinate x) / 2 := by
  simp only [BubblingData.shiftedHeight]; rw [height_geometricChart, baseDepth_geometricChart]
end

section
variable {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hS : ScheduleProperties a) (hH : CollarHeightSpec)
  (hN : LargeParameterInequalities a.constantData.constants.lengthOffset a.constantData.kappa a.boundConstant C₁ a.constantData.gluing.depth)
include ok hS hN

theorem kappa_bounds_and_widthExponent_nonneg (s : ℝ) : 1 ≤ a.constantData.kappa * √a.constantData.gluing.depth ∧ a.constantData.kappa ≤ 1 / 10 ^ 6 ∧ 0 ≤ a.constantData.widthExponent (DeformationData.widthParameter s) := by
  refine ⟨hN.2.1, ?_, (hS.2.2.2.2.2.2.2.2.2 s).1⟩
  have := ok.constant_bounds.2.2.2.2.2.2.2.2.2
  linarith

include hH in
theorem collarHeight_half_invTubeRadius_bounds : 0 < collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2) ∧ collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2) < a.constantData.gluing.depth / 1000 ∧
    collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2) / lengthScale a.constantData.constants a.constantData.gluing.depth ≤ 1 / 2 - 1 / 10 ^ 5 ∧ 2 * a.constantData.gluing.depth ≤ lengthScale a.constantData.constants a.constantData.gluing.depth ∧
    Continuous (collarHeight a.constantData.constants a.constantData.gluing.depth) ∧ ∀ h, collarHeight a.constantData.constants a.constantData.gluing.depth (-h) = -collarHeight a.constantData.constants a.constantData.gluing.depth h := by
  have hA : 1 ≤ a.constantData.constants.lengthOffset := ok.constant_bounds.2.2.2.2.2.2.2.1
  obtain ⟨hsm, hpt, hmono⟩ := hH a.constantData.constants a.constantData.gluing.depth hA hN.2.2.1
  have h0 : collarHeight a.constantData.constants a.constantData.gluing.depth 0 = 0 := by have := (hpt 0).2.1; rw [neg_zero] at this; linarith
  have hp : 0 < collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2) := by
    rw [← h0]; exact hmono (by norm_num [TubeModelGeometry.invTubeRadius])
  have h1 := (hpt (1 / 2)).2.2.1 (by norm_num [abs_of_pos])
  rw [mul_one_div] at h1
  have h2 := (hpt (TubeModelGeometry.invTubeRadius / 2)).2.2.2.1 (by norm_num [TubeModelGeometry.invTubeRadius, abs_of_pos])
  refine ⟨hp, (le_abs_self _).trans_lt h1, (le_abs_self _).trans h2, ?_, hsm.continuous, fun h => (hpt h).2.1⟩
  simp only [lengthScale]; linarith

theorem isSmoothNear_geometricChart_and_fderiv_isInvertible (s : ℝ) {x : RealFourSpace} (hx : x ∈ chartCuspComplement a.constantData.gluing) :
    IsSmoothNear (a.pathGeometricChart s) x ∧ (fderiv ℝ (a.pathGeometricChart s) x).IsInvertible := by
  obtain ⟨h1, h2, hy⟩ := kappa_bounds_and_widthExponent_nonneg ok hS hN s
  have hD := ok.depth_estimate a.stepFunctions a.constantData.kappa h1 h2
  refine ⟨?_, ((hD.2.2 _ hy).2 x hx).2.1⟩
  have hc : ContDiff ℝ ∞ (fun x : RealFourSpace => ((a.constantData.widthExponent (DeformationData.widthParameter s) : ℝ), x)) := contDiff_const.prodMk contDiff_id
  have hsm' : ContDiffOn ℝ ∞ ((fun p : ℝ × RealFourSpace => geometricChart a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa p.1 p.2) ∘
      fun x : RealFourSpace => ((a.constantData.widthExponent (DeformationData.widthParameter s) : ℝ), x)) (chartCuspComplement a.constantData.gluing) :=
    hD.2.1.comp hc.contDiffOn (fun x hx => ⟨mem_univ _, hx⟩)
  have hsm : ContDiffOn ℝ ∞ (a.pathGeometricChart s) (chartCuspComplement a.constantData.gluing) := hsm'
  filter_upwards [hD.1.mem_nhds hx] with x' hx'
  exact hsm.contDiffAt (hD.1.mem_nhds hx')

theorem height_geometricChart_eq_of_le (s : ℝ) {x : RealFourSpace} (hx : x ∈ chartCuspComplement a.constantData.gluing) :
    logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.depth / 10 ^ 7 ∨ BubblingData.height (a.pathGeometricChart s x) ≤ a.depth / 10 ^ 7 →
      BubblingData.height (a.pathGeometricChart s x) = a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x := by
  obtain ⟨h1, h2, hy⟩ := kappa_bounds_and_widthExponent_nonneg ok hS hN s
  have hD := ok.depth_estimate
  have hA : 1 ≤ a.constantData.constants.lengthOffset := ok.constant_bounds.2.2.2.2.2.2.2.1
  have hl : logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.constantData.gluing.depth / 10 ^ 7 → BubblingData.height (a.pathGeometricChart s x) = a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x := by
    intro hl
    rw [height_geometricChart, (((hD a.stepFunctions a.constantData.kappa h1 h2).2.2 _ hy).2 x hx).2.2.2.2.2.2.1 (Or.inl hl)]; rfl
  rintro (h | h)
  · exact hl h
  · apply hl
    by_contra hgt
    replace hgt := not_le.mp hgt
    have hlow := min_logConformalFactor_le_geometricDepth (S := a.stepFunctions) hD h1 h2 hy hx
    rw [min_eq_right hgt.le] at hlow
    rw [height_geometricChart] at h
    change _ ≤ a.constantData.gluing.depth / 10 ^ 7 at h
    linarith

theorem exists_deckTranslation_geometricChart_of_isDeckRelated (s : ℝ) {x : RealFourSpace} (hx : x ∈ chartCuspComplement a.constantData.gluing) :
    ∀ x', IsDeckRelated a.constantData.gluing x x' → ∃ j k m, x' = a.constantData.deckTranslation j k m x ∧ a.pathGeometricChart s x' = a.constantData.deckTranslation j k m (a.pathGeometricChart s x) := by
  obtain ⟨h1, h2, hy⟩ := kappa_bounds_and_widthExponent_nonneg ok hS hN s
  have hD := ok.depth_estimate
  intro x' hdk
  obtain ⟨j, k, m, hjk⟩ := hdk
  have hx' : x' = a.constantData.deckTranslation j k m x := by
    calc x' = complexPairToRealFourSpace (realFourSpaceToComplexPair x') := (complexPairToRealFourSpace_realFourSpaceToComplexPair x').symm
      _ = complexPairToRealFourSpace (realFourSpaceToComplexPair x + ((m : ℂ) * (2 * π * Complex.I), a.constantData.gluing.torusLattice j k)) := by rw [hjk]; rfl
      _ = a.constantData.deckTranslation j k m x := by rw [complexPairToRealFourSpace_add, complexPairToRealFourSpace_realFourSpaceToComplexPair]; rfl
  refine ⟨j, k, m, hx', ?_⟩
  have := (((hD a.stepFunctions a.constantData.kappa h1 h2).2.2 _ hy).2 x hx).2.2.2.2.1 x' ⟨j, k, m, hjk⟩
  change a.pathGeometricChart s x' = a.pathGeometricChart s x + (x' - x) at this
  rw [this, hx']
  simp [BubblingData.deckTranslation]

theorem height_lower_bound_and_shiftedHeight_le_of_mem_innerRegion (s : ℝ) {x : RealFourSpace} (hx : x ∈ a.innerRegion) :
    2 * a.depth ^ (1 / 20 : ℝ) ≤ BubblingData.height (a.pathGeometricChart s x) ∧ a.constantData.shiftedHeight (a.pathGeometricChart s x) ≤ a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) / 2 := by
  obtain ⟨h1, h2, hy⟩ := kappa_bounds_and_widthExponent_nonneg ok hS hN s
  have hD := ok.depth_estimate
  have hA : 1 ≤ a.constantData.constants.lengthOffset := ok.constant_bounds.2.2.2.2.2.2.2.1
  have hxZ : x ∈ chartCuspComplement a.constantData.gluing := hx.1.1
  obtain ⟨-, -, -, -, hN4, hN5, -⟩ := hN
  constructor
  · rw [height_geometricChart]
    have hlow := min_logConformalFactor_le_geometricDepth (S := a.stepFunctions) hD h1 h2 hy hxZ
    have hl : 7 / 5 * a.constantData.gluing.depth ^ (1 / 16 : ℝ) ≤ logConformalFactor a.constantData.constants a.constantData.gluing x := hx.2.2.1
    have : 2 * a.constantData.gluing.depth ^ (1 / 20 : ℝ) ≤ min (logConformalFactor a.constantData.constants a.constantData.gluing x) (a.constantData.gluing.depth / 10 ^ 7) :=
      le_min (hN4.trans hl) hN5
    change 2 * a.constantData.gluing.depth ^ (1 / 20 : ℝ) ≤ _
    linarith
  · rw [shiftedHeight_geometricChart, widthAt_geometricChart]
    have := add_geometricDepth_add_half_le_widthScale_mul (S := a.stepFunctions) hD h1 h2 hy hxZ (t := 0) hx.2.1 (by norm_num)
    rw [zero_div, sub_zero] at this
    linarith
end
end MonopoleEquations.GeometricChartDepth
