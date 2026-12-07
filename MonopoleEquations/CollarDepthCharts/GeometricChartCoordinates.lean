import MonopoleEquations.CollarDepthCharts.CollarGeometryConditions
import MonopoleEquations.CollarDepthCharts.HoldsForAdmissibleData
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GeometricChartDepth
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  ext <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]
theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext i; fin_cases i <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]
theorem complexPairToRealFourSpace_add (z w : ℂ × ℂ) : complexPairToRealFourSpace (z + w) = complexPairToRealFourSpace z + complexPairToRealFourSpace w := by
  ext i; fin_cases i <;> simp [complexPairToRealFourSpace]

theorem geometricChart_apply_zero (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (x : RealFourSpace) :
    geometricChart c g be S cW y x 0 = -(c.lengthOffset + geometricDepth c g be S cW y x) := by simp [geometricChart]
theorem geometricChart_apply_one (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (x : RealFourSpace) :
    geometricChart c g be S cW y x 1 = x 1 := by simp [geometricChart]
theorem secondComplexCoord_geometricChart (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (x : RealFourSpace) :
    secondComplexCoordinate (geometricChart c g be S cW y x) = secondComplexCoordinate x := by simp [geometricChart, secondComplexCoordinate, realFourSpaceToComplexPair]

theorem geometricChart_eq (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (x : RealFourSpace) :
    geometricChart c g be S cW y x = complexPairToRealFourSpace (((-(c.lengthOffset + geometricDepth c g be S cW y x) : ℝ) : ℂ) + (x 1 : ℂ) * Complex.I, secondComplexCoordinate x) := by
  ext i; fin_cases i <;> simp [geometricChart, complexPairToRealFourSpace, secondComplexCoordinate, realFourSpaceToComplexPair]

def withFirstCoord (t : ℝ) (x : RealFourSpace) : RealFourSpace := WithLp.toLp 2 ![t, x 1, x 2, x 3]
theorem withFirstCoord_apply_zero (t : ℝ) (x : RealFourSpace) : withFirstCoord t x 0 = t := by simp [withFirstCoord]
theorem secondComplexCoord_withFirstCoord (t : ℝ) (x : RealFourSpace) : secondComplexCoordinate (withFirstCoord t x) = secondComplexCoordinate x := by simp [withFirstCoord, secondComplexCoordinate, realFourSpaceToComplexPair]
theorem withFirstCoord_mem_chartCuspComplement {g : GluingData} (t : ℝ) {x : RealFourSpace} (hx : x ∈ chartCuspComplement g) : withFirstCoord t x ∈ chartCuspComplement g := by
  show secondComplexCoordinate (withFirstCoord t x) ∈ g.cuspComplement; rw [secondComplexCoord_withFirstCoord]; exact hx
theorem logConformalFactor_withFirstCoord (c : ConstantChoice) (g : GluingData) (t : ℝ) (x : RealFourSpace) : logConformalFactor c g (withFirstCoord t x) = piecewiseDepth c g (secondComplexCoordinate x) - t := by
  simp only [logConformalFactor, secondComplexCoord_withFirstCoord, withFirstCoord_apply_zero]

section
variable {c : ConstantChoice} {C : ℝ} {g : GluingData} {be : ℂ → ℝ} (hD : DepthTransformProperties c C g be) {S : StepFunctionPair} {cW y : ℝ}
  (h1 : 1 ≤ cW * √g.depth) (h2 : cW ≤ 1 / 10 ^ 6) (hy : 0 ≤ y)
include hD h1 h2 hy

theorem geometricDepth_le_of_firstCoord_le {x x' : RealFourSpace} (hx : x ∈ chartCuspComplement g) (hz : secondComplexCoordinate x' = secondComplexCoordinate x) (h : x' 0 ≤ x 0) :
    geometricDepth c g be S cW y x ≤ geometricDepth c g be S cW y x' := by
  have hm := (((hD S cW h1 h2).2.2 y hy).2 x hx).2.2.2.1 x' hz
  by_contra hlt
  replace hlt := not_le.mp hlt
  have : geometricChart c g be S cW y x 0 < geometricChart c g be S cW y x' 0 := by
    rw [geometricChart_apply_zero, geometricChart_apply_zero]; linarith
  have := hm.2 this
  linarith

theorem min_logConformalFactor_le_geometricDepth {x : RealFourSpace} (hx : x ∈ chartCuspComplement g) : min (logConformalFactor c g x) (g.depth / 10 ^ 7) ≤ geometricDepth c g be S cW y x := by
  by_cases hl : logConformalFactor c g x ≤ g.depth / 10 ^ 7
  · rw [(((hD S cW h1 h2).2.2 y hy).2 x hx).2.2.2.2.2.2.1 (Or.inl hl)]; exact min_le_left _ _
  · replace hl := not_le.mp hl
    set x' := withFirstCoord (piecewiseDepth c g (secondComplexCoordinate x) - g.depth / 10 ^ 7) x
    have hx' : x' ∈ chartCuspComplement g := withFirstCoord_mem_chartCuspComplement _ hx
    have hl' : logConformalFactor c g x' = g.depth / 10 ^ 7 := by rw [logConformalFactor_withFirstCoord]; ring
    have e' := (((hD S cW h1 h2).2.2 y hy).2 _ hx').2.2.2.2.2.2.1 (Or.inl hl'.le)
    have hle := geometricDepth_le_of_firstCoord_le (S := S) hD h1 h2 hy hx' (secondComplexCoord_withFirstCoord _ _).symm (by
      rw [withFirstCoord_apply_zero]; unfold logConformalFactor at hl; linarith)
    rw [e', hl'] at hle
    exact (min_le_right _ _).trans hle

theorem add_geometricDepth_add_half_eq_widthScale_mul {x : RealFourSpace} (hx : x ∈ chartCuspComplement g) (h : |x 0 / lengthScale c g.depth| ≤ 1 / 2 - 1 / 10 ^ 5) :
    c.lengthOffset + geometricDepth c g be S cW y x + be (secondComplexCoordinate x) / 2 = widthScale c g.depth cW y (be (secondComplexCoordinate x)) * (1 / 2 - x 0 / lengthScale c g.depth) :=
  (((hD S cW h1 h2).2.2 y hy).2 x hx).2.2.2.2.2.2.2 h

theorem add_geometricDepth_add_half_le_widthScale_mul {x : RealFourSpace} (hx : x ∈ chartCuspComplement g) {t : ℝ} (ht : t ≤ x 0) (h : |t / lengthScale c g.depth| ≤ 1 / 2 - 1 / 10 ^ 5) :
    c.lengthOffset + geometricDepth c g be S cW y x + be (secondComplexCoordinate x) / 2 ≤ widthScale c g.depth cW y (be (secondComplexCoordinate x)) * (1 / 2 - t / lengthScale c g.depth) := by
  have hx' : withFirstCoord t x ∈ chartCuspComplement g := withFirstCoord_mem_chartCuspComplement _ hx
  have hle := geometricDepth_le_of_firstCoord_le (S := S) hD h1 h2 hy hx (secondComplexCoord_withFirstCoord t x) (by rw [withFirstCoord_apply_zero]; exact ht)
  have hm := add_geometricDepth_add_half_eq_widthScale_mul (S := S) hD h1 h2 hy hx' (by rw [withFirstCoord_apply_zero]; exact h)
  rw [secondComplexCoord_withFirstCoord, withFirstCoord_apply_zero] at hm
  linarith

end

theorem lengthScale_le_widthScale {c : ConstantChoice} {C : ℝ} {g : GluingData} {be : ℂ → ℝ} (hD : DepthTransformProperties c C g be) (S : StepFunctionPair) {cW y : ℝ}
    (h1 : 1 ≤ cW * √g.depth) (h2 : cW ≤ 1 / 10 ^ 6) (hy : 0 ≤ y) {x : RealFourSpace} (hx : x ∈ chartCuspComplement g) :
    lengthScale c g.depth ≤ widthScale c g.depth cW y (be (secondComplexCoordinate x)) :=
  (((hD S cW h1 h2).2.2 y hy).2 x hx).2.2.2.2.2.1

end MonopoleEquations.GeometricChartDepth
