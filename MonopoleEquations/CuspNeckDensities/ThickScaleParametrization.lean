import MonopoleEquations.CuspNeckDensities.AnalyticInverseOnInjective
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.ThickPuncturedDiscCharts

def modulusOfScale (c : ConstantChoice) (s : ℝ) : ℝ := 1 / (2 * s) - c.lengthOffset

def fibreDataOfScale (P : LengthIndependentData) (t s : ℝ) : HolomorphicFibreData :=
  ⟨P.twistedCoordinate (modulusOfScale P.constants s) 1, fun x => initialDensity P.constants (modulusOfScale P.constants s) t (P.twistedCoordinate (modulusOfScale P.constants s) 1 x), P.latticePhaseForm (modulusOfScale P.constants s)⟩

def scaleAtTime (P : LengthIndependentData) (σ : ℝ) : ℝ := scaleOfModulus P.constants (P.rampedModulus σ)

theorem modulusOfScale_scaleOfModulus (c : ConstantChoice) (l : ℝ) (h : 0 < l + c.lengthOffset) : modulusOfScale c (scaleOfModulus c l) = l := by
  unfold modulusOfScale scaleOfModulus
  have : (2 * l + 2 * c.lengthOffset) ≠ 0 := by linarith
  field_simp
  ring

theorem fibreData_eq_fibreDataOfScale_of_nonpos (P : LengthIndependentData) (hw : P.CoordinateFamilySpec) (hok : P.IsAdmissible) (t σ : ℝ) (hσ : σ ≤ 0) :
    P.fibreData t σ P.baseBound = fibreDataOfScale P t (scaleAtTime P σ) := by
  have hl : modulusOfScale P.constants (scaleAtTime P σ) = P.rampedModulus σ := by
    unfold scaleAtTime
    apply modulusOfScale_scaleOfModulus
    have := (hw.contDiff_rampedModulus.2 σ).1
    have := hok.one_le_lengthOffset
    have := hok.hundred_mul_terminalDepth_add_lengthOffset_le
    have := hok.initialDepth_add_two_le_terminalDepth
    have := hok.twenty_le_initialDepth
    nlinarith
  have h1 : smoothStep (σ - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h0 : smoothStep σ = 0 := Real.smoothTransition.zero_of_nonpos hσ
  unfold LengthIndependentData.fibreData fibreDataOfScale
  rw [hl]
  congr 1
  · funext x
    exact ((hw.complexCoordinate_eq_of_small_time σ P.baseBound (by linarith) x).1 (by linarith))
  · funext x
    unfold LengthIndependentData.density
    rw [h1]
    simp
  · funext x
    unfold LengthIndependentData.phaseForm
    rw [h0]
    simp

end MonopoleEquations.ThickPuncturedDiscCharts
