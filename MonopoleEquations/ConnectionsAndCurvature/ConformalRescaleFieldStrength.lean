import MonopoleEquations.ConnectionsAndCurvature.ConformalChangeAndConstantCurvature
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConformalRescaleEquations

theorem directionalDeriv_conformalRescale {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (e : Frame) (φ : RealFourSpace → ℝ)
    (f : RealFourSpace → A) (x : RealFourSpace) (i : Fin 4) : (e.conformalRescale φ).directionalDeriv i f x = φ x • e.directionalDeriv i f x := by
  simp [Frame.directionalDeriv, Frame.basisVector, Frame.conformalRescale]

theorem selfDualConnectionForm_conformalRescale [Fact MetricConformalChange] {e : Frame} {U : Set RealFourSpace} {φ : RealFourSpace → ℝ} (he : e.IsSmoothOn U)
    (hφ : ContDiffOn ℝ ∞ φ U) (hpos : ∀ x ∈ U, 0 < φ x) {x : RealFourSpace} (hx : x ∈ U) (i : Fin 4) :
    (e.conformalRescale φ).selfDualConnectionForm x i = φ x • e.selfDualConnectionForm x i +
      ∑ k, (e.directionalDeriv k φ x / 4) • (quaternionBasis k * star (quaternionBasis i) - quaternionBasis i * star (quaternionBasis k)) := by
  have hl : ∀ j k, (e.conformalRescale φ).connectionCoeff i j k x = φ x * e.connectionCoeff i j k x + (if i = j then e.directionalDeriv k φ x else 0) -
      if i = k then e.directionalDeriv j φ x else 0 := fun j k => ((Fact.out : MetricConformalChange).connectionCoeff_conformalRescale he hφ hpos x hx i j k).2
  simp only [Frame.selfDualConnectionForm, hl, Fin.sum_univ_four]
  fin_cases i <;> simp <;> module

theorem antiSelfDualConnectionForm_conformalRescale [Fact MetricConformalChange] {e : Frame} {U : Set RealFourSpace} {φ : RealFourSpace → ℝ} (he : e.IsSmoothOn U)
    (hφ : ContDiffOn ℝ ∞ φ U) (hpos : ∀ x ∈ U, 0 < φ x) {x : RealFourSpace} (hx : x ∈ U) (i : Fin 4) :
    (e.conformalRescale φ).antiSelfDualConnectionForm x i = φ x • e.antiSelfDualConnectionForm x i -
      ∑ k, (e.directionalDeriv k φ x / 4) • (star (quaternionBasis i) * quaternionBasis k - star (quaternionBasis k) * quaternionBasis i) := by
  have hl : ∀ j k, (e.conformalRescale φ).connectionCoeff i j k x = φ x * e.connectionCoeff i j k x + (if i = j then e.directionalDeriv k φ x else 0) -
      if i = k then e.directionalDeriv j φ x else 0 := fun j k => ((Fact.out : MetricConformalChange).connectionCoeff_conformalRescale he hφ hpos x hx i j k).2
  simp only [Frame.antiSelfDualConnectionForm, hl, Fin.sum_univ_four]
  fin_cases i <;> simp <;> module

theorem fieldStrength_conformalRescale_smul [Fact MetricConformalChange] {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {φ : RealFourSpace → ℝ} {A : GaugePotential r s}
    (he : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U) (hpos : ∀ x ∈ U, 0 < φ x) {x : RealFourSpace} (hx : x ∈ U)
    (hA : DifferentiableAt ℝ A x) :
    fieldStrength (e.conformalRescale φ) (fun y => φ y • A y) x = φ x ^ 2 • fieldStrength e A x := by
  have hc : ∀ i j k, (e.conformalRescale φ).structureCoeff i j k x = φ x * e.structureCoeff i j k x + (if j = k then e.directionalDeriv i φ x else 0) -
      (if i = k then e.directionalDeriv j φ x else 0) := fun i j k =>
    ((Fact.out : MetricConformalChange).connectionCoeff_conformalRescale he hφ hpos x hx i j k).1
  have hφx : DifferentiableAt ℝ φ x := he.differentiableAt hφ hx
  have hAj : ∀ j, DifferentiableAt ℝ (fun y => A y j) x := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).differentiableAt.comp x hA
  have hd : ∀ i j, (e.conformalRescale φ).directionalDeriv i (fun y => φ y • A y j) x =
      φ x • (e.directionalDeriv i φ x • A x j + φ x • e.directionalDeriv i (fun y => A y j) x) := by
    intro i j
    rw [directionalDeriv_conformalRescale, Frame.directionalDeriv_smul hφx (hAj j)]
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  simp only [fieldStrength, PiLp.toLp_apply, PiLp.smul_apply]
  rw [hd, hd]
  simp only [hc, map_smul,
    smul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> module

end ConformalRescaleEquations
end MonopoleEquations
