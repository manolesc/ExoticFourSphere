import MonopoleEquations.PhaseTransitionEnergy.ReferencePotential
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CutoffPotentialFieldStrength

def diagonalCLM : ℍ →L[ℝ] GaugeAmbientAlgebra 2 2 := LinearMap.toContinuousLinearMap
  { toFun := fun p => (![p, p], 0)
    map_add' := fun p q => by
      refine Prod.ext (funext fun a => ?_) (by simp)
      fin_cases a <;> simp
    map_smul' := fun c p => by
      refine Prod.ext (funext fun a => ?_) (by simp)
      fin_cases a <;> simp }

@[simp] theorem diagonalCLM_apply (p : ℍ) : diagonalCLM p = (![p, p], 0) := rfl

def diagonalGaugeAlgebraCLM : ℍ →L[ℝ] InfinitesimalGaugeAlgebra 2 2 := InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L diagonalCLM

theorem diagonalGaugeAlgebraCLM_apply (p : ℍ) : diagonalGaugeAlgebraCLM p = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (![p, p], 0) := rfl

theorem toGaugeAlgebra_diagonalGaugeAlgebraCLM (p : ℍ) (hp : p.re = 0) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (diagonalGaugeAlgebraCLM p) = diagonalCLM p := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · fin_cases a <;> ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra, diagonalGaugeAlgebraCLM, InfinitesimalGaugeAlgebra.ofGaugeAlgebra, imaginaryQuaternion, imCoords, hp]
  · apply Complex.ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra, diagonalGaugeAlgebraCLM, InfinitesimalGaugeAlgebra.ofGaugeAlgebra]

theorem diagonalCLM_mul (p q : ℍ) : diagonalCLM p * diagonalCLM q = diagonalCLM (p * q) := by
  refine Prod.ext (funext fun a => ?_) (by simp)
  fin_cases a <;> simp

theorem bracket_diagonalGaugeAlgebraCLM (p q : ℍ) (hp : p.re = 0) (hq : q.re = 0) :
    InfinitesimalGaugeAlgebra.bracket (diagonalGaugeAlgebraCLM p) (diagonalGaugeAlgebraCLM q) = diagonalGaugeAlgebraCLM (p * q - q * p) := by
  have h : InfinitesimalGaugeAlgebra.bracket (diagonalGaugeAlgebraCLM p) (diagonalGaugeAlgebraCLM q) =
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra (diagonalGaugeAlgebraCLM p) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (diagonalGaugeAlgebraCLM q) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (diagonalGaugeAlgebraCLM q) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (diagonalGaugeAlgebraCLM p)) := rfl
  rw [h, toGaugeAlgebra_diagonalGaugeAlgebraCLM p hp, toGaugeAlgebra_diagonalGaugeAlgebraCLM q hq, diagonalCLM_mul, diagonalCLM_mul, ← map_sub]
  rfl

theorem diagonalImagUnit_eq : diagonalImagUnit = diagonalGaugeAlgebraCLM (imaginaryUnits 0) := by
  ext (⟨a, k⟩ | b)
  · fin_cases a <;> fin_cases k <;> simp [diagonalImagUnit, diagonalGaugeAlgebraCLM, InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.basisVector, imCoords, imaginaryUnits]
  · simp [diagonalImagUnit, diagonalGaugeAlgebraCLM, InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.basisVector]

end CutoffPotentialFieldStrength
end MonopoleEquations

namespace MonopoleEquations
namespace CutoffPotentialFieldStrength
variable {r s : ℕ}

theorem fieldStrength_congr_of_eventuallyEq (e : Frame) {A A' : GaugePotential r s} {x : RealFourSpace} (h : A =ᶠ[𝓝 x] A') :
    fieldStrength e A x = fieldStrength e A' x := by
  have hj : ∀ j, (fun y => A y j) =ᶠ[𝓝 x] (fun y => A' y j) := fun j => h.mono fun y hy => by
    simp [hy]
  have hx : A x = A' x := h.eq_of_nhds
  simp only [fieldStrength, Frame.directionalDeriv_congr (hj _), hx]

theorem fieldStrength_apply (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x i j = e.directionalDeriv i (fun y => A y j) x - e.directionalDeriv j (fun y => A y i) x + InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) -
      ∑ k, e.structureCoeff i j k x • A x k := rfl

theorem fieldStrength_add_smul (e : Frame) {A0 a : GaugePotential r s} {ζ : RealFourSpace → ℝ} {x : RealFourSpace}
    (hA : ∀ j, DifferentiableAt ℝ (fun y => A0 y j) x) (ha : ∀ j, DifferentiableAt ℝ (fun y => a y j) x)
    (hζ : DifferentiableAt ℝ ζ x) (i j : Fin 4) :
    fieldStrength e (fun y => A0 y + ζ y • a y) x i j = (1 - ζ x) • fieldStrength e A0 x i j +
      ζ x • fieldStrength e (fun y => A0 y + a y) x i j + (e.directionalDeriv i ζ x • a x j - e.directionalDeriv j ζ x • a x i) +
      (ζ x ^ 2 - ζ x) • InfinitesimalGaugeAlgebra.bracket (a x i) (a x j) := by
  have e1 : ∀ k, (fun y => (A0 y + ζ y • a y) k) = fun y => A0 y k + ζ y • a y k := fun k => by
    funext y; simp
  have e2 : ∀ k, (fun y => (A0 y + a y) k) = fun y => A0 y k + a y k := fun k => by
    funext y; simp
  have hs : ∀ k, DifferentiableAt ℝ (fun y => ζ y • a y k) x := fun k => hζ.smul (ha k)
  rw [fieldStrength_apply, fieldStrength_apply, fieldStrength_apply, e1, e1, e2, e2,
    Frame.directionalDeriv_add (hA j) (hs j), Frame.directionalDeriv_add (hA i) (hs i),
    Frame.directionalDeriv_smul hζ (ha j), Frame.directionalDeriv_smul hζ (ha i), Frame.directionalDeriv_add (hA j) (ha j), Frame.directionalDeriv_add (hA i) (ha i)]
  have h1 : ∑ k, e.structureCoeff i j k x • (A0 x + ζ x • a x) k =
      ∑ k, e.structureCoeff i j k x • A0 x k + ζ x • ∑ k, e.structureCoeff i j k x • a x k := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
      smul_comm (ζ x)]
  have h2 : ∑ k, e.structureCoeff i j k x • (A0 x + a x) k =
      ∑ k, e.structureCoeff i j k x • A0 x k + ∑ k, e.structureCoeff i j k x • a x k := by
    simp only [PiLp.add_apply, smul_add, Finset.sum_add_distrib]
  rw [h1, h2]
  generalize ∑ k, e.structureCoeff i j k x • A0 x k = S0
  generalize ∑ k, e.structureCoeff i j k x • a x k = S1
  simp only [PiLp.add_apply, PiLp.smul_apply, map_add, map_smul, add_apply, smul_apply]
  module

theorem fieldStrength_diagonalGaugeAlgebraCLM (e : Frame) {p : RealFourSpace → Fin 4 → ℍ} {x : RealFourSpace}
    (hd : ∀ j, DifferentiableAt ℝ (fun y => p y j) x) (hre : ∀ j, (p x j).re = 0) (i j : Fin 4) :
    fieldStrength e (fun y => WithLp.toLp 2 fun k => diagonalGaugeAlgebraCLM (p y k)) x i j =
      diagonalGaugeAlgebraCLM (e.directionalDeriv i (fun y => p y j) x - e.directionalDeriv j (fun y => p y i) x + (p x i * p x j - p x j * p x i) -
        ∑ k, e.structureCoeff i j k x • p x k) := by
  rw [fieldStrength_apply]
  rw [Frame.directionalDeriv_continuousLinearMap diagonalGaugeAlgebraCLM (hd j), Frame.directionalDeriv_continuousLinearMap diagonalGaugeAlgebraCLM (hd i), bracket_diagonalGaugeAlgebraCLM _ _ (hre i) (hre j)]
  simp [map_sub, map_add, map_sum, map_smul]

end CutoffPotentialFieldStrength
end MonopoleEquations
