import Mathlib
noncomputable section
namespace MonopoleEquations
namespace ConformalCurvature

def skewLastPair (w : Fin 4 → Fin 4 → Fin 4 → ℝ) (a b m : Fin 4) : ℝ := w a b m - w a m b

def structureCoeff (ω : Fin 4 → Fin 4 → Fin 4 → ℝ) (a b m : Fin 4) : ℝ := ω a b m - ω b a m

def conformalConnectionCoeff (φ : ℝ) (p : Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → Fin 4 → ℝ) (a b m : Fin 4) : ℝ :=
  φ * ω a b m + (if a = b then p m else 0) - (if a = m then p b else 0)

def conformalStructureCoeff (φ : ℝ) (p : Fin 4 → ℝ) (c : Fin 4 → Fin 4 → Fin 4 → ℝ) (a b m : Fin 4) : ℝ :=
  φ * c a b m + (if b = m then p a else 0) - (if a = m then p b else 0)

def covariantSecondDerivCoord (D : Fin 4 → Fin 4 → ℝ) (p : Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → Fin 4 → ℝ) (a b : Fin 4) : ℝ :=
  D a b - ∑ m, ω a b m * p m

def conformalCurvatureExpansion (φ : ℝ) (p : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dω1 dω2 : ℝ) (i j k l : Fin 4) : ℝ :=
  φ * (p i * ω j k l + φ * dω1 + (if j = k then D i l else 0) - (if j = l then D i k else 0)) -
    φ * (p j * ω i k l + φ * dω2 + (if i = k then D j l else 0) - (if i = l then D j k else 0)) +
    ∑ m, (conformalConnectionCoeff φ p ω j k m * conformalConnectionCoeff φ p ω i m l - conformalConnectionCoeff φ p ω i k m * conformalConnectionCoeff φ p ω j m l) -
    ∑ m, conformalStructureCoeff φ p (structureCoeff ω) i j m * conformalConnectionCoeff φ p ω m k l

def conformalCurvatureFormula (φ : ℝ) (p : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → ℝ) (ω : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dω1 dω2 : ℝ) (i j k l : Fin 4) : ℝ :=
  φ ^ 2 * (dω1 - dω2 + ∑ m, (ω j k m * ω i m l - ω i k m * ω j m l) - ∑ m, structureCoeff ω i j m * ω m k l) +
    φ * ((if j = k then covariantSecondDerivCoord D p ω i l else 0) + (if i = l then covariantSecondDerivCoord D p ω j k else 0) -
      (if i = k then covariantSecondDerivCoord D p ω j l else 0) - (if j = l then covariantSecondDerivCoord D p ω i k else 0)) -
    (∑ m, p m ^ 2) * ((if j = k ∧ i = l then 1 else 0) - if i = k ∧ j = l then 1 else 0)

def ConformalCurvatureIdentityAt (i : Fin 4) : Prop := ∀ (φ : ℝ) (p : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → ℝ)
  (w : Fin 4 → Fin 4 → Fin 4 → ℝ) (dω1 dω2 : ℝ) (j k l : Fin 4),
  conformalCurvatureExpansion φ p D (skewLastPair w) dω1 dω2 i j k l = conformalCurvatureFormula φ p D (skewLastPair w) dω1 dω2 i j k l

theorem conformalCurvatureIdentityAt_zero : ConformalCurvatureIdentityAt 0 := by
  intro φ p D w dω1 dω2 j k l
  simp only [conformalCurvatureExpansion, conformalCurvatureFormula, conformalConnectionCoeff, conformalStructureCoeff, structureCoeff, covariantSecondDerivCoord, skewLastPair, Fin.sum_univ_four]
  fin_cases j <;> fin_cases k <;> fin_cases l <;> simp <;> ring1

theorem conformalCurvatureIdentityAt_one : ConformalCurvatureIdentityAt 1 := by
  intro φ p D w dω1 dω2 j k l
  simp only [conformalCurvatureExpansion, conformalCurvatureFormula, conformalConnectionCoeff, conformalStructureCoeff, structureCoeff, covariantSecondDerivCoord, skewLastPair, Fin.sum_univ_four]
  fin_cases j <;> fin_cases k <;> fin_cases l <;> simp <;> ring1

end ConformalCurvature
end MonopoleEquations
