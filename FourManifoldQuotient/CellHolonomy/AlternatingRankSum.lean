import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.AlternatingRankSum
import Mathlib.Analysis.Complex.Circle
import FourManifoldQuotient.CellHolonomy.ChamberDirections

open scoped ContinuousMap
open Set ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace FourManifoldQuotient

def HasFiniteHomology (Y : Type) [TopologicalSpace Y] : Prop := ∃ d, FiniteHomologyVanishingAbove Y d

def HasAlternatingRankSum (Y : Type) [TopologicalSpace Y] (c : ℤ) : Prop :=
  ∃ d, FiniteHomologyVanishingAbove Y d ∧ truncatedAlternatingRankSum Y (d + 1) = c

def AlternatingRankSumBasicProperties : Prop :=
  (∀ (Y : Type) [TopologicalSpace Y], HasFiniteHomology Y → ∃ c, HasAlternatingRankSum Y c) ∧
  (∀ (Y : Type) [TopologicalSpace Y] (c c' : ℤ), HasAlternatingRankSum Y c → HasAlternatingRankSum Y c' → c = c') ∧
  (∀ (Y : Type) [TopologicalSpace Y] (c : ℤ) (d : ℕ), HasAlternatingRankSum Y c → FiniteHomologyVanishingAbove Y d →
    truncatedAlternatingRankSum Y (d + 1) = c) ∧
  (∀ (Y Z : Type) [TopologicalSpace Y] [TopologicalSpace Z] (c : ℤ),
    Y ≃ₕ Z → HasAlternatingRankSum Y c → HasAlternatingRankSum Z c) ∧
  (∀ (Y : Type) [TopologicalSpace Y] [ContractibleSpace Y], HasAlternatingRankSum Y 1) ∧
  (∀ (Y : Type) [TopologicalSpace Y] [IsEmpty Y], HasAlternatingRankSum Y 0)

def AlternatingRankSumOpenUnionFormula : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (U V : Set Y), IsOpen U → IsOpen V →
    (∀ a b c : ℤ, HasAlternatingRankSum ↥U a → HasAlternatingRankSum ↥V b → HasAlternatingRankSum ↥(U ∩ V) c → HasAlternatingRankSum ↥(U ∪ V) (a + b - c)) ∧
    (HasFiniteHomology ↥(U ∪ V) → HasFiniteHomology ↥(U ∩ V) → HasFiniteHomology ↥U ∧ HasFiniteHomology ↥V) ∧
    (HasFiniteHomology ↥(U ∪ V) → HasFiniteHomology ↥U → HasFiniteHomology ↥V → HasFiniteHomology ↥(U ∩ V))

def AlternatingRankSumProdCircleZero : Prop :=
  ∀ (V : Type) [TopologicalSpace V], HasFiniteHomology V ∨ HasFiniteHomology (V × Circle) → HasAlternatingRankSum (V × Circle) 0 ∧ HasFiniteHomology V

def AlternatingRankSumZeroOfCircleFlow : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (φ : C(ℝ × Y, Y)) (ψ : C(Y, Circle)),
    (∀ y, φ (0, y) = y) → (∀ s t y, φ (s + t, y) = φ (s, φ (t, y))) →
    (∀ s y, ψ (φ (s, y)) = Circle.exp s * ψ y) → HasFiniteHomology ↥(ψ ⁻¹' {1}) → HasAlternatingRankSum Y 0

def AlternatingRankSumPuncturedPlaneAndArrangement : Prop :=
  (∀ S : Finset ℂ, HasAlternatingRankSum ↥((S : Set ℂ)ᶜ) (1 - S.card)) ∧ HasAlternatingRankSum ↥arrangementComplement 2

end FourManifoldQuotient
