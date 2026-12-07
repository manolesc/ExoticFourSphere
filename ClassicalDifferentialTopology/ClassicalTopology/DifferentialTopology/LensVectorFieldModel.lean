import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.FlowDiffeomorphism
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.LensVectorFieldModel

abbrev ModelSpace (p q : ℕ) : Type :=
  EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))

def firstPlanarCoord {p q : ℕ} (z : ModelSpace p q) : ℝ := z.1 0

def secondPlanarCoord {p q : ℕ} (z : ModelSpace p q) : ℝ := z.1 1

lemma firstPlanarCoord_eq {p q : ℕ} (z : ModelSpace p q) : firstPlanarCoord z = z.1 0 := rfl

lemma secondPlanarCoord_eq {p q : ℕ} (z : ModelSpace p q) : secondPlanarCoord z = z.1 1 := rfl

def parabolicLens : Set (EuclideanSpace ℝ (Fin 2)) := {w | w 0 ^ 2 - 1 ≤ w 1 ∧ w 1 ≤ 0}

def parabolaOvershoot (ε : ℝ) : ℝ := ε / 4

def cutoffOverhang (ε : ℝ) : ℝ := ε / 16

lemma cutoffOverhang_pos {ε : ℝ} (hε : 0 < ε) : 0 < cutoffOverhang ε := by unfold cutoffOverhang; positivity

def horizontalCutoff {ε : ℝ} (hε : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨1, 1 + cutoffOverhang ε, one_pos, by linarith [cutoffOverhang_pos hε]⟩

def cutoffParabola {ε : ℝ} (hε : 0 < ε) (x : ℝ) : ℝ := horizontalCutoff hε x * (1 + parabolaOvershoot ε - x ^ 2)

def descendingTransition {ε : ℝ} (_hε : 0 < ε) (y : ℝ) : ℝ :=
  1 - Real.smoothTransition ((y - parabolaOvershoot ε / 2) / (parabolaOvershoot ε / 2))

def stripCutoff {ε : ℝ} (hε : 0 < ε) (x y : ℝ) : ℝ := descendingTransition hε y * descendingTransition hε (-y - cutoffParabola hε x)

def cutoffBump (k : ℕ) {δ'' : ℝ} (hδ : 0 < δ'') : ContDiffBump (0 : EuclideanSpace ℝ (Fin k)) :=
  ⟨δ'' / 2, δ'', by positivity, by linarith⟩

def planarFactor {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(cutoffParabola hε (w 0) * stripCutoff hε (w 0) (w 1))

def fieldCoefficient (p q : ℕ) {ε δ'' : ℝ} (hε : 0 < ε) (hδ : 0 < δ'') (z : ModelSpace p q) : ℝ :=
  cutoffBump p hδ z.2.1 * cutoffBump q hδ z.2.2 * planarFactor hε z.1

def modelVectorField (p q : ℕ) {ε δ'' : ℝ} (hε : 0 < ε) (hδ : 0 < δ'') (z : ModelSpace p q) : ModelSpace p q :=
  (fieldCoefficient p q hε hδ z • EuclideanSpace.single 1 1, 0)

lemma contDiff_planeCoord (i : Fin 2) : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w i :=
  contDiff_piLp_apply 2

theorem modelVectorField_snd {p q : ℕ} {ε δ'' : ℝ} (hε : 0 < ε) (hδ : 0 < δ'') (z : ModelSpace p q) :
    (modelVectorField p q hε hδ z).2 = 0 := rfl

lemma dist_le_abs_add_abs (w w' : EuclideanSpace ℝ (Fin 2)) :
    dist w w' ≤ |w 0 - w' 0| + |w 1 - w' 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
  simp only [Real.dist_eq]
  nlinarith [abs_nonneg (w 0 - w' 0), abs_nonneg (w 1 - w' 1), sq_abs (w 0 - w' 0),
    sq_abs (w 1 - w' 1)]

def planePoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] lemma planePoint_zero (x y : ℝ) : planePoint x y 0 = x := rfl

@[simp] lemma planePoint_one (x y : ℝ) : planePoint x y 1 = y := rfl

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.LensVectorFieldModel
