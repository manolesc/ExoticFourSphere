import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.ManifoldBoundary
import Mathlib.Geometry.Manifold.SmoothEmbedding

open scoped Topology Manifold ContDiff
open Set Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

section

variable (n : ℕ)

def consCoordEquiv : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (Fin.cons p.2 (WithLp.ofLp p.1))
      invFun := fun y => (dropFirstCoord n y, y 0)
      map_add' := fun p q => by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c p => by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      left_inv := fun p => by
        ext i <;> simp
      right_inv := fun y => by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }

@[simp] lemma consCoordEquiv_mk_zero (z : EuclideanSpace ℝ (Fin n)) :
    consCoordEquiv n (z, 0) = insertZeroFirstCoord n z := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [consCoordEquiv]

end

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar
