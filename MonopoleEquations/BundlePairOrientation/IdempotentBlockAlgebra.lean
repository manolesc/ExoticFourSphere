import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.UnitChargeBlockCriterion
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace IdempotentBlockMap

section
variable {R : Type*} [Ring R]

theorem mul_proj_add_compl_mul (π x y : R) (hπ : π * π = π) (hy : π * y = y * π) :
    (x * π + (1 - π)) * (y * π + (1 - π)) = x * y * π + (1 - π) := by
  have e : (x * π + (1 - π)) * (y * π + (1 - π)) =
      x * (π * y) * π + x * (π - π * π) + ((y * π) - π * (y * π)) + (1 - π - π + π * π) := by
    noncomm_ring
  have h1 : π * (y * π) = y * π := by rw [← mul_assoc, hy, mul_assoc, hπ]
  have h2 : x * (y * π) * π = x * y * π := by rw [mul_assoc, mul_assoc, hπ, ← mul_assoc]
  rw [e, hy, h1, h2, hπ]; noncomm_ring

theorem one_mul_proj_add_compl (π : R) : (1 : R) * π + (1 - π) = 1 := by noncomm_ring

theorem proj_add_compl_mul_comm_of_intertwines (π x y k : R) (hk : π * k = k * π) (hxy : x * k = k * y) :
    (x * π + (1 - π)) * k = k * (y * π + (1 - π)) := by
  have e1 : (x * π + (1 - π)) * k = x * (π * k) + k - π * k := by noncomm_ring
  rw [e1, hk, ← mul_assoc, hxy]
  noncomm_ring

theorem mul_add_one_sub_comm_of_comm (π x c : R) (hc : c * π = π * c) (hx : c * x = x * c) :
    (x * π + (1 - π)) * c = c * (x * π + (1 - π)) := by
  have e1 : (x * π + (1 - π)) * c = x * (π * c) + c - π * c := by noncomm_ring
  have e2 : c * (x * π + (1 - π)) = (c * x) * π + c - c * π := by noncomm_ring
  rw [e1, e2, hx, ← hc, mul_assoc]

theorem mul_add_one_sub_mul_one_sub (π x : R) (hπ : π * π = π) : (x * π + (1 - π)) * (1 - π) = 1 - π := by
  have e : (x * π + (1 - π)) * (1 - π) = x * (π - π * π) + (1 - π - π + π * π) := by noncomm_ring
  rw [e, hπ]; noncomm_ring

theorem mul_add_one_sub_comm_idempotent (π x : R) (hπ : π * π = π) (hx : π * x = x * π) :
    (x * π + (1 - π)) * π = π * (x * π + (1 - π)) := by
  have e1 : (x * π + (1 - π)) * π = x * (π * π) + (π - π * π) := by noncomm_ring
  have e2 : π * (x * π + (1 - π)) = (π * x) * π + (π - π * π) := by noncomm_ring
  rw [e1, e2, hx, mul_assoc, hπ]

theorem mul_add_one_sub_comm_mul_idempotent (π x y : R) (hπ : π * π = π) (hx : π * x = x * π) (hy : π * y = y * π)
    (hxy : x * y = y * x) : (x * π + (1 - π)) * (y * π) = (y * π) * (x * π + (1 - π)) := by
  have e1 : (x * π + (1 - π)) * (y * π) = x * (π * y) * π + (y * π - π * y * π) := by noncomm_ring
  have e2 : (y * π) * (x * π + (1 - π)) = y * (π * x) * π + (y * π - y * (π * π)) := by noncomm_ring
  rw [e1, e2, hy, hx]
  simp only [mul_assoc, hπ, sub_self, add_zero]
  rw [← mul_assoc, hxy, mul_assoc]

end

theorem isInvertible_of_mul_eq_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E →L[ℝ] E)
    (h1 : g * f = 1) (h2 : f * g = 1) : f.IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse f g
    (fun x => by simpa using congrArg (fun T : E →L[ℝ] E => T x) h1)
    (fun x => by simpa using congrArg (fun T : E →L[ℝ] E => T x) h2), rfl⟩

end IdempotentBlockMap
end MonopoleEquations
