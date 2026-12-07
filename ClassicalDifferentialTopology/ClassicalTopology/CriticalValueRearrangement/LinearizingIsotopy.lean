import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section

open Set Function Filter Metric
open scoped Topology ContDiff NNReal

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure LinearizingIsotopy (h : E → E) (δ : ℝ) where
  bump : E → ℝ
  map : ℝ → E → E
  invMap : ℝ → E → E
  contDiff_bump : ContDiff ℝ ∞ bump
  bump_mem_Icc : ∀ x, bump x ∈ Icc (0 : ℝ) 1
  bump_eq_one : ∀ x ∈ closedBall (0 : E) (δ / 2), bump x = 1
  bump_eq_zero : ∀ x, δ ≤ ‖x‖ → bump x = 0
  map_eq : ∀ t x, map t x = x + (Real.smoothTransition t * bump x) • (h x - x)
  contDiff_map : ContDiff ℝ ∞ (uncurry map)
  contDiff_invMap : ContDiff ℝ ∞ (uncurry invMap)
  invMap_map : ∀ t x, invMap t (map t x) = x
  map_invMap : ∀ t x, map t (invMap t x) = x

namespace LinearizingIsotopy

variable {h : E → E} {δ : ℝ} (I : LinearizingIsotopy h δ)

theorem map_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : E) : I.map t x = x := by
  simp [I.map_eq, Real.smoothTransition.zero_of_nonpos ht]

theorem isotopy_zero_apply (x : E) : I.map 0 x = x := I.map_of_nonpos le_rfl x

theorem map_of_one_le {t : ℝ} (ht : 1 ≤ t) {x : E} (hx : x ∈ closedBall (0 : E) (δ / 2)) :
    I.map t x = h x := by
  rw [I.map_eq, Real.smoothTransition.one_of_one_le ht, I.bump_eq_one x hx, one_mul, one_smul,
    add_sub_cancel]

theorem isotopy_one_eq_of_mem_closedBall {x : E} (hx : x ∈ closedBall (0 : E) (δ / 2)) : I.map 1 x = h x :=
  I.map_of_one_le le_rfl hx

theorem map_eq_self_of_le_norm (t : ℝ) {x : E} (hx : δ ≤ ‖x‖) : I.map t x = x := by
  rw [I.map_eq, I.bump_eq_zero x hx, mul_zero, zero_smul, add_zero]

theorem invMap_eq_self_of_le_norm (t : ℝ) {x : E} (hx : δ ≤ ‖x‖) : I.invMap t x = x := by
  conv_lhs => rw [← I.map_eq_self_of_le_norm t hx]
  exact I.invMap_map t x

theorem map_injective (t : ℝ) : Injective (I.map t) := LeftInverse.injective (I.invMap_map t)

theorem norm_map_lt_iff (t : ℝ) (x : E) : ‖I.map t x‖ < δ ↔ ‖x‖ < δ := by
  constructor
  · intro h1
    by_contra hx
    rw [I.map_eq_self_of_le_norm t (not_lt.1 hx)] at h1
    exact hx h1
  · intro hx
    by_contra h1
    have h2 : I.map t x = x := I.map_injective t (I.map_eq_self_of_le_norm t (not_lt.1 h1))
    rw [h2] at h1
    exact h1 hx

theorem norm_invMap_lt_iff (t : ℝ) (y : E) : ‖I.invMap t y‖ < δ ↔ ‖y‖ < δ := by
  rw [← I.norm_map_lt_iff t (I.invMap t y), I.map_invMap]

end LinearizingIsotopy

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
