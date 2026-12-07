import FourManifoldQuotient.CellHolonomy.PantsPotential
import FourManifoldQuotient.CellHolonomy.PantsTables
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Set unitInterval Classical Real

namespace FourManifoldQuotient
namespace PantsHolonomy

variable {X G : Type} [TopologicalSpace X] [Group G]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable (H : Holonomy X G) {A : Set E} {c : E} (hA : StarConvex ℝ c A) (hc : c ∈ A) (f : C(A, X))
include hA hc

theorem liftPotential_add_zsmul_eq_zpow_mul (v : E) (hv : ∀ k : ℤ, ∀ z ∈ A, z + (k : ℝ) • v ∈ A)
    (hf : ∀ (k : ℤ) z (hz : z ∈ A), f ⟨z + (k : ℝ) • v, hv k z hz⟩ = f ⟨z, hz⟩) (k : ℤ)
    {z : E} (hz : z ∈ A) :
    liftPotential H f c (z + (k : ℝ) • v) = liftPotential H f c (c + v) ^ k * liftPotential H f c z := by
  have base : ∀ (k : ℤ) {z} (_ : z ∈ A),
      liftPotential H f c (z + (k : ℝ) • v) = liftPotential H f c (c + (k : ℝ) • v) * liftPotential H f c z :=
    fun k z hz => liftPotential_add_eq_mul H hA hc f _ (hv k) (hf k) hz
  have step : ∀ k : ℤ, liftPotential H f c (c + ((k : ℝ) + 1) • v) =
      liftPotential H f c (c + v) * liftPotential H f c (c + (k : ℝ) • v) := by
    intro k
    have := base 1 (hv k c hc)
    rw [show c + (k : ℝ) • v + ((1 : ℤ) : ℝ) • v = c + ((k : ℝ) + 1) • v by
      rw [add_smul, Int.cast_one, one_smul, add_assoc]] at this
    simpa using this
  have hν : ∀ k : ℤ, liftPotential H f c (c + (k : ℝ) • v) = liftPotential H f c (c + v) ^ k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp [liftPotential_self H hA hc f]
    | succ n ih =>
      have := step n
      push_cast at this ih ⊢
      rw [this, ih, ← zpow_one_add, add_comm (1 : ℤ)]
    | pred n ih =>
      have := step (-(n : ℤ) - 1)
      push_cast at this ih ⊢
      rw [show (-(n : ℝ) - 1 + 1) = -(n : ℝ) by ring, ih] at this
      calc liftPotential H f c (c + (-(n : ℝ) - 1) • v)
          = (liftPotential H f c (c + v))⁻¹ * (liftPotential H f c (c + v) * liftPotential H f c (c + (-(n : ℝ) - 1) • v)) := by
            group
        _ = liftPotential H f c (c + v) ^ (-(n : ℤ) - 1) := by
            rw [← this, ← zpow_neg_one, ← zpow_add]; ring_nf
  rw [base k hz, hν]

end

theorem map_lowerIntervalCorrection (φ : G →* G) (α β : G) (w : ℂ) : φ (lowerIntervalCorrection α β w) = lowerIntervalCorrection (φ α) (φ β) w := by
  unfold lowerIntervalCorrection; split_ifs <;> simp

theorem lowerIntervalCorrection_mem_closure (α β μ : G) (w : ℂ) : lowerIntervalCorrection α β w ∈ Subgroup.closure {α, β, μ} := by
  unfold lowerIntervalCorrection
  split_ifs
  · exact one_mem _
  · exact inv_mem (Subgroup.subset_closure (by simp))
  · exact one_mem _
  · exact Subgroup.subset_closure (by simp)

theorem isPantsTable_map {ρ : ℂ → ℝ} {K K' : Holonomy ↥(pantsTube ρ) G} {α β μ : G} (h : IsPantsTable K α β μ) (φ : G →* G)
    (hK : ∀ ⦃p q⦄ (γ : Path p q), K'.toFun γ = φ (K.toFun γ)) : IsPantsTable K' (φ α) (φ β) (φ μ) where
  commute_angleLoop_loopMinusOne := h.commute_angleLoop_loopMinusOne.map φ
  commute_angleLoop_loopOne := h.commute_angleLoop_loopOne.map φ
  holonomy_eq_of_upperHalfPlane := by intro p q γ θ h1 h2; rw [hK, h.holonomy_eq_of_upperHalfPlane γ θ h1 h2, map_zpow]
  holonomy_eq_of_lowerHalfPlane := by intro p q γ θ h1 h2; rw [hK, h.holonomy_eq_of_lowerHalfPlane γ θ h1 h2]; simp [map_zpow, map_lowerIntervalCorrection]
  holonomy_mem_closure := by
    intro p q γ
    have := Subgroup.mem_map_of_mem φ (h.holonomy_mem_closure γ)
    rw [MonoidHom.map_closure] at this
    rw [hK]
    simpa [Set.image_insert_eq] using this

theorem exists_continuous_angle_lift (γ : C(I, Circle)) : ∃ θ : C(I, ℝ), ∀ t, Circle.exp (θ t) = γ t := by
  obtain ⟨Γ, h1, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts γ _ (Circle.exp_arg (γ 0)).symm
  exact ⟨Γ, fun t => congrFun h1 t⟩

noncomputable def argIco (z : Circle) : ℝ := toIcoMod two_pi_pos 0 (Complex.arg z)

theorem exp_argIco (z : Circle) : Circle.exp (argIco z) = z := by
  rw [argIco, ← self_sub_toIcoDiv_zsmul, ← Circle.exp_arg z]
  apply Circle.exp_eq_exp.2
  refine ⟨-(toIcoDiv two_pi_pos 0 (Complex.arg z)), ?_⟩
  rw [Circle.exp_arg z, zsmul_eq_mul]; push_cast; ring

theorem floor_argIco_div_two_pi_eq_zero (z : Circle) : ⌊argIco z / (2 * π)⌋ = 0 := by
  have h := toIcoMod_mem_Ico' two_pi_pos (Complex.arg z)
  rw [Int.floor_eq_zero_iff]
  constructor
  · exact div_nonneg h.1 two_pi_pos.le
  · rw [div_lt_one two_pi_pos]; exact h.2

theorem eq_argIco_add_floor_mul_two_pi_of_exp_eq {θ : ℝ} {z : Circle} (h : Circle.exp θ = z) :
    θ = argIco z + (⌊θ / (2 * π)⌋ : ℝ) * (2 * π) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h.trans (exp_argIco z).symm)
  have hfl : ⌊θ / (2 * π)⌋ = m := by
    rw [hm, add_div, mul_div_cancel_right₀ _ two_pi_pos.ne', Int.floor_add_intCast, floor_argIco_div_two_pi_eq_zero,
      zero_add]
  rw [hfl, hm]

theorem exp_add_int_mul_two_pi (θ : ℝ) (k : ℤ) : Circle.exp (θ + (k : ℝ) * (2 * π)) = Circle.exp θ :=
  Circle.exp_eq_exp.2 ⟨k, rfl⟩

end PantsHolonomy
end FourManifoldQuotient
