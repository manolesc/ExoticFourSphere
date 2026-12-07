import Mathlib
import MonopoleEquations.BubbleTreeModels.EquivariantMultisection
open scoped Topology NNReal
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LevelSetProjectionEstimate

variable {E E' K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup K] [NormedSpace ℝ K]

theorem exists_norm_le_norm_proj_add_mul_norm_apply (L : E →L[ℝ] E') (hcl : IsClosed (LinearMap.range L.toLinearMap : Set E'))
    (P : E →L[ℝ] LinearMap.ker L.toLinearMap)
    (hP : ∀ k : LinearMap.ker L.toLinearMap, P k = k) :
    ∃ C > 0, ∀ x : E, ‖x‖ ≤ ‖P x‖ + C * ‖L x‖ := by
  have : CompleteSpace (LinearMap.range L.toLinearMap) := hcl.completeSpace_coe
  let L' : E →L[ℝ] LinearMap.range L.toLinearMap :=
    L.codRestrict (LinearMap.range L.toLinearMap) (fun x => LinearMap.mem_range_self _ x)
  have hs : Function.Surjective L' := by
    rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩
  obtain ⟨C, C0, hC⟩ := L'.exists_preimage_norm_le hs
  refine ⟨(‖P‖ + 1) * C, by positivity, fun x => ?_⟩
  obtain ⟨x', hx', hn⟩ := hC (L' x)
  have hLx : L x' = L x := congrArg Subtype.val hx'
  have hk : x - x' ∈ LinearMap.ker L.toLinearMap := by
    rw [LinearMap.mem_ker]
    change L (x - x') = 0
    rw [map_sub, hLx, sub_self]
  have h1 : P (x - x') = ⟨x - x', hk⟩ := hP ⟨x - x', hk⟩
  have hnorm : ‖x - x'‖ = ‖P (x - x')‖ := by rw [h1]; rfl
  have hL : ‖L' x‖ = ‖L x‖ := rfl
  have hPx' : ‖P x'‖ ≤ ‖P‖ * ‖x'‖ := P.le_opNorm _
  have hPn : 0 ≤ ‖P‖ := norm_nonneg _
  calc ‖x‖ = ‖(x - x') + x'‖ := by simp
    _ ≤ ‖x - x'‖ + ‖x'‖ := norm_add_le _ _
    _ = ‖P x - P x'‖ + ‖x'‖ := by rw [hnorm, map_sub]
    _ ≤ ‖P x‖ + ‖P x'‖ + ‖x'‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖P x‖ + (‖P‖ + 1) * (C * ‖L x‖) := by
        rw [← hL]; nlinarith
    _ = ‖P x‖ + (‖P‖ + 1) * C * ‖L x‖ := by ring

theorem exists_mem_nhds_norm_sub_le_of_apply_eq (F : E → E') (L : E →L[ℝ] E') (x₀ : E) (hF : HasStrictFDerivAt F L x₀)
    (P : E →L[ℝ] K) (C : ℝ) (C0 : 0 < C) (hC : ∀ x, ‖x‖ ≤ ‖P x‖ + C * ‖L x‖) :
    ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ y ∈ U, F x = F y → ‖x - y‖ ≤ 2 * ‖P x - P y‖ := by
  let c : ℝ≥0 := ⟨1 / (2 * C), by positivity⟩
  have hc : (0 : ℝ≥0) < c := by
    change (0 : ℝ) < 1 / (2 * C); positivity
  obtain ⟨s, hs, hA⟩ := hF.approximates_deriv_on_nhds (Or.inr hc)
  refine ⟨s, hs, fun x hx y hy hxy => ?_⟩
  have h1 := hA x hx y hy
  rw [hxy, sub_self, zero_sub, norm_neg] at h1
  have h2 := hC (x - y)
  rw [map_sub] at h2
  have hcC : C * (c : ℝ) = 1 / 2 := by
    change C * (1 / (2 * C)) = 1 / 2; field_simp
  have h3 : C * ‖L (x - y)‖ ≤ 1 / 2 * ‖x - y‖ := by
    rw [← hcC, mul_assoc]; gcongr
  linarith

end LevelSetProjectionEstimate

end MonopoleEquations
