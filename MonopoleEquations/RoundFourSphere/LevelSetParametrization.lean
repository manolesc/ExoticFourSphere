import MonopoleEquations.RoundFourSphere.ClutchedBundleStatements
import MonopoleEquations.BubbleTreeModels.LevelSetProjectionEstimate
open scoped Topology NNReal
open Metric Filter Set
noncomputable section
namespace MonopoleEquations

open LevelSetProjectionEstimate in
theorem boundedDilationParametrizationOfLevelSet : BoundedDilationParametrizationOfLevelSet := by
  intro d E _ _ _ E' _ _ _ F L x₀ hF hcl hfin hd N₀ hN₀
  have hcl' : IsClosed (LinearMap.range L.toLinearMap : Set E') := hcl
  haveI : FiniteDimensional ℝ (LinearMap.ker L.toLinearMap) := hfin
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (LinearMap.ker L.toLinearMap)
  obtain ⟨C, C0, hC⟩ := exists_norm_le_norm_proj_add_mul_norm_apply L hcl' P hP
  obtain ⟨U₁, hU₁, hest⟩ := exists_mem_nhds_norm_sub_le_of_apply_eq F L x₀ hF P C C0 hC
  let U := U₁ ∩ N₀ ∩ ball x₀ 1
  have hU : U ∈ 𝓝 x₀ := inter_mem (inter_mem hU₁ hN₀) (ball_mem_nhds _ one_pos)
  let b := Module.finBasis ℝ (LinearMap.ker L.toLinearMap)
  let v : Fin (Module.finrank ℝ (LinearMap.ker L.toLinearMap)) → StandardInnerSpace d :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis ∘ Fin.castLE hd
  have hv : LinearIndependent ℝ v :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent.comp _ (Fin.castLE_injective hd)
  let j : LinearMap.ker L.toLinearMap →ₗ[ℝ] StandardInnerSpace d :=
    (Finsupp.linearCombination ℝ v).comp b.repr.toLinearMap
  have hv' : Function.Injective (Finsupp.linearCombination ℝ v) := hv
  have hj : Function.Injective j := fun p q h => b.repr.injective (hv' h)
  obtain ⟨K', K'0, hK'⟩ := j.injective_iff_antilipschitz.mp hj
  let S : Set E := {x ∈ U | F x = F x₀}
  let gL : E →L[ℝ] StandardInnerSpace d := (LinearMap.toContinuousLinearMap j) ∘L P
  let g : E → StandardInnerSpace d := fun x => j (P x)
  have hgL : ∀ x, gL x = g x := fun _ => rfl
  refine ⟨U, hU, g '' S, Function.invFunOn g S, 2 * K', fun x hx => hx.1.2, ?_, ?_, ?_⟩
  · have h1 : g '' S ⊆ gL '' ball x₀ 1 := by
      rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx.1.2, hgL x⟩
    exact (gL.lipschitz.isBounded_image isBounded_ball).subset h1
  · refine LipschitzOnWith.of_dist_le_mul fun a ha b' hb => ?_
    obtain ⟨ha1, ha2⟩ := Function.invFunOn_pos ha
    obtain ⟨hb1, hb2⟩ := Function.invFunOn_pos hb
    set p := Function.invFunOn g S a
    set q := Function.invFunOn g S b'
    have e1 := hest p ha1.1.1.1 q hb1.1.1.1 (ha1.2.trans hb1.2.symm)
    have e2 := hK'.le_mul_dist (P p) (P q)
    rw [dist_eq_norm] at e2 ⊢
    have : dist (j (P p)) (j (P q)) = dist a b' := by rw [← ha2, ← hb2]
    push_cast
    calc ‖p - q‖ ≤ 2 * ‖P p - P q‖ := e1
      _ ≤ 2 * (K' * dist (j (P p)) (j (P q))) := by gcongr
      _ = 2 * K' * dist a b' := by rw [this]; ring
  · ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (Function.invFunOn_pos ha).1
    · intro hx
      refine ⟨g x, ⟨x, hx, rfl⟩, ?_⟩
      obtain ⟨h1, h2⟩ := Function.invFunOn_pos (⟨x, hx, rfl⟩ : ∃ y ∈ S, g y = g x)
      have hPe : P (Function.invFunOn g S (g x)) = P x := hj h2
      have := hest _ h1.1.1.1 x hx.1.1.1 (h1.2.trans hx.2.symm)
      rw [hPe, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

end MonopoleEquations
