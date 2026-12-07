import MonopoleEquations.RadialAndCylinderGauges.WeightedDbarHalfBallVanishing
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations WeightedDbarEstimate

theorem dbarUniqueContinuation_of_dbarL2Estimates [Fact DbarIntegralIdentities] : DbarUniqueContinuation := by
  intro E _ _ _ J hJ U O f hU hUc hf hC hO hOne hOU h0
  have hL2 : DbarIntegralIdentities := Fact.out
  set W := {z | ∀ᶠ x in 𝓝 z, f x = 0} with hW
  have hWo : IsOpen W := isOpen_setOfPred_eventually_nhds
  have hOW : O ⊆ W := fun z hz => Filter.eventually_of_mem (hO.mem_nhds hz) h0
  have hcl : closure W ∩ U ⊆ W := by
    rintro z₁ ⟨hz1, hzU⟩
    obtain ⟨C, hCev⟩ := hC z₁ hzU
    obtain ⟨ε₁, hε₁, hb1⟩ := Metric.eventually_nhds_iff_ball.1 hCev
    obtain ⟨ε₂, hε₂, hb2⟩ := Metric.isOpen_iff.1 hU z₁ hzU
    set ρ := min ε₁ ε₂ / 4 with hρ_def
    have hρ : 0 < ρ := by positivity
    obtain ⟨w, hwW, hw1⟩ := Metric.mem_closure_iff.1 hz1 ρ hρ
    obtain ⟨a, ha, hab⟩ := Metric.eventually_nhds_iff_ball.1 hwW
    have hsub : ball w (3 * ρ) ⊆ ball z₁ (min ε₁ ε₂) :=
      ball_subset_ball' (by rw [dist_comm]; linarith)
    have hs := eq_zero_on_half_ball_of_eq_zero_near_center hL2 hJ f w (a := a) (R := 5 * ρ / 2) (R' := 3 * ρ) ha (by positivity) (by linarith)
      (hf.mono (hsub.trans ((ball_subset_ball (min_le_right _ _)).trans hb2)))
      (fun z hz => hb1 z (ball_subset_ball (min_le_left _ _) (hsub hz))) hab
    have hn : ball w (5 * ρ / 2 / 2) ∈ 𝓝 z₁ :=
      isOpen_ball.mem_nhds (by rw [mem_ball]; linarith)
    exact Filter.eventually_of_mem hn hs
  obtain ⟨z₀, hz₀⟩ := hOne
  have hUW : U ⊆ W := hUc.subset_of_closure_inter_subset hWo ⟨z₀, hOU hz₀, hOW hz₀⟩
    hcl
  intro z hz
  exact (hUW hz).self_of_nhds

instance instFactDbarUniqueContinuation [Fact DbarIntegralIdentities] : Fact DbarUniqueContinuation := ⟨dbarUniqueContinuation_of_dbarL2Estimates⟩

end MonopoleEquations
