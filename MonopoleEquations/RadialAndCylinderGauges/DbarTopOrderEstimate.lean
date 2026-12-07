import MonopoleEquations.RadialAndCylinderGauges.DbarIteratedDerivativeSquareIntegralBounds
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace NonlinearDbarRegularity
open PlanarFieldEquations

def topOrderEstimateConst (ρ' β C0 Cc : ℝ) (i : ℕ) : ℝ :=
  2 * β * 2 ^ (i + 1) * (C0 * (max ρ' 1 * 2 ^ (i + 1)) * (1 + Cc) + C0 + C0 ^ 2) + Cc

namespace NonlinearDbarData
variable {ρ' K M β : ℝ} {j : ℕ} (d : NonlinearDbarData ρ' K M β j)

theorem integral_norm_iteratedPartialDeriv_pow_le {i : ℕ} {r' : ℝ} (hr' : r' < ρ') (τ : Fin (i + 1) → Bool) (p : ℕ) :
    ∫ z in ball d.center r', ‖iteratedPartialDeriv (i + 1) (fun k => complexBasisVec (τ k)) d.solution z‖ ^ p ≤
      ∫ z in ball d.center r', iteratedFDerivNorm (i + 1) d.solution z ^ p := by
  have hg : ContDiffOn ℝ ∞ (iteratedPartialDeriv (i + 1) (fun k => complexBasisVec (τ k)) d.solution) (ball d.center ρ') :=
    contDiffOn_iteratedPartialDeriv isOpen_ball d.contDiffOn_solution _ _
  refine setIntegral_mono_on (integrableOn_ball_of_continuousOn_ball_of_lt hr' (hg.continuousOn.norm.pow p))
    (integrableOn_ball_of_continuousOn_ball_of_lt hr' ((continuousOn_iteratedFDerivNorm isOpen_ball d.contDiffOn_solution (i + 1)).pow p)) measurableSet_ball (fun z hz => ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_iteratedPartialDeriv_le_iteratedFDerivNorm isOpen_ball d.contDiffOn_solution _ τ (ball_subset_ball hr'.le hz)) p

theorem integral_norm_dbar_iteratedPartialDeriv_pow_le (hR : RadialIntegralBounds) {i : ℕ} {K' Cc C0 r0 r' : ℝ} (hCc : CompositionDerivBound i K' Cc) (hij : i + 1 ≤ j)
    (hK : K ≤ K') (hCK : C0 ≤ K') (hr0 : r0 < ρ') (hC0 : 0 ≤ C0) (hCc0 : 0 ≤ Cc)
    (hIH : d.IteratedFDerivBoundedOnBall i C0 r0) (h0 : r' < r0) (τ : Fin (i + 1) → Bool) (p : ℕ) (hp : p = 2 ∨ p = 4) :
    ∫ z in ball d.center r', ‖dbar d.complexStructure (iteratedPartialDeriv (i + 1) (fun k => complexBasisVec (τ k)) d.solution) z‖ ^ p ≤
      3 ^ (p - 1) * topOrderEstimateConst ρ' β C0 Cc i ^ p * discArea r' +
      3 ^ (p - 1) * topOrderEstimateConst ρ' β C0 Cc i ^ p * (∫ z in ball d.center r', iteratedFDerivNorm (i + 1) d.solution z ^ p) +
      3 ^ (p - 1) * topOrderEstimateConst ρ' β C0 Cc i ^ p * (∫ z in ball d.center r', iteratedFDerivNorm (i + 1) d.radialPrimitive z ^ p) := by
  have hr' : r' < ρ' := h0.trans hr0
  have hg : ContDiffOn ℝ ∞ (iteratedPartialDeriv (i + 1) (fun k => complexBasisVec (τ k)) d.solution) (ball d.center ρ') :=
    contDiffOn_iteratedPartialDeriv isOpen_ball d.contDiffOn_solution _ _
  have hgdb := contDiffOn_dbar isOpen_ball d.complexStructure hg
  refine setIntegral_ball_le_of_le_add_mul (integrableOn_ball_of_continuousOn_ball_of_lt hr' (hgdb.continuousOn.norm.pow p))
    (integrableOn_ball_of_continuousOn_ball_of_lt hr' ((continuousOn_iteratedFDerivNorm isOpen_ball d.contDiffOn_solution (i + 1)).pow p))
    (integrableOn_ball_of_continuousOn_ball_of_lt hr' ((continuousOn_iteratedFDerivNorm isOpen_ball (d.contDiffOn_radialIntegral hR) (i + 1)).pow p)) (fun z hz => ?_)
  have hz0 : z ∈ ball d.center r0 := ball_subset_ball h0.le hz
  have h1 := ((d.iteratedFDerivNorm_succ_pointwise_bounds hR hCc hij hK hCK hr0 hC0 hCc0 hIH hz0).2.2.2 τ).2
  set Q := topOrderEstimateConst ρ' β C0 Cc i with hQ
  have h2 : ‖dbar d.complexStructure (iteratedPartialDeriv (i + 1) (fun k => complexBasisVec (τ k)) d.solution) z‖ ≤
      Q + Q * iteratedFDerivNorm (i + 1) d.solution z + Q * iteratedFDerivNorm (i + 1) d.radialPrimitive z := by
    rw [hQ, topOrderEstimateConst]; linarith
  have hn := norm_nonneg (dbar d.complexStructure (iteratedPartialDeriv (i + 1) (fun k => complexBasisVec (τ k)) d.solution) z)
  rcases hp with rfl | rfl
  · have := sq_le_three_mul_sum_sq_of_le_add_add hn h2
    simp only [mul_pow] at this
    norm_num; nlinarith
  · have := pow_four_le_mul_sum_pow_four_of_le_add_add hn h2
    simp only [mul_pow] at this
    norm_num; nlinarith

end NonlinearDbarData
end NonlinearDbarRegularity
end MonopoleEquations
