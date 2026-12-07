import MonopoleEquations.RadialAndCylinderGauges.DbarInteriorEstimate
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace NonlinearDbarRegularity
open PlanarFieldEquations

namespace NonlinearDbarData
variable {ρ' K M β : ℝ} {j : ℕ} (d : NonlinearDbarData ρ' K M β j)

theorem integral_sq_deriv_iteratedPartialDeriv_le (hR : RadialIntegralBounds) {i : ℕ} {K' Cc C0 r0 r1 Cd1 : ℝ} (hCc : CompositionDerivBound i K' Cc) (hij : i + 1 ≤ j)
    (hK : K ≤ K') (hCK : C0 ≤ K') (hr0 : r0 < ρ') (hC0 : 0 ≤ C0) (hIH : d.IteratedFDerivBoundedOnBall i C0 r0)
    (hCd1 : DbarInteriorEstimate r1 r0 Cd1) (τ : Fin i → Bool) :
    ∫ z in ball d.center r1, iteratedFDerivNorm 1 (iteratedPartialDeriv i (fun k => complexBasisVec (τ k)) d.solution) z ^ 2 ≤
      max Cd1 0 * ((C0 ^ 2 + (2 * (β * 2 ^ i * (3 * C0 ^ 2)) + Cc) ^ 2) * discArea r0) := by
  have hg : ContDiffOn ℝ ∞ (iteratedPartialDeriv i (fun k => complexBasisVec (τ k)) d.solution) (ball d.center ρ') := contDiffOn_iteratedPartialDeriv isOpen_ball d.contDiffOn_solution i _
  have hgdb := contDiffOn_dbar isOpen_ball d.complexStructure hg
  have hV := discArea_nonneg r0
  have hD2 : 0 ≤ (2 * (β * 2 ^ i * (3 * C0 ^ 2)) + Cc) ^ 2 := sq_nonneg _
  refine (integral_sq_deriv_and_pow_four_le hCd1 d.complexStructure d.isOrthogonalComplexStructure_complexStructure d.center _ (hg.mono (ball_subset_ball hr0.le)) (by positivity)
    (integrableOn_ball_of_continuousOn_ball_of_lt hr0 (hg.continuousOn.norm.pow 2)) ?_ (integrableOn_ball_of_continuousOn_ball_of_lt hr0 (hgdb.continuousOn.norm.pow 2)) ?_).1
  · refine (setIntegral_ball_le_mul_discArea (integrableOn_ball_of_continuousOn_ball_of_lt hr0 (hg.continuousOn.norm.pow 2)) (c := C0 ^ 2) (fun z hz => ?_)).trans ?_
    · exact pow_le_pow_left₀ (norm_nonneg _) (d.norm_iteratedPartialDeriv_and_dbar_le hR hCc hij hK hCK hr0 hC0 hIH hz τ).1 2
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD2) hV
  · refine (setIntegral_ball_le_mul_discArea (integrableOn_ball_of_continuousOn_ball_of_lt hr0 (hgdb.continuousOn.norm.pow 2))
      (c := (2 * (β * 2 ^ i * (3 * C0 ^ 2)) + Cc) ^ 2) (fun z hz => ?_)).trans ?_
    · exact pow_le_pow_left₀ (norm_nonneg _) (d.norm_iteratedPartialDeriv_and_dbar_le hR hCc hij hK hCK hr0 hC0 hIH hz τ).2 2
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) hV

theorem integral_sq_iteratedFDerivNorm_succ_le {i : ℕ} {r1 X : ℝ} (hr1 : r1 < ρ')
    (hA : ∀ τ : Fin i → Bool, ∫ z in ball d.center r1, iteratedFDerivNorm 1 (iteratedPartialDeriv i (fun k => complexBasisVec (τ k)) d.solution) z ^ 2 ≤ X) :
    ∫ z in ball d.center r1, iteratedFDerivNorm (i + 1) d.solution z ^ 2 ≤ 2 ^ (i + 1) * (2 ^ (i + 1) * X) := by
  have h := setIntegral_ball_le_of_le_mul_sum (ι := Fin (i + 1) → Bool) (φ := fun z => iteratedFDerivNorm (i + 1) d.solution z ^ 2)
    (g := fun τ z => iteratedFDerivNorm 1 (iteratedPartialDeriv i (fun k => complexBasisVec (Fin.tail τ k)) d.solution) z ^ 2) (c := 2 ^ (i + 1)) (B := X)
    (integrableOn_ball_of_continuousOn_ball_of_lt hr1 ((continuousOn_iteratedFDerivNorm isOpen_ball d.contDiffOn_solution _).pow 2))
    (fun τ => integrableOn_ball_of_continuousOn_ball_of_lt hr1 ((continuousOn_iteratedFDerivNorm isOpen_ball (contDiffOn_iteratedPartialDeriv isOpen_ball d.contDiffOn_solution i _) 1).pow 2))
    (by positivity) ?_ (fun τ => hA (Fin.tail τ))
  · rwa [card_fun_fin_bool] at h
  intro z hz
  have hz' : z ∈ ball d.center ρ' := ball_subset_ball hr1.le hz
  have h1 := iteratedFDerivNorm_succ_le_sum_iteratedFDerivNorm_one isOpen_ball d.contDiffOn_solution i hz'
  have h2 := sq_sum_le_card_mul_sum_sq_univ (fun τ : Fin (i + 1) → Bool => iteratedFDerivNorm 1 (iteratedPartialDeriv i (fun k => complexBasisVec (Fin.tail τ k)) d.solution) z)
  rw [card_fun_fin_bool] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

theorem integral_pow_iteratedFDerivNorm_radialIntegral_le (hR : RadialIntegralBounds) {i : ℕ} {K' Cc C0 r0 r1 : ℝ} (hCc : CompositionDerivBound i K' Cc) (hij : i + 1 ≤ j)
    (hK : K ≤ K') (hCK : C0 ≤ K') (hr0 : r0 < ρ') (hC0 : 0 ≤ C0) (hCc0 : 0 ≤ Cc)
    (hIH : d.IteratedFDerivBoundedOnBall i C0 r0) (h01 : r1 < r0) (p : ℕ) (hp : p = 2 ∨ p = 4) :
    ∫ z in ball d.center r1, iteratedFDerivNorm (i + 1) d.radialPrimitive z ^ p ≤
      3 ^ (p - 1) * Cc ^ p * discArea r1 + 3 ^ (p - 1) * Cc ^ p * ∫ z in ball d.center r1, iteratedFDerivNorm (i + 1) d.solution z ^ p := by
  have hr1 : r1 < ρ' := h01.trans hr0
  have hrad := (hR d.coefficientSpace d.center ρ' d.alongGraph d.contDiffOn_alongGraph).2 (i + 1) r1 0 hr1
  have hR1 : ∫ z in ball d.center r1, iteratedFDerivNorm (i + 1) d.radialPrimitive z ^ p ≤ ∫ z in ball d.center r1, iteratedFDerivNorm (i + 1) d.alongGraph z ^ p := by
    rcases hp with rfl | rfl
    · exact hrad.2.1
    · exact hrad.2.2
  refine hR1.trans ?_
  have hY := integrableOn_ball_of_continuousOn_ball_of_lt hr1 ((continuousOn_iteratedFDerivNorm isOpen_ball d.contDiffOn_solution (i + 1)).pow p)
  have h := setIntegral_ball_le_of_le_add_mul (A := 3 ^ (p - 1) * Cc ^ p) (B := 3 ^ (p - 1) * Cc ^ p) (C := 0)
    (integrableOn_ball_of_continuousOn_ball_of_lt hr1 ((continuousOn_iteratedFDerivNorm isOpen_ball d.contDiffOn_alongGraph (i + 1)).pow p)) hY hY (fun z hz => ?_)
  · simpa using h
  have hz0 : z ∈ ball d.center r0 := ball_subset_ball h01.le hz
  have h1 := (d.iteratedFDerivNorm_succ_pointwise_bounds hR hCc hij hK hCK hr0 hC0 hCc0 hIH hz0).1
  have h2 : iteratedFDerivNorm (i + 1) d.alongGraph z ≤ Cc + Cc * iteratedFDerivNorm (i + 1) d.solution z + 0 := by linarith
  have hn : 0 ≤ iteratedFDerivNorm (i + 1) d.alongGraph z := norm_nonneg _
  rcases hp with rfl | rfl
  · have := sq_le_three_mul_sum_sq_of_le_add_add hn h2
    simp only [mul_pow, zero_pow two_ne_zero, add_zero] at this
    norm_num; nlinarith
  · have := pow_four_le_mul_sum_pow_four_of_le_add_add hn h2
    simp only [mul_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
    norm_num; nlinarith

end NonlinearDbarData
end NonlinearDbarRegularity
end MonopoleEquations
