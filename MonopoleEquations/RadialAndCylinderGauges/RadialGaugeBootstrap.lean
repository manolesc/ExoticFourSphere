import MonopoleEquations.RadialAndCylinderGauges.DbarIteratedDerivativeFourthPowerBound
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace NonlinearDbarRegularity
open PlanarFieldEquations

theorem iteratedFDerivBoundedOnBall_zero (hR : RadialIntegralBounds) {ρ' K M β : ℝ} {j : ℕ} {r : ℝ} (hr : r < ρ') :
    ∀ d : NonlinearDbarData ρ' K M β j, d.IteratedFDerivBoundedOnBall 0 (max (max M (max ρ' 1 * K)) 0) r := by
  intro d
  have hRb : ∀ z ∈ ball d.center r, iteratedFDerivNorm 0 d.radialPrimitive z ≤ K := by
    refine ((hR d.coefficientSpace d.center ρ' d.alongGraph d.contDiffOn_alongGraph).2 0 r K hr).1 (fun x hx => ?_)
    have hx' : x ∈ ball d.center ρ' := ball_subset_ball hr.le hx
    have h := d.iteratedFDerivBoundedOn_G 0 (Nat.zero_le _) (x, d.solution x) ⟨hx', by simpa using (d.norm_le_and_coeff_eq x hx').1⟩
    rw [norm_iteratedFDeriv_zero] at h
    rw [iteratedFDerivNorm, norm_iteratedFDeriv_zero]
    exact h
  refine ⟨fun k hk x hx => ?_, fun k hk x hx => ?_, fun k hk x hx => ?_⟩ <;>
    obtain rfl : k = 0 := by omega
  all_goals have hx' : x ∈ ball d.center ρ' := ball_subset_ball hr.le hx
  · rw [norm_iteratedFDeriv_zero]
    exact ((d.norm_le_and_coeff_eq x hx').1.trans (le_max_left _ _)).trans (le_max_left _ _)
  · have h := d.iteratedFDerivNorm_dxCoeff_le hR le_rfl hx' (n := 0) (fun k hk => absurd hk (Nat.not_lt_zero _))
    refine h.trans ?_
    have hK := hRb x hx
    have hP : 0 ≤ max ρ' 1 := (zero_le_one).trans (le_max_right _ _)
    simp only [pow_zero, mul_one, add_zero]
    exact ((mul_le_mul_of_nonneg_left hK hP).trans (le_max_right _ _)).trans (le_max_left _ _)
  · have h := d.iteratedFDerivNorm_dyCoeff_le hR le_rfl hx' (n := 0) (fun k hk => absurd hk (Nat.not_lt_zero _))
    refine h.trans ?_
    have hK := hRb x hx
    have hP : 0 ≤ max ρ' 1 := (zero_le_one).trans (le_max_right _ _)
    simp only [pow_zero, mul_one, add_zero]
    exact ((mul_le_mul_of_nonneg_left hK hP).trans (le_max_right _ _)).trans (le_max_left _ _)

theorem exists_iteratedFDerivBoundedOnBall (hD : DbarInteriorEstimates) (hC : CompositionDerivBounds) (hR : RadialIntegralBounds) {ρ' K M β : ℝ} {j : ℕ} :
    ∀ i ≤ j, ∀ r, 0 < r → r < ρ' → ∃ C, 0 ≤ C ∧ ∀ d : NonlinearDbarData ρ' K M β j, d.IteratedFDerivBoundedOnBall i C r := by
  intro i
  induction i with
  | zero => intro _ r _ hr; exact ⟨_, le_max_right _ _, iteratedFDerivBoundedOnBall_zero hR hr⟩
  | succ i ih =>
    intro hij r hr hrρ
    obtain ⟨C0, hC0, hIH⟩ := ih (by omega) ((r + ρ') / 2) (by linarith) (by linarith)
    obtain ⟨C1, hC1⟩ := exists_bound_iteratedFDerivNorm_succ hD hC hR hij hr (by linarith : r < (r + ρ') / 2)
      (by linarith : (r + ρ') / 2 < ρ') hC0 hIH
    refine ⟨max C0 C1, hC0.trans (le_max_left _ _), fun d => ?_⟩
    have hsub : ball d.center r ⊆ ball d.center ((r + ρ') / 2) := ball_subset_ball (by linarith)
    refine ⟨fun k hk x hx => ?_, fun k hk x hx => ?_, fun k hk x hx => ?_⟩
    · rcases Nat.lt_or_ge k (i + 1) with h | h
      · exact ((hIH d).1 k (by omega) x (hsub hx)).trans (le_max_left _ _)
      · obtain rfl : k = i + 1 := by omega
        exact ((hC1 d x hx).1).trans (le_max_right _ _)
    · rcases Nat.lt_or_ge k (i + 1) with h | h
      · exact ((hIH d).2.1 k (by omega) x (hsub hx)).trans (le_max_left _ _)
      · obtain rfl : k = i + 1 := by omega
        exact ((hC1 d x hx).2.1).trans (le_max_right _ _)
    · rcases Nat.lt_or_ge k (i + 1) with h | h
      · exact ((hIH d).2.2 k (by omega) x (hsub hx)).trans (le_max_left _ _)
      · obtain rfl : k = i + 1 := by omega
        exact ((hC1 d x hx).2.2).trans (le_max_right _ _)

end NonlinearDbarRegularity

open NonlinearDbarRegularity in
theorem radialGaugeBootstrap_holds [Fact DbarInteriorEstimates] [Fact CompositionDerivBounds] [Fact RadialIntegralBounds] : RadialGaugeBootstrap := by
  intro j ρ ρ' K M β hρ hρρ'
  obtain ⟨C, -, hC⟩ := exists_iteratedFDerivBoundedOnBall (Fact.out : DbarInteriorEstimates) (Fact.out : CompositionDerivBounds) (Fact.out : RadialIntegralBounds)
    (ρ' := ρ') (K := K) (M := M) (β := β) j le_rfl ρ hρ hρρ'
  refine ⟨C, ?_⟩
  intro E _ _ _ J hJ A _ _ _ B₁ B₂ G H z₀ f a b hB1 hB2 hf hG hH hGK hHK hEq
  exact hC ⟨E, A, J, hJ, B₁, B₂, G, H, z₀, f, a, b, hB1, hB2, hf, hG, hH, hGK, hHK, hEq⟩

instance instFactRadialGaugeBootstrap [Fact DbarInteriorEstimates] [Fact CompositionDerivBounds] [Fact RadialIntegralBounds] :
    Fact RadialGaugeBootstrap := ⟨radialGaugeBootstrap_holds⟩

end MonopoleEquations
