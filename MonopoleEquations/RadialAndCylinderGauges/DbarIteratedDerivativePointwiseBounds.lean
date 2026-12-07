import MonopoleEquations.RadialAndCylinderGauges.NonlinearDbarDerivBounds
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace NonlinearDbarRegularity
open PlanarFieldEquations

theorem le_mul_one_add_add_of_dbar_bounds {β C0 Cc p Y W Da Db DH T t : ℝ} (hβ : 0 ≤ β) (hC0 : 0 ≤ C0) (hCc : 0 ≤ Cc)
    (hp : 0 ≤ p) (hY : 0 ≤ Y) (hW : 0 ≤ W) (ht : 0 ≤ t) (hDa : Da ≤ p * (W + Cc))
    (hDb : Db ≤ p * (W + Cc)) (hDH : DH ≤ Cc * (1 + Y))
    (hT : T ≤ β * t * (C0 * Da + C0 * Y + C0 ^ 2) + β * t * (C0 * Db + C0 * Y + C0 ^ 2) + DH) :
    T ≤ (2 * β * t * (C0 * p * (1 + Cc) + C0 + C0 ^ 2) + Cc) * (1 + Y + W) := by
  have hbt : 0 ≤ β * t := mul_nonneg hβ ht
  have h1 : β * t * (C0 * Da + C0 * Y + C0 ^ 2) ≤ β * t * (C0 * (p * (W + Cc)) + C0 * Y + C0 ^ 2) := by
    gcongr
  have h2 : β * t * (C0 * Db + C0 * Y + C0 ^ 2) ≤ β * t * (C0 * (p * (W + Cc)) + C0 * Y + C0 ^ 2) := by
    gcongr
  have key : (2 * β * t * (C0 * p * (1 + Cc) + C0 + C0 ^ 2) + Cc) * (1 + Y + W) -
      (2 * (β * t * (C0 * (p * (W + Cc)) + C0 * Y + C0 ^ 2)) + Cc * (1 + Y)) =
      2 * β * t * C0 * p * (1 + Y + Cc * Y + Cc * W) + 2 * β * t * C0 * (1 + W) +
        2 * β * t * C0 ^ 2 * (Y + W) + Cc * W := by ring
  have hpos : 0 ≤ 2 * β * t * C0 * p * (1 + Y + Cc * Y + Cc * W) + 2 * β * t * C0 * (1 + W) +
        2 * β * t * C0 ^ 2 * (Y + W) + Cc * W := by positivity
  linarith

namespace NonlinearDbarData
variable {ρ' K M β : ℝ} {j : ℕ} (d : NonlinearDbarData ρ' K M β j)

theorem bilinearBound_nonneg (d : NonlinearDbarData ρ' K M β j) : 0 ≤ β := (norm_nonneg _).trans d.norm_dxCoupling_le

theorem norm_iteratedPartialDeriv_and_dbar_le (hR : RadialIntegralBounds) {i : ℕ} {K' Cc C0 r0 : ℝ} (hCc : CompositionDerivBound i K' Cc) (hij : i + 1 ≤ j)
    (hK : K ≤ K') (hCK : C0 ≤ K') (hr0 : r0 < ρ') (hC0 : 0 ≤ C0) (hIH : d.IteratedFDerivBoundedOnBall i C0 r0)
    {z : ℂ} (hz : z ∈ ball d.center r0) (τ : Fin i → Bool) :
    ‖iteratedPartialDeriv i (fun k => complexBasisVec (τ k)) d.solution z‖ ≤ C0 ∧
      ‖dbar d.complexStructure (iteratedPartialDeriv i (fun k => complexBasisVec (τ k)) d.solution) z‖ ≤ 2 * (β * 2 ^ i * (3 * C0 ^ 2)) + Cc := by
  have hz' := d.mem_ball_of_lt hr0 hz
  refine ⟨(norm_iteratedPartialDeriv_le_iteratedFDerivNorm isOpen_ball d.contDiffOn_solution i τ hz').trans (hIH.1 i le_rfl z hz), ?_⟩
  rw [eqOn_dbar_iteratedPartialDeriv isOpen_ball d.complexStructure d.contDiffOn_solution i _ hz']
  refine (norm_iteratedPartialDeriv_le_iteratedFDerivNorm isOpen_ball (contDiffOn_dbar isOpen_ball d.complexStructure d.contDiffOn_solution) i τ hz').trans ?_
  have hl : ∀ k, (k < i ∨ k = 0) → iteratedFDerivNorm k d.dxCoeff z ≤ C0 ∧ iteratedFDerivNorm k d.dyCoeff z ≤ C0 ∧ iteratedFDerivNorm k d.solution z ≤ C0 := by
    intro k hk
    have hki : k ≤ i := by omega
    exact ⟨hIH.2.1 k hki z hz, hIH.2.2 k hki z hz, hIH.1 k hki z hz⟩
  refine (d.iteratedFDerivNorm_dbar_solution_le hR i hz' hC0 hl).trans ?_
  have ha := hIH.2.1 i le_rfl z hz
  have hb := hIH.2.2 i le_rfl z hz
  have hf := hIH.1 i le_rfl z hz
  have hH := (d.iteratedFDerivNorm_inhomogeneousTerm_le hCc hij hK hCK hr0 hIH hz).1 i le_rfl
  have hb0 := mul_nonneg d.bilinearBound_nonneg (pow_nonneg (zero_le_two (α := ℝ)) i)
  have e : 2 * (β * 2 ^ i * (3 * C0 ^ 2)) + Cc = β * 2 ^ i * (C0 * C0 + C0 * C0 + C0 ^ 2) +
      β * 2 ^ i * (C0 * C0 + C0 * C0 + C0 ^ 2) + Cc := by ring
  rw [e]
  gcongr

theorem iteratedFDerivNorm_succ_pointwise_bounds (hR : RadialIntegralBounds) {i : ℕ} {K' Cc C0 r0 : ℝ} (hCc : CompositionDerivBound i K' Cc) (hij : i + 1 ≤ j)
    (hK : K ≤ K') (hCK : C0 ≤ K') (hr0 : r0 < ρ') (hC0 : 0 ≤ C0) (hCc0 : 0 ≤ Cc)
    (hIH : d.IteratedFDerivBoundedOnBall i C0 r0) {z : ℂ} (hz : z ∈ ball d.center r0) :
    iteratedFDerivNorm (i + 1) d.alongGraph z ≤ Cc * (1 + iteratedFDerivNorm (i + 1) d.solution z) ∧
    iteratedFDerivNorm (i + 1) d.dxCoeff z ≤ max ρ' 1 * 2 ^ (i + 1) * (iteratedFDerivNorm (i + 1) d.radialPrimitive z + Cc) ∧
    iteratedFDerivNorm (i + 1) d.dyCoeff z ≤ max ρ' 1 * 2 ^ (i + 1) * (iteratedFDerivNorm (i + 1) d.radialPrimitive z + Cc) ∧
    ∀ τ : Fin (i + 1) → Bool, ‖iteratedPartialDeriv (i + 1) (fun k => complexBasisVec (τ k)) d.solution z‖ ≤ iteratedFDerivNorm (i + 1) d.solution z ∧
      ‖dbar d.complexStructure (iteratedPartialDeriv (i + 1) (fun k => complexBasisVec (τ k)) d.solution) z‖ ≤
        (2 * β * 2 ^ (i + 1) * (C0 * (max ρ' 1 * 2 ^ (i + 1)) * (1 + Cc) + C0 + C0 ^ 2) + Cc) *
          (1 + iteratedFDerivNorm (i + 1) d.solution z + iteratedFDerivNorm (i + 1) d.radialPrimitive z) := by
  have hz' := d.mem_ball_of_lt hr0 hz
  have hRl : ∀ k < i + 1, iteratedFDerivNorm k d.radialPrimitive z ≤ Cc :=
    fun k hk => d.iteratedFDerivNorm_radialIntegral_le hR hCc hij hK hCK hr0 hIH k (by omega) z hz
  have ha := d.iteratedFDerivNorm_dxCoeff_le hR hCc0 hz' hRl
  have hb := d.iteratedFDerivNorm_dyCoeff_le hR hCc0 hz' hRl
  refine ⟨(d.iteratedFDerivNorm_alongGraph_le hCc hij hK hCK hr0 hIH hz).2, ha, hb, fun τ => ⟨norm_iteratedPartialDeriv_le_iteratedFDerivNorm isOpen_ball d.contDiffOn_solution _ τ hz', ?_⟩⟩
  rw [eqOn_dbar_iteratedPartialDeriv isOpen_ball d.complexStructure d.contDiffOn_solution _ _ hz']
  refine (norm_iteratedPartialDeriv_le_iteratedFDerivNorm isOpen_ball (contDiffOn_dbar isOpen_ball d.complexStructure d.contDiffOn_solution) _ τ hz').trans ?_
  have hl : ∀ k, (k < i + 1 ∨ k = 0) → iteratedFDerivNorm k d.dxCoeff z ≤ C0 ∧ iteratedFDerivNorm k d.dyCoeff z ≤ C0 ∧ iteratedFDerivNorm k d.solution z ≤ C0 := by
    intro k hk
    have hki : k ≤ i := by omega
    exact ⟨hIH.2.1 k hki z hz, hIH.2.2 k hki z hz, hIH.1 k hki z hz⟩
  exact le_mul_one_add_add_of_dbar_bounds d.bilinearBound_nonneg hC0 hCc0 (by positivity) (norm_nonneg _) (norm_nonneg _) (by positivity) ha hb
    (d.iteratedFDerivNorm_inhomogeneousTerm_le hCc hij hK hCK hr0 hIH hz).2 (d.iteratedFDerivNorm_dbar_solution_le hR (i + 1) hz' hC0 hl)

end NonlinearDbarData
end NonlinearDbarRegularity
end MonopoleEquations
