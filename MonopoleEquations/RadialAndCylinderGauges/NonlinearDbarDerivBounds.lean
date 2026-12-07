import MonopoleEquations.RadialAndCylinderGauges.NonlinearDbarData
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace NonlinearDbarRegularity
open PlanarFieldEquations

namespace NonlinearDbarData
variable {ρ' K M β : ℝ} {j : ℕ} (d : NonlinearDbarData ρ' K M β j)

def IteratedFDerivBoundedOnBall (i : ℕ) (C0 r0 : ℝ) : Prop :=
  IteratedFDerivBoundedOn i C0 d.solution (ball d.center r0) ∧ IteratedFDerivBoundedOn i C0 d.dxCoeff (ball d.center r0) ∧ IteratedFDerivBoundedOn i C0 d.dyCoeff (ball d.center r0)

theorem mem_ball_of_lt {r0 : ℝ} (hr0 : r0 < ρ') {z : ℂ} (hz : z ∈ ball d.center r0) : z ∈ ball d.center ρ' :=
  ball_subset_ball hr0.le hz

theorem iteratedFDerivNorm_alongGraph_le {i : ℕ} {K' Cc C0 r0 : ℝ} (hCc : CompositionDerivBound i K' Cc) (hij : i + 1 ≤ j) (hK : K ≤ K')
    (hCK : C0 ≤ K') (hr0 : r0 < ρ') (hIH : d.IteratedFDerivBoundedOnBall i C0 r0) {z : ℂ} (hz : z ∈ ball d.center r0) :
    (∀ k ≤ i, iteratedFDerivNorm k d.alongGraph z ≤ Cc) ∧ iteratedFDerivNorm (i + 1) d.alongGraph z ≤ Cc * (1 + iteratedFDerivNorm (i + 1) d.solution z) :=
  iteratedFDerivNorm_comp_graph_le hCc d.potentialIntegrand d.solution _ z isOpen_ball (d.mem_ball_of_lt hr0 hz) d.contDiffOn_solution d.contDiffOn_G d.iteratedFDerivBoundedOn_G (d.norm_le_and_coeff_eq z (d.mem_ball_of_lt hr0 hz)).1 hij hK
    (fun k hk => (hIH.1 k hk z hz).trans hCK)

theorem iteratedFDerivNorm_inhomogeneousTerm_le {i : ℕ} {K' Cc C0 r0 : ℝ} (hCc : CompositionDerivBound i K' Cc) (hij : i + 1 ≤ j) (hK : K ≤ K')
    (hCK : C0 ≤ K') (hr0 : r0 < ρ') (hIH : d.IteratedFDerivBoundedOnBall i C0 r0) {z : ℂ} (hz : z ∈ ball d.center r0) :
    (∀ k ≤ i, iteratedFDerivNorm k (fun x => d.inhomogeneousTerm (x, d.solution x)) z ≤ Cc) ∧
      iteratedFDerivNorm (i + 1) (fun x => d.inhomogeneousTerm (x, d.solution x)) z ≤ Cc * (1 + iteratedFDerivNorm (i + 1) d.solution z) :=
  iteratedFDerivNorm_comp_graph_le hCc d.inhomogeneousTerm d.solution _ z isOpen_ball (d.mem_ball_of_lt hr0 hz) d.contDiffOn_solution d.contDiffOn_H d.iteratedFDerivBoundedOn_H (d.norm_le_and_coeff_eq z (d.mem_ball_of_lt hr0 hz)).1 hij hK
    (fun k hk => (hIH.1 k hk z hz).trans hCK)

theorem iteratedFDerivNorm_radialIntegral_le (hR : RadialIntegralBounds) {i : ℕ} {K' Cc C0 r0 : ℝ} (hCc : CompositionDerivBound i K' Cc) (hij : i + 1 ≤ j)
    (hK : K ≤ K') (hCK : C0 ≤ K') (hr0 : r0 < ρ') (hIH : d.IteratedFDerivBoundedOnBall i C0 r0) :
    ∀ k ≤ i, ∀ z ∈ ball d.center r0, iteratedFDerivNorm k d.radialPrimitive z ≤ Cc := by
  intro k hk
  exact ((hR d.coefficientSpace d.center ρ' d.alongGraph d.contDiffOn_alongGraph).2 k r0 Cc hr0).1
    (fun z hz => (d.iteratedFDerivNorm_alongGraph_le hCc hij hK hCK hr0 hIH hz).1 k hk)

theorem iteratedFDerivNorm_dxCoeff_le (hR : RadialIntegralBounds) {n : ℕ} {S : ℝ} (hS : 0 ≤ S) {z : ℂ} (hz : z ∈ ball d.center ρ')
    (hRb : ∀ k < n, iteratedFDerivNorm k d.radialPrimitive z ≤ S) :
    iteratedFDerivNorm n d.dxCoeff z ≤ max ρ' 1 * 2 ^ n * (iteratedFDerivNorm n d.radialPrimitive z + S) := by
  rw [iteratedFDerivNorm_congr_of_eqOn isOpen_ball d.dxCoeff_eqOn_neg_im_smul_radialIntegral n hz]
  exact iteratedFDerivNorm_smul_le isOpen_ball (contDiff_neg_im_sub d.center).contDiffOn (d.contDiffOn_radialIntegral hR) hz n
    ((zero_le_one).trans (le_max_right _ _)) hS (iteratedFDerivNorm_neg_im_sub_le d.center z ρ' hz) hRb

theorem iteratedFDerivNorm_dyCoeff_le (hR : RadialIntegralBounds) {n : ℕ} {S : ℝ} (hS : 0 ≤ S) {z : ℂ} (hz : z ∈ ball d.center ρ')
    (hRb : ∀ k < n, iteratedFDerivNorm k d.radialPrimitive z ≤ S) :
    iteratedFDerivNorm n d.dyCoeff z ≤ max ρ' 1 * 2 ^ n * (iteratedFDerivNorm n d.radialPrimitive z + S) := by
  rw [iteratedFDerivNorm_congr_of_eqOn isOpen_ball d.dyCoeff_eqOn_re_smul_radialIntegral n hz]
  exact iteratedFDerivNorm_smul_le isOpen_ball (contDiff_re_sub d.center).contDiffOn (d.contDiffOn_radialIntegral hR) hz n
    ((zero_le_one).trans (le_max_right _ _)) hS (iteratedFDerivNorm_re_sub_le d.center z ρ' hz) hRb

theorem iteratedFDerivNorm_dbar_solution_le (hR : RadialIntegralBounds) (n : ℕ) {z : ℂ} (hz : z ∈ ball d.center ρ') {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ k, (k < n ∨ k = 0) → iteratedFDerivNorm k d.dxCoeff z ≤ S ∧ iteratedFDerivNorm k d.dyCoeff z ≤ S ∧ iteratedFDerivNorm k d.solution z ≤ S) :
    iteratedFDerivNorm n (dbar d.complexStructure d.solution) z ≤ β * 2 ^ n * (S * iteratedFDerivNorm n d.dxCoeff z + S * iteratedFDerivNorm n d.solution z + S ^ 2) +
      β * 2 ^ n * (S * iteratedFDerivNorm n d.dyCoeff z + S * iteratedFDerivNorm n d.solution z + S ^ 2) + iteratedFDerivNorm n (fun x => d.inhomogeneousTerm (x, d.solution x)) z := by
  have s1 : ContDiffOn ℝ ∞ (fun y => d.reCoupling (d.dxCoeff y) (d.solution y)) (ball d.center ρ') :=
    (d.reCoupling.contDiff.comp_contDiffOn (d.contDiffOn_dxCoeff hR)).clm_apply d.contDiffOn_solution
  have s2 : ContDiffOn ℝ ∞ (fun y => d.imCoupling (d.dyCoeff y) (d.solution y)) (ball d.center ρ') :=
    (d.imCoupling.contDiff.comp_contDiffOn (d.contDiffOn_dyCoeff hR)).clm_apply d.contDiffOn_solution
  rw [iteratedFDerivNorm_congr_of_eqOn isOpen_ball d.dbar_solution_eqOn n hz]
  refine (iteratedFDerivNorm_add_le isOpen_ball (s1.add s2) d.contDiffOn_inhomogeneousTerm_comp_solution n hz).trans (add_le_add ?_ le_rfl)
  refine (iteratedFDerivNorm_add_le isOpen_ball s1 s2 n hz).trans (add_le_add ?_ ?_)
  · exact iteratedFDerivNorm_bilinear_le d.reCoupling isOpen_ball (d.contDiffOn_dxCoeff hR) d.contDiffOn_solution hz n d.norm_dxCoupling_le hS
      (fun k hk => ⟨(h k hk).1, (h k hk).2.2⟩)
  · exact iteratedFDerivNorm_bilinear_le d.imCoupling isOpen_ball (d.contDiffOn_dyCoeff hR) d.contDiffOn_solution hz n d.norm_dyCoupling_le hS
      (fun k hk => ⟨(h k hk).2.1, (h k hk).2.2⟩)

end NonlinearDbarData
end NonlinearDbarRegularity
end MonopoleEquations
