import MonopoleEquations.BubblingCompactness.ClutchingMapSphereBounds
import MonopoleEquations.BubblingCompactness.RayVelocityBounds
open scoped ContDiff Topology Quaternion
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace RayVelocityDifferenceBounds

theorem mul_le_mul_add_of_nonneg {a dd δ : ℝ} (ha : 0 ≤ a) (hdd : 0 ≤ dd) : a * δ ≤ a * (dd + δ) := by nlinarith
theorem mul_add_mul_le_mul_one_add_mul_add {a e dd δ : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hdd : 0 ≤ dd) (hδ : 0 ≤ δ) :
    a * (dd + e * δ) ≤ a * (1 + e) * (dd + δ) := by
  nlinarith [mul_nonneg ha hδ, mul_nonneg (mul_nonneg ha he) hdd]

theorem sum_le_const_mul_add_of_bounds {P G T dd δ R1 ρ M0 K0 M1 K1 Mg : ℝ} (hdd : 0 ≤ dd) (hδ0 : 0 ≤ δ) (hR10 : 0 ≤ R1)
    (hρ : 0 ≤ ρ) (hM0 : 0 ≤ M0) (hK0 : 0 ≤ K0) (hM1 : 0 ≤ M1) (hK1 : 0 ≤ K1) (hMg : 0 ≤ Mg)
    (hP : P ≤ R1 * δ * M0 + R1 * (K0 * (dd + R1 * δ))) (hG : G ≤ Mg * δ)
    (hT : T ≤ (1 + 2 * ρ) * (R1 * δ) * M1 + (1 + ρ) * (K1 * (dd + R1 * δ))) :
    P + G + T ≤ (R1 * M0 + R1 * K0 * (1 + R1) + (1 + 2 * ρ) * R1 * M1 + (1 + ρ) * K1 * (1 + R1) + Mg + 4) *
      (dd + δ) := by
  have a1 := mul_le_mul_add_of_nonneg (a := R1 * M0) (δ := δ) (by positivity) hdd
  have a2 := mul_add_mul_le_mul_one_add_mul_add (a := R1 * K0) (by positivity) hR10 hdd hδ0
  have a3 := mul_le_mul_add_of_nonneg (a := (1 + 2 * ρ) * R1 * M1) (δ := δ) (by positivity) hdd
  have a4 := mul_add_mul_le_mul_one_add_mul_add (a := (1 + ρ) * K1) (by positivity) hR10 hdd hδ0
  have a5 : Mg * δ ≤ Mg * (dd + δ) := mul_le_mul_add_of_nonneg hMg hdd
  have e1 : R1 * δ * M0 = R1 * M0 * δ := by ring
  have e2 : R1 * (K0 * (dd + R1 * δ)) = R1 * K0 * (dd + R1 * δ) := by ring
  have e3 : (1 + 2 * ρ) * (R1 * δ) * M1 = (1 + 2 * ρ) * R1 * M1 * δ := by ring
  have e4 : (1 + ρ) * (K1 * (dd + R1 * δ)) = (1 + ρ) * K1 * (dd + R1 * δ) := by ring
  have e : (R1 * M0 + R1 * K0 * (1 + R1) + (1 + 2 * ρ) * R1 * M1 + (1 + ρ) * K1 * (1 + R1) + Mg + 4) *
      (dd + δ) = R1 * M0 * (dd + δ) + R1 * K0 * (1 + R1) * (dd + δ) + (1 + 2 * ρ) * R1 * M1 * (dd + δ) +
      (1 + ρ) * K1 * (1 + R1) * (dd + δ) + Mg * (dd + δ) + 4 * (dd + δ) := by ring
  rw [e]
  linarith

theorem le_const_add_four_mul_add_of_le_two {X C dd δ : ℝ} (hX : X ≤ 2) (hC : 0 ≤ C) (hdd : 0 ≤ dd) (hδ : 1 / 2 ≤ δ) :
    X ≤ (C + 4) * (dd + δ) := by
  have := mul_nonneg hC (add_nonneg hdd (by linarith : (0 : ℝ) ≤ δ))
  rw [add_mul]; linarith

end RayVelocityDifferenceBounds
open RayVelocityDifferenceBounds

theorem transportFromInfinityLocallyBounded [Fact OrderedExponentialProperties] [Fact FramingAtInfinityProperties] : TransportFromInfinityLocallyBounded := by
  intro r s d D c g hD hc hL0 hL1 R
  rcases D.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact ⟨0, by simp⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = |R| := ⟨_, rfl⟩
  have hρ : 0 ≤ ρ := hρdef ▸ abs_nonneg R
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = 2 * ρ + 2 := ⟨_, rfl⟩
  have hR10 : 0 ≤ R1 := by linarith
  have hgc : IsClutchingMap g := by
    have := (hc x0 hx0).1.isClutchingMap; rwa [(hc x0 hx0).2] at this
  obtain ⟨M0, K0, hM0, hK0, h0⟩ := exists_norm_le_and_norm_sub_le_on_closedBall hD (fun x hx => (hc x hx).1.contDiff_potential) hL0 (ρ + R1)
  obtain ⟨M1, K1, hM1, hK1, h1⟩ := exists_norm_le_and_norm_sub_le_on_closedBall hD (fun x hx => (hc x hx).1.contDiff_potentialAtInfinity) hL1 1
  obtain ⟨Mg, hMg, hg⟩ := exists_norm_sub_le_mul_on_sphere_of_isClutchingMap hgc ρ hρ
  have hVx := (Fact.out : FramingAtInfinityProperties)
  refine ⟨R1 * M0 + R1 * K0 * (1 + R1) + (1 + 2 * ρ) * R1 * M1 + (1 + ρ) * K1 * (1 + R1) + Mg + 4, ?_⟩
  intro x hx x' hx' Y hY θ hθs θ' hθs'
  have hY' : ‖Y‖ ≤ ρ := by
    rw [mem_closedBall, dist_zero_right] at hY; exact hY.trans (hρdef ▸ le_abs_self R)
  have hθ : ‖θ‖ = 1 := by rwa [mem_sphere, dist_zero_right] at hθs
  have hθ' : ‖θ'‖ = 1 := by rwa [mem_sphere, dist_zero_right] at hθs'
  rw [dist_eq_norm θ θ']
  have hdd : 0 ≤ dist x x' := dist_nonneg
  have hδ0 : 0 ≤ ‖θ - θ'‖ := norm_nonneg _
  have hθ0 : θ ≠ 0 := by intro h; rw [h, norm_zero] at hθ; norm_num at hθ
  have hθ0' : θ' ≠ 0 := by intro h; rw [h, norm_zero] at hθ'; norm_num at hθ'
  have hv := (hVx r s (c x) (hc x hx).1).1 Y θ hθ0
  have hv' := (hVx r s (c x') (hc x' hx').1).1 Y θ' hθ0'
  have hC : 0 ≤ R1 * M0 + R1 * K0 * (1 + R1) + (1 + 2 * ρ) * R1 * M1 + (1 + ρ) * K1 * (1 + R1) + Mg :=
    by positivity
  by_cases hδ : ‖θ - θ'‖ < 1 / 2
  swap
  · have hu := norm_le_one_of_mem_unitary hv.1
    have hu' := norm_le_one_of_mem_unitary hv'.1
    have h2 : ‖(c x).transportFromInfinity Y θ - (c x').transportFromInfinity Y θ'‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    push_neg at hδ
    exact le_const_add_four_mul_add_of_le_two h2 hC hdd hδ
  have hlt : ‖Y‖ < R1 * ‖θ‖ := by rw [hθ]; linarith
  have hlt' : ‖Y‖ < R1 * ‖θ'‖ := by rw [hθ']; linarith
  rw [hv.2.2.2.2 R1 hlt, hv'.2.2.2.2 R1 hlt', (hc x hx).2, (hc x' hx').2]
  have hA0 := (hc x hx).1.contDiff_potential.continuous
  have hA0' := (hc x' hx').1.contDiff_potential.continuous
  have hA1 := (hc x hx).1.contDiff_potentialAtInfinity.continuous
  have hA1' := (hc x' hx').1.contDiff_potentialAtInfinity.continuous
  obtain ⟨-, hPd⟩ := norm_segmentParallelTransport_le_one_and_norm_sub_le (M := M0) (K := K0) (dd := dist x x') hA0 hA0' hY' hθ hθ' hR10
    (fun p hp => (h0 x hx x' hx' p hp p hp).1) (fun p hp p' hp' => (h0 x hx x' hx' p hp p' hp').2) hK0
  obtain ⟨hP', -⟩ := norm_segmentParallelTransport_le_one_and_norm_sub_le (M := M0) (K := K0) (dd := dist x' x') hA0' hA0' hY' hθ' hθ' hR10
    (fun p hp => (h0 x' hx' x' hx' p hp p hp).1) (fun p hp p' hp' => (h0 x' hx' x' hx' p hp p' hp').2) hK0
  obtain ⟨hT, hTd⟩ := norm_parallelTransport_along_ray_sub_le (M := M1) (K := K1) (dd := dist x x') (R := R1) hA1 hA1' hY' hθ hθ'
    (by linarith) (fun p hp => (h1 x hx x' hx' p hp p hp).1)
    (fun p hp p' hp' => (h1 x hx x' hx' p hp p' hp').2) hK1
  have hGd := hg Y (by rw [mem_closedBall, dist_zero_right]; exact hY') θ hθs θ' hθs' hδ
  rw [← hR1] at hGd
  have hne : ∀ w : RealFourSpace, ‖w‖ = 1 → Y + R1 • w ≠ 0 := fun w hw h => by
    have := norm_sub_norm_le (R1 • w) (-Y)
    rw [show R1 • w - -Y = Y + R1 • w by abel, h, norm_zero, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hR10, hw] at this
    linarith
  have hG := norm_le_one_of_mem_unitary (hgc.2 _ (hne θ hθ))
  have hG' := norm_le_one_of_mem_unitary (hgc.2 _ (hne θ' hθ'))
  exact (norm_mul_mul_sub_mul_mul_le hG hT hP' hG').trans
    (sum_le_const_mul_add_of_bounds hdd hδ0 hR10 hρ hM0 hK0 hM1 hK1 hMg hPd hGd hTd)

instance instFactTransportFromInfinityLocallyBounded [Fact OrderedExponentialProperties] [Fact FramingAtInfinityProperties] : Fact TransportFromInfinityLocallyBounded :=
  ⟨transportFromInfinityLocallyBounded⟩

end MonopoleEquations
