import MonopoleEquations.ThinTubeGluing.SeedResidualExpansion
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace CurrentPairingInequality
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {C θ lam : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hl : 1 ≤ lam)
  (ht : ∀ v w : MatterSpace, ‖bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v w‖ ≤ C * ‖v‖ * ‖w‖) (hq : ∀ a : CotangentTensor RankTwoGaugeAlgebra, ‖curvatureQuadraticTerm a‖ ≤ C * ‖a‖ * ‖a‖)
  (hg : ∀ a φ, ‖gammaMulPotential a φ‖ ≤ C * ‖a‖ * ‖φ‖) (hd : ∀ a' a, ‖connectionShiftError a' a‖ ≤ C * ‖a'‖ * ‖a‖)
include hC hθ hl ht hq hg hd

theorem norms_le_weighted_sq_sum (a : CotangentTensor RankTwoGaugeAlgebra) (φ : MatterSpace) :
    ‖a‖ * ‖φ‖ ≤ ‖a‖ ^ 2 + lam ^ 2 * ‖φ‖ ^ 2 ∧ ‖φ‖ ^ 2 ≤ ‖a‖ ^ 2 + lam ^ 2 * ‖φ‖ ^ 2 ∧
      ‖a‖ ^ 2 ≤ ‖a‖ ^ 2 + lam ^ 2 * ‖φ‖ ^ 2 := by
  have h1 : 1 ≤ lam ^ 2 := by nlinarith
  have hp : ‖φ‖ ^ 2 ≤ lam ^ 2 * ‖φ‖ ^ 2 := by nlinarith [sq_nonneg ‖φ‖]
  refine ⟨?_, by nlinarith [sq_nonneg ‖a‖], by nlinarith [sq_nonneg ‖φ‖]⟩
  nlinarith [sq_nonneg (‖a‖ - ‖φ‖), norm_nonneg a, norm_nonneg φ]

theorem residual_bounds_of_difference (a' a : CotangentTensor RankTwoGaugeAlgebra) (φ' φ : MatterSpace) (ΔF : SelfDualTensor RankTwoGaugeAlgebra) (ΔD : MatterSpace) (ha' : ‖a'‖ ≤ θ) (hφ' : ‖φ'‖ ≤ θ)
    (hφ : ‖φ‖ ≤ 2 * θ) (hΔF : ‖ΔF‖ ≤ θ * ‖φ‖) (hΔD : ‖ΔD‖ ≤ θ * ‖φ‖) :
    ‖ΔD - gammaMulPotential a φ - gammaMulPotential a' φ - gammaMulPotential a φ'‖ * ‖a‖ ≤ θ * (7 * C + 1) * (‖a‖ ^ 2 + lam ^ 2 * ‖φ‖ ^ 2) ∧
    ‖lam ^ 2 • ((2 : ℝ) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings φ' φ + bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings φ φ) + ΔF - curvatureQuadraticTerm a - connectionShiftError a' a‖ * ‖φ‖ ≤
      θ * (7 * C + 1) * (‖a‖ ^ 2 + lam ^ 2 * ‖φ‖ ^ 2) := by
  obtain ⟨hX1, hX2, hX3⟩ := norms_le_weighted_sq_sum hC hθ hl ht hq hg hd a φ
  set X := ‖a‖ ^ 2 + lam ^ 2 * ‖φ‖ ^ 2
  have hX0 : 0 ≤ X := by positivity
  have na := norm_nonneg a
  have nφ := norm_nonneg φ
  have na' := norm_nonneg a'
  have nφ' := norm_nonneg φ'
  have hl2 : 0 ≤ lam ^ 2 := by positivity
  constructor
  · have hR : ‖ΔD - gammaMulPotential a φ - gammaMulPotential a' φ - gammaMulPotential a φ'‖ ≤ θ * ‖φ‖ + C * ‖a‖ * (2 * θ) + C * θ * ‖φ‖ + C * ‖a‖ * θ := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add hΔD ?_)) ?_)) ?_)
      · exact (hg a φ).trans (by gcongr)
      · exact (hg a' φ).trans (by gcongr)
      · exact (hg a φ').trans (by gcongr)
    calc _ ≤ (θ * ‖φ‖ + C * ‖a‖ * (2 * θ) + C * θ * ‖φ‖ + C * ‖a‖ * θ) * ‖a‖ := by gcongr
      _ = θ * ((1 + C) * (‖a‖ * ‖φ‖) + 3 * C * ‖a‖ ^ 2) := by ring
      _ ≤ θ * ((1 + C) * X + 3 * C * X) := by gcongr
      _ ≤ θ * (7 * C + 1) * X := by nlinarith [mul_nonneg (mul_nonneg hθ hC) hX0, mul_nonneg hθ hX0]
  · have h1 : ‖(2 : ℝ) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings φ' φ + bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings φ φ‖ ≤ C * (4 * θ) * ‖φ‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_two]
      have := ht φ' φ; have := ht φ φ
      calc _ ≤ 2 * (C * ‖φ'‖ * ‖φ‖) + C * ‖φ‖ * ‖φ‖ := by gcongr
        _ ≤ 2 * (C * θ * ‖φ‖) + C * (2 * θ) * ‖φ‖ := by gcongr
        _ = C * (4 * θ) * ‖φ‖ := by ring
    have hR : ‖lam ^ 2 • ((2 : ℝ) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings φ' φ + bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings φ φ) + ΔF - curvatureQuadraticTerm a - connectionShiftError a' a‖ ≤
        lam ^ 2 * (C * (4 * θ) * ‖φ‖) + θ * ‖φ‖ + C * ‖a‖ * ‖a‖ + C * θ * ‖a‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ?_ hΔF)) (hq a))) ((hd a' a).trans (by gcongr)))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl2]; gcongr
    calc _ ≤ (lam ^ 2 * (C * (4 * θ) * ‖φ‖) + θ * ‖φ‖ + C * ‖a‖ * ‖a‖ + C * θ * ‖a‖) * ‖φ‖ := by gcongr
      _ = θ * (4 * C * (lam ^ 2 * ‖φ‖ ^ 2) + ‖φ‖ ^ 2 + C * (‖a‖ * ‖φ‖)) + C * ‖a‖ ^ 2 * ‖φ‖ := by ring
      _ ≤ θ * (4 * C * X + X + C * X) + C * X * (2 * θ) := by gcongr; nlinarith
      _ ≤ θ * (7 * C + 1) * X := by nlinarith [mul_nonneg (mul_nonneg hθ hC) hX0, mul_nonneg hθ hX0]

theorem residual_bounds_of_linearization (a' a : CotangentTensor RankTwoGaugeAlgebra) (φ' φ : MatterSpace) (ΔF : SelfDualTensor RankTwoGaugeAlgebra) (ΔD : MatterSpace) (ha' : ‖a'‖ ≤ θ) (hφ' : ‖φ'‖ ≤ θ)
    (hΔF : ‖ΔF‖ ≤ θ * ‖φ‖) (hΔD : ‖ΔD‖ ≤ θ * ‖φ‖) :
    ‖ΔD - gammaMulPotential a' φ - gammaMulPotential a φ'‖ * ‖a‖ ≤ θ * (7 * C + 1) * (‖a‖ ^ 2 + lam ^ 2 * ‖φ‖ ^ 2) ∧
    ‖lam ^ 2 • ((2 : ℝ) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings φ' φ) + ΔF - connectionShiftError a' a‖ * ‖φ‖ ≤
      θ * (7 * C + 1) * (‖a‖ ^ 2 + lam ^ 2 * ‖φ‖ ^ 2) := by
  obtain ⟨hX1, hX2, hX3⟩ := norms_le_weighted_sq_sum hC hθ hl ht hq hg hd a φ
  set X := ‖a‖ ^ 2 + lam ^ 2 * ‖φ‖ ^ 2
  have hX0 : 0 ≤ X := by positivity
  have na := norm_nonneg a
  have nφ := norm_nonneg φ
  have na' := norm_nonneg a'
  have nφ' := norm_nonneg φ'
  have hl2 : 0 ≤ lam ^ 2 := by positivity
  constructor
  · have hR : ‖ΔD - gammaMulPotential a' φ - gammaMulPotential a φ'‖ ≤ θ * ‖φ‖ + C * θ * ‖φ‖ + C * ‖a‖ * θ := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hΔD ?_)) ?_)
      · exact (hg a' φ).trans (by gcongr)
      · exact (hg a φ').trans (by gcongr)
    calc _ ≤ (θ * ‖φ‖ + C * θ * ‖φ‖ + C * ‖a‖ * θ) * ‖a‖ := by gcongr
      _ = θ * ((1 + C) * (‖a‖ * ‖φ‖) + C * ‖a‖ ^ 2) := by ring
      _ ≤ θ * ((1 + C) * X + C * X) := by gcongr
      _ ≤ θ * (7 * C + 1) * X := by nlinarith [mul_nonneg (mul_nonneg hθ hC) hX0, mul_nonneg hθ hX0]
  · have h1 : ‖(2 : ℝ) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings φ' φ‖ ≤ C * (2 * θ) * ‖φ‖ := by
      rw [norm_smul, Real.norm_two]
      have := ht φ' φ
      calc _ ≤ 2 * (C * ‖φ'‖ * ‖φ‖) := by gcongr
        _ ≤ 2 * (C * θ * ‖φ‖) := by gcongr
        _ = C * (2 * θ) * ‖φ‖ := by ring
    have hR : ‖lam ^ 2 • ((2 : ℝ) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings φ' φ) + ΔF - connectionShiftError a' a‖ ≤
        lam ^ 2 * (C * (2 * θ) * ‖φ‖) + θ * ‖φ‖ + C * θ * ‖a‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ hΔF))
        ((hd a' a).trans (by gcongr)))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl2]; gcongr
    calc _ ≤ (lam ^ 2 * (C * (2 * θ) * ‖φ‖) + θ * ‖φ‖ + C * θ * ‖a‖) * ‖φ‖ := by gcongr
      _ = θ * (2 * C * (lam ^ 2 * ‖φ‖ ^ 2) + ‖φ‖ ^ 2 + C * (‖a‖ * ‖φ‖)) := by ring
      _ ≤ θ * (2 * C * X + X + C * X) := by gcongr; nlinarith
      _ ≤ θ * (7 * C + 1) * X := by nlinarith [mul_nonneg (mul_nonneg hθ hC) hX0, mul_nonneg hθ hX0]
end

end CurrentPairingInequality
end MonopoleEquations
