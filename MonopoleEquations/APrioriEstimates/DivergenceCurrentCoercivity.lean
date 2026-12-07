import MonopoleEquations.APrioriEstimates.SymbolPairingDivergenceLowerBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
open PerturbedCurrentDivergence

theorem divergenceCurrentCoercivity [Fact ExistsSeedCoordinates] [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact SeedAndUnitaryGaugeReduction] : DivergenceCurrentCoercivity := by
  obtain ⟨η, Am, m0, hS⟩ := (Fact.out : ExistsSeedCoordinates)
  have hW : SelfDualCurrentIdentities := Fact.out
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hSB : SeedAndUnitaryGaugeReduction := Fact.out
  have hm0 := hS.constant_pos
  obtain ⟨hρ, hS0, hsd, hjv, hc1, hc2, hc3⟩ := boundConstants_nonneg
  have hμ := momentMapNormSum_nonneg
  have hW0 := selfDualCoeffAbsSum_nonneg
  have hK0 : 0 ≤ 3 * representationRhoNorm * basePointNorm + 2 * momentMapNormSum * basePointNorm + 24 * representationRhoNorm * basePointNorm + 32 * leftMulQuaternionINorm * selfDualCoeffAbsSum := by
    have := mul_nonneg hρ hsd
    have := mul_nonneg hμ hsd
    have := mul_nonneg hjv hW0
    linarith
  have hδ : 0 < min (m0 ^ 2 / (4 * (symbolRhoBound + 1))) (min (m0 ^ 2 / (4 * (3 * bracketMomentMapBound + 1))) (m0 / (3 * scaleMomentMapBound + 1))) :=
    lt_min (div_pos (by positivity) (by linarith)) (lt_min (div_pos (by positivity) (by linarith))
      (div_pos hm0 (by linarith)))
  refine ⟨_, hδ, min (m0 ^ 2 / 2) m0, lt_min (by positivity) hm0,
    3 * representationRhoNorm * basePointNorm + 2 * momentMapNormSum * basePointNorm + 24 * representationRhoNorm * basePointNorm + 32 * leftMulQuaternionINorm * selfDualCoeffAbsSum + 1, by linarith, ?_⟩
  intro e U f lam a φ hsol
  refine ⟨contDiffOn_symbolPairingCurrent hsol.isUnitaryGauge.contDiffOn_potential hsol.isUnitaryGauge.contDiffOn_spinor, fun x hx hφx => ?_⟩
  set K := 3 * representationRhoNorm * basePointNorm + 2 * momentMapNormSum * basePointNorm + 24 * representationRhoNorm * basePointNorm + 32 * leftMulQuaternionINorm * selfDualCoeffAbsSum + 1 with hKdef
  have hv : φ x ∈ normalSlice := hsol.isUnitaryGauge.mem_normalSlice x hx
  have hN := norm_nonneg (a x)
  have hP := norm_nonneg (φ x)
  have hNP := mul_nonneg hN hP
  refine ⟨?_, ?_, ?_⟩
  · have h := norm_symbolPairingCurrent_le hW hV (a x) hv
    have hk : 3 * representationRhoNorm * basePointNorm ≤ K := by
      have := mul_nonneg hμ hsd; have := mul_nonneg hρ hsd; have := mul_nonneg hjv hW0; linarith
    have := mul_le_mul_of_nonneg_right hk hNP
    unfold representationRhoNorm basePointNorm at hk this
    nlinarith
  · have h := polarizedMomentMapJKNorm_le (φ x)
    have h1 := norm_polarizedMomentMap_le 1 firstRepBasePointAtOne (φ x)
    have h2 := norm_polarizedMomentMap_le 2 firstRepBasePointAtOne (φ x)
    have hk : 2 * momentMapNormSum * basePointNorm ≤ K := by
      have := mul_nonneg hρ hsd; have := mul_nonneg hjv hW0; linarith
    have := mul_le_mul_of_nonneg_right hk hP
    unfold basePointNorm at this
    linarith
  · have hm := neg_divergence_symbolPairingCurrent_ge hW hV hSB hS hsol hx
    have hφ1 := hφx.trans (min_le_left _ _)
    have hφ2 := hφx.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hφ3 := hφx.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by linarith)] at hφ1 hφ2 hφ3
    have d1 : symbolRhoBound * ‖φ x‖ ≤ m0 ^ 2 / 4 := by nlinarith
    have d2 : 3 * bracketMomentMapBound * ‖φ x‖ ≤ m0 ^ 2 / 4 := by nlinarith
    have d3 : 3 * scaleMomentMapBound * ‖φ x‖ ≤ m0 := by nlinarith
    have l2 := mul_nonneg (sq_nonneg (lam x)) (sq_nonneg ‖φ x‖)
    have e1 := mul_le_mul_of_nonneg_right d1 (sq_nonneg ‖a x‖)
    have e2 := mul_le_mul_of_nonneg_right d2 (sq_nonneg ‖a x‖)
    have e3 := mul_le_mul_of_nonneg_right d3 l2
    have f1 := mul_le_mul_of_nonneg_right (min_le_left (m0 ^ 2 / 2) m0) (sq_nonneg ‖a x‖)
    have f2 := mul_le_mul_of_nonneg_right (min_le_right (m0 ^ 2 / 2) m0) l2
    have hm23 : 0 ≤ polarizedMomentMapJKNorm (φ x) := Real.sqrt_nonneg _
    have g1 : 0 ≤ ‖a x‖ * (‖e.connectionFormJKPart x‖ * ‖φ x‖) := by positivity
    have g2 : 0 ≤ ‖a x‖ * (‖quarterComplexGradient e f x‖ * polarizedMomentMapJKNorm (φ x)) := by positivity
    have k1 : 24 * representationRhoNorm * basePointNorm ≤ K := by
      have := mul_nonneg hμ hsd; have := mul_nonneg hρ hsd; have := mul_nonneg hjv hW0; linarith
    have k2 : 32 * leftMulQuaternionINorm * selfDualCoeffAbsSum ≤ K := by
      have := mul_nonneg hμ hsd; have := mul_nonneg hρ hsd; linarith
    have h1 := mul_le_mul_of_nonneg_right k1 g1
    have h2 := mul_le_mul_of_nonneg_right k2 g2
    linarith

instance instFactDivergenceCurrentCoercivity
    [Fact ExistsSeedCoordinates] [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact SeedAndUnitaryGaugeReduction] : Fact DivergenceCurrentCoercivity := ⟨divergenceCurrentCoercivity⟩

end MonopoleEquations
