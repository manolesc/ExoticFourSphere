import MonopoleEquations.APrioriEstimates.PerturbationNonlinearCurrent
import MonopoleEquations.APrioriEstimates.MomentMapCurrentDivergenceBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PerturbationNonlinearCurrent

theorem selfDualCurrentDivergenceBound_holds [Fact SeedAndUnitaryGaugeReduction] [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : SelfDualCurrentDivergenceBound := by
  have hW : SelfDualCurrentIdentities := Fact.out
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hSB : SeedAndUnitaryGaugeReduction := Fact.out
  refine ⟨1, one_pos, 1, one_pos, combinedBoundConstant, combinedBoundConstant_lower_bounds.2.2.2.2, ?_⟩
  intro e U f lam a φ h J
  refine ⟨contDiffOn_perturbationNonlinearCurrent hW hV hSB h, fun x hx hφ => ?_⟩
  have he := h.isUnitaryGauge.frame_isSmoothOn
  have hf := h.isUnitaryGauge.contDiffOn_f
  have hpt := (hSB e U f he hf).2.2.2.2.1 x hx
  have hmu := polarizedMomentMap_basePoint_eq_zero hpt.2.2.1
  have hcov : twistedCovariantDeriv e f (fun z => seedPotential e f z + a z) (fun z => firstRepBasePointAtOne + φ z) x =
      seedCovariantDeriv e f φ x + infinitesimalActionComponents (a x) (firstRepBasePointAtOne + φ x) := PiLp.ext fun i => by
    rw [((hSB e U f he hf).2.2.2.2.2.1 a φ h.isUnitaryGauge x hx).2 i]; rfl
  have hJ : J = perturbationNonlinearCurrent e f a φ := rfl
  constructor
  · rw [hJ]
    change ‖selfDualCurrentNonlinearPart (Real.exp (-(f x) / 2)) (twistedCovariantDeriv e f (fun z => seedPotential e f z + a z) (fun z => firstRepBasePointAtOne + φ z) x)
      (seedCovariantDeriv e f φ x) (φ x)‖ ≤ _
    rw [hcov]
    refine (norm_selfDualCurrentNonlinearPart_le hW hV hmu _ _ _ _ (Real.exp_pos _).le hφ).trans ?_
    have := combinedBoundConstant_lower_bounds.2.2.2.1
    gcongr
  · rw [hJ, divergence_perturbationNonlinearCurrent_eq hW hV hSB h hx, hcov, h.selfDualFieldStrength_eq x hx 1, h.selfDualFieldStrength_eq x hx 2, (hpt.1 1).1, (hpt.1 2).1]
    have hs : principalSymbol bifundamentalDoubletFirstRep.symbol (seedCovariantDeriv e f φ x + infinitesimalActionComponents (a x) (firstRepBasePointAtOne + φ x)) = 0 := by
      rw [← hcov]; exact h.principalSymbol_eq_zero x hx
    have := momentMapJKNorm_sq_le_currentDivergence hW hV hmu (seedCovariantDeriv e f φ x) (a x) (φ x) (e.connectionFormJKPart x) (quarterTwistSelfDualCurvature e f x) (lam x)
      (Real.exp (-(f x) / 2)) hφ (Real.exp_pos _).le hs
    linarith

instance instFactSelfDualCurrentDivergenceBound [Fact SeedAndUnitaryGaugeReduction] [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] :
    Fact SelfDualCurrentDivergenceBound := ⟨selfDualCurrentDivergenceBound_holds⟩

end MonopoleEquations
