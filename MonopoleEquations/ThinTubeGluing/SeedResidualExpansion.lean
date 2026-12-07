import MonopoleEquations.ThinTubeGluing.CurrentPairingResidualInequality
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace CurrentPairingInequality
open PlanarFieldEquations DeckPeriodicTubeSolutions

def connectionShiftError (a' a : CotangentTensor RankTwoGaugeAlgebra) : SelfDualTensor RankTwoGaugeAlgebra := (∑ i, codiffSelfDualSymbol RankTwoGaugeAlgebra i (WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a' i) (a j))).snd

def curvatureQuadraticTerm (a : CotangentTensor RankTwoGaugeAlgebra) : SelfDualTensor RankTwoGaugeAlgebra := selfDualComponents RankTwoGaugeAlgebra (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a i) (a j))

def gammaMulPotential (a : CotangentTensor RankTwoGaugeAlgebra) (φ : MatterSpace) : MatterSpace := ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) φ)

theorem gammaMulPotential_sub (a : CotangentTensor RankTwoGaugeAlgebra) (φ ψ : MatterSpace) : gammaMulPotential a (φ - ψ) = gammaMulPotential a φ - gammaMulPotential a ψ := by
  simp [gammaMulPotential, map_sub, Finset.sum_sub_distrib]

theorem seed_residuals_eq_of_nearby_expansion (hSB : SeedAndUnitaryGaugeReduction) (e : Frame) (U : Set RealFourSpace) (f lam : RealFourSpace → ℝ) (he : e.IsSmoothOn U)
    (hf : ContDiffOn ℝ ∞ f U) (w u : RealFourSpace → FieldSpace) (x : RealFourSpace) (XF : SelfDualTensor RankTwoGaugeAlgebra) (XD : MatterSpace)
    (hF : (codiffSelfDualOperator e (adjointConnection (potentialPart w)) (potentialPart u) x).snd - (2 : ℝ) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (w x).snd (u x).snd = XF)
    (hD : bifundamentalDoubletFirstRep.chiralOperator e (potentialPart w) (spinorPart u) x + gammaMulPotential (u x).fst (w x).snd = XD) :
    (codiffSelfDualOperator e (adjointConnection (seedPotential e f)) (potentialPart u) x).snd - (2 * lam x ^ 2) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne (u x).snd =
      XF - connectionShiftError ((w x).fst - seedPotential e f x) (u x).fst + (2 : ℝ) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (w x).snd (u x).snd -
        (2 * lam x ^ 2) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne (u x).snd ∧
    principalSymbol bifundamentalDoubletFirstRep.symbol (seedCovariantDeriv e f (spinorPart u) x) + gammaMulPotential (u x).fst firstRepBasePointAtOne =
      XD - chiralEquationRhs e f (fun _ => 1) (x, (u x).snd) - gammaMulPotential ((w x).fst - seedPotential e f x) (u x).snd -
        gammaMulPotential (u x).fst ((w x).snd - firstRepBasePointAtOne) := by
  have hw : potentialPart w = fun y => seedPotential e f y + ((w y).fst - seedPotential e f y) :=
    funext fun y => (add_sub_cancel _ _).symm
  rw [hw, codiffSelfDualOperator_adjointConnection_add] at hF
  rw [hw, chiralOperator_add_potential] at hD
  have h7 := (hSB e U f he hf).2.2.2.2.2.2.1 (seedPotential e f) (spinorPart u) x
  simp only [potentialPart, spinorPart] at hF hD h7 ⊢
  constructor
  · rw [← hF]
    simp only [WithLp.add_snd, connectionShiftError]
    abel
  · rw [← hD, show seedCovariantDeriv e f (spinorPart u) x = twistedCovariantDeriv e f (seedPotential e f) (spinorPart u) x from rfl, h7, gammaMulPotential_sub]
    simp only [gammaMulPotential]
    abel

theorem exists_bilinear_norm_bounds : ∃ C, 0 ≤ C ∧ (∀ v w : MatterSpace, ‖bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v w‖ ≤ C * ‖v‖ * ‖w‖) ∧
    (∀ a : CotangentTensor RankTwoGaugeAlgebra, ‖curvatureQuadraticTerm a‖ ≤ C * ‖a‖ * ‖a‖) ∧ (∀ a φ, ‖gammaMulPotential a φ‖ ≤ C * ‖a‖ * ‖φ‖) ∧
    (∀ a' a, ‖connectionShiftError a' a‖ ≤ C * ‖a'‖ * ‖a‖) := by
  obtain ⟨Ct, hCt0, hCt⟩ := exists_norm_scaledMomentMap_le
  obtain ⟨Cb, hCb0, hCb⟩ := exists_norm_selfDualPart_bracket_le
  obtain ⟨Cγ, hCγ0, hCγ⟩ := exists_norm_sum_symbol_infinitesimalAction_le
  obtain ⟨Cd, hCd0, hCd⟩ := exists_norm_sum_codiffSelfDualSymbol_bracket_le
  refine ⟨Ct + Cb + Cγ + Cd, by positivity, fun v w => ?_, fun a => ?_, fun a φ => ?_, fun a' a => ?_⟩
  · exact (hCt v w).trans (by gcongr <;> linarith)
  · exact (hCb a a).trans (by gcongr <;> linarith)
  · exact (hCγ a φ).trans (by gcongr <;> linarith)
  · exact le_trans (by apply WithLp.norm_snd_le) ((hCd a' a).trans (by gcongr <;> linarith))

end CurrentPairingInequality
end MonopoleEquations
