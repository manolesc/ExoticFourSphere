import MonopoleEquations.ThinTubeGluing.SymbolPairingCurrentEstimate
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
open PerturbedCurrentDivergence SymbolPairingCurrent

theorem exists_currentPairingBound [Fact ExistsSeedCoordinates] [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact SeedAndUnitaryGaugeReduction] : ResidualPairingEstimate := by
  obtain ⟨η, Am, m0, hS⟩ := (Fact.out : ExistsSeedCoordinates)
  have hW : SelfDualCurrentIdentities := Fact.out
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hSB : SeedAndUnitaryGaugeReduction := Fact.out
  have hm0 := hS.constant_pos
  obtain ⟨hρ, hS0, hsd, hjv, -, -, -⟩ := boundConstants_nonneg
  have hμ := momentMapNormSum_nonneg
  have hW0 := selfDualCoeffAbsSum_nonneg
  have q1 : 0 ≤ symbolNorm * representationRhoNorm * basePointNorm := by positivity
  have q2 : 0 ≤ 3 * momentMapNormSum * basePointNorm := by positivity
  have q3 : 0 ≤ 24 * representationRhoNorm * basePointNorm + 64 * leftMulQuaternionINorm * selfDualCoeffAbsSum * momentMapNormSum * basePointNorm := by positivity
  have q4 : 0 ≤ 3 * representationRhoNorm * basePointNorm := by positivity
  refine ⟨min (m0 ^ 2) m0, lt_min (by positivity) hm0,
    symbolNorm * representationRhoNorm * basePointNorm + 3 * momentMapNormSum * basePointNorm + (24 * representationRhoNorm * basePointNorm + 64 * leftMulQuaternionINorm * selfDualCoeffAbsSum * momentMapNormSum * basePointNorm) + 3 * representationRhoNorm * basePointNorm + 1,
    by linarith, ?_⟩
  intro e U f lam a φ hug
  refine ⟨contDiffOn_symbolPairingCurrent hug.contDiffOn_potential hug.contDiffOn_spinor, fun x hx => ⟨?_, ?_⟩⟩
  · have hv : φ x ∈ normalSlice := hug.mem_normalSlice x hx
    have h : ‖symbolPairingCurrent (a x) (φ x)‖ ≤ 3 * representationRhoNorm * basePointNorm * ‖a x‖ * ‖φ x‖ := norm_symbolPairingCurrent_le hW hV (a x) hv
    have hNP := mul_nonneg (norm_nonneg (a x)) (norm_nonneg (φ x))
    have hk : 3 * representationRhoNorm * basePointNorm ≤
        symbolNorm * representationRhoNorm * basePointNorm + 3 * momentMapNormSum * basePointNorm + (24 * representationRhoNorm * basePointNorm + 64 * leftMulQuaternionINorm * selfDualCoeffAbsSum * momentMapNormSum * basePointNorm) + 3 * representationRhoNorm * basePointNorm + 1 := by
      linarith
    have := mul_le_mul_of_nonneg_right hk hNP
    linarith
  · have hm := sq_norm_le_neg_divergence_add_residuals (lam := lam) hW hV hSB hS hug hx
    set K := symbolNorm * representationRhoNorm * basePointNorm + 3 * momentMapNormSum * basePointNorm + (24 * representationRhoNorm * basePointNorm + 64 * leftMulQuaternionINorm * selfDualCoeffAbsSum * momentMapNormSum * basePointNorm) + 3 * representationRhoNorm * basePointNorm + 1
    set N := ‖a x‖
    set P := ‖φ x‖
    set R1 := ‖principalSymbol bifundamentalDoubletFirstRep.symbol (seedCovariantDeriv e f φ x) + ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a x i) firstRepBasePointAtOne)‖
    set R2 := ‖(codiffSelfDualOperator e (adjointConnection (seedPotential e f)) a x).snd - (2 * lam x ^ 2) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne (φ x)‖
    set th := ‖quarterComplexGradient e f x‖
    set ka := ‖e.connectionFormJKPart x‖
    have hN : 0 ≤ N := norm_nonneg _
    have hP : 0 ≤ P := norm_nonneg _
    have h1 : 0 ≤ R1 * N := mul_nonneg (norm_nonneg _) hN
    have h2 : 0 ≤ R2 * P := mul_nonneg (norm_nonneg _) hP
    have hth : 0 ≤ th := norm_nonneg _
    have hka : 0 ≤ ka := norm_nonneg _
    have h3 : 0 ≤ N * (ka * P) := by positivity
    have h4 : 0 ≤ N * (th * P) := by positivity
    have l2 := mul_nonneg (sq_nonneg (lam x)) (sq_nonneg P)
    have f1 := mul_le_mul_of_nonneg_right (min_le_left (m0 ^ 2) m0) (sq_nonneg N)
    have f2 := mul_le_mul_of_nonneg_right (min_le_right (m0 ^ 2) m0) l2
    have f3 := mul_nonneg hm0.le l2
    have k1 := mul_le_mul_of_nonneg_right (show symbolNorm * representationRhoNorm * basePointNorm ≤ K by linarith) h1
    have k2 := mul_le_mul_of_nonneg_right (show 3 * momentMapNormSum * basePointNorm ≤ K by linarith) h2
    have k3 := mul_le_mul_of_nonneg_right (show 24 * representationRhoNorm * basePointNorm ≤ K by
      have : 0 ≤ 64 * leftMulQuaternionINorm * selfDualCoeffAbsSum * momentMapNormSum * basePointNorm := by positivity
      linarith) h3
    have k4 := mul_le_mul_of_nonneg_right (show 64 * leftMulQuaternionINorm * selfDualCoeffAbsSum * momentMapNormSum * basePointNorm ≤ K by
      have : 0 ≤ 24 * representationRhoNorm * basePointNorm := by positivity
      linarith) h4
    have e1 : K * ((th + ka) * N * P) = K * (N * (ka * P)) + K * (N * (th * P)) := by ring
    rw [mul_add, mul_add, e1]
    linarith

instance instFactResidualPairingEstimate
    [Fact ExistsSeedCoordinates] [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact SeedAndUnitaryGaugeReduction] : Fact ResidualPairingEstimate := ⟨exists_currentPairingBound⟩

end MonopoleEquations
