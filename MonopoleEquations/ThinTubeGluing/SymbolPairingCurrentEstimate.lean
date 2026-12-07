import MonopoleEquations.ThinTubeGluing.SymbolPairingCurrentDivergence
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace SymbolPairingCurrent
open PerturbedCurrentDivergence

variable {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} {x : RealFourSpace}

theorem inner_polarizedMomentMap_sum_eq (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (b : Fin 3) (L : SelfDualTensor RankTwoGaugeAlgebra) (r2 : SelfDualTensor RankTwoGaugeAlgebra) (l : ℝ) (v : RepresentationSpace)
    (hL : L = r2 + (2 * l) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne v) :
    ⟪L b, bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne v + bifundamentalDoubletFirstRep.polarizedMomentMap b v firstRepBasePointAtOne⟫ =
      2 * ⟪r2 b, bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne v⟫ + 4 * l * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne v), bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne v⟫ := by
  rw [hL, hV.polarizedMomentMap_comm b v firstRepBasePointAtOne]
  simp only [PiLp.add_apply, PiLp.smul_apply, QuaternionicRepresentation.scaledMomentMap, inner_add_left, inner_add_right,
    inner_smul_left, RCLike.conj_to_real]
  ring

theorem sq_norm_le_neg_divergence_add_residuals (hW : SelfDualCurrentIdentities) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hSB : SeedAndUnitaryGaugeReduction) {η : RepresentationSpace →L[ℝ] (Fin 4 → InfinitesimalGaugeAlgebra 2 2)}
    {Am : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2} {m0 : ℝ} (hS : SeedCoordinates η Am m0) {lam : RealFourSpace → ℝ} {a : GaugePotential 2 2}
    {φ : RealFourSpace → RepresentationSpace} (hug : IsUnitaryGauge e U f a φ) (hx : x ∈ U) :
    m0 ^ 2 * ‖a x‖ ^ 2 + 2 * m0 * (lam x ^ 2 * ‖φ x‖ ^ 2) ≤
      -divergence e (0 : Connection ℝ) (fun y => symbolPairingCurrent (a y) (φ y)) x +
      symbolNorm * representationRhoNorm * basePointNorm * (‖principalSymbol bifundamentalDoubletFirstRep.symbol (seedCovariantDeriv e f φ x) + ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a x i) firstRepBasePointAtOne)‖ * ‖a x‖) +
      3 * momentMapNormSum * basePointNorm * (‖(codiffSelfDualOperator e (adjointConnection (seedPotential e f)) a x).snd - (2 * lam x ^ 2) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne (φ x)‖ *
        ‖φ x‖) +
      24 * representationRhoNorm * basePointNorm * (‖a x‖ * (‖e.connectionFormJKPart x‖ * ‖φ x‖)) +
      64 * leftMulQuaternionINorm * selfDualCoeffAbsSum * momentMapNormSum * basePointNorm * (‖a x‖ * (‖quarterComplexGradient e f x‖ * ‖φ x‖)) := by
  unfold symbolNorm representationRhoNorm basePointNorm leftMulQuaternionINorm
  have he := hug.frame_isSmoothOn
  obtain ⟨-, -, -, -, -, hcov, -, -⟩ := hSB e U f he hug.contDiffOn_f
  have hv : φ x ∈ normalSlice := hug.mem_normalSlice x hx
  have hkey := neg_eight_mul_divergence_symbolPairingCurrent_eq hW hV hSB hug hx
  have hdp := codiffSelfDualOperator_snd_eq_selfDualPart (e := e) (f := f) (he.differentiableAt hug.contDiffOn_potential hx)
  set r2 := (codiffSelfDualOperator e (adjointConnection (seedPotential e f)) a x).snd - (2 * lam x ^ 2) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne (φ x) with hr2
  have hLr : selfDualComponents RankTwoGaugeAlgebra (fieldStrengthLinearPart e (seedPotential e f) a x) = r2 + (2 * lam x ^ 2) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne (φ x) := by
    rw [hr2, ← hdp]; abel
  have hb := fun b => inner_polarizedMomentMap_sum_eq hV b _ r2 (lam x ^ 2) (φ x) hLr
  set C := seedCovariantDeriv e f φ x
  set R := infinitesimalActionTensor (a x) firstRepBasePointAtOne
  set R' := infinitesimalActionTensor (a x) (φ x)
  set sC := principalSymbol bifundamentalDoubletFirstRep.symbol C
  set sR := principalSymbol bifundamentalDoubletFirstRep.symbol R
  have hs : sR = ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a x i) firstRepBasePointAtOne) := by simp [sR, R]
  rw [← hs]
  set r1 := sC + sR with hr1
  have hCR : ⟪C, R⟫ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [infinitesimalActionTensor_apply, real_inner_comm]
    exact (hcov a φ hug x hx).1 i (a x i)
  have hT1 : ⟪sC, sR⟫ = ⟪r1, sR⟫ - ‖sR‖ ^ 2 := by
    rw [hr1, inner_add_left, real_inner_self_eq_norm_sq]; ring
  have hE : ∀ (B : CotangentTensor RepresentationSpace) (w : RepresentationSpace), currentDivergenceErrorBilinearSum (e.connectionFormJKPart x) B w =
      bifundamentalDoubletFirstRep.currentDivergenceError 0 (e.connectionFormJKPart x) B w + (bifundamentalDoubletFirstRep.currentDivergenceError 1 (e.connectionFormJKPart x) B w + bifundamentalDoubletFirstRep.currentDivergenceError 2 (e.connectionFormJKPart x) B w) :=
    fun _ _ => rfl
  have hX : selfDualCurrentBilinearSumOneTwo R (φ x) + selfDualCurrentBilinearSumOneTwo R' firstRepBasePointAtOne =
      (2:ℝ) • (bifundamentalDoubletFirstRep.selfDualCurrent 1 R (φ x) + bifundamentalDoubletFirstRep.selfDualCurrent 2 R (φ x)) := by
    show bifundamentalDoubletFirstRep.selfDualCurrent 1 R (φ x) + bifundamentalDoubletFirstRep.selfDualCurrent 2 R (φ x) + (bifundamentalDoubletFirstRep.selfDualCurrent 1 R' firstRepBasePointAtOne + bifundamentalDoubletFirstRep.selfDualCurrent 2 R' firstRepBasePointAtOne) = _
    rw [selfDualCurrent_infinitesimalActionTensor_swap hV, selfDualCurrent_infinitesimalActionTensor_swap hV]; module
  rw [hE, hE, hX, inner_smul_right, inner_smul_right, hCR, hT1, hb 0, hb 1, hb 2] at hkey
  set N := ‖a x‖
  set P := ‖φ x‖
  set ρn := ‖bifundamentalDoubletFirstRep.infinitesimalAction (r := 2) (s := 2) (V := RepresentationSpace)‖
  set S := ‖principalSymbol (W := RepresentationSpace) bifundamentalDoubletFirstRep.symbol‖
  set sd := ‖firstRepBasePointAtOne‖
  have hN := norm_nonneg (a x)
  have hP := norm_nonneg (φ x)
  have hρ : 0 ≤ ρn := norm_nonneg _
  have hS0 : 0 ≤ S := norm_nonneg _
  have hsd : 0 ≤ sd := norm_nonneg _
  have hμ := momentMapNormSum_nonneg
  have hW0 := selfDualCoeffAbsSum_nonneg
  have hR : ‖R‖ ≤ ρn * sd * N := norm_infinitesimalActionTensor_le _ _
  have hsR : ‖sR‖ ≤ S * (ρn * sd * N) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hR hS0)
  have hnear : m0 * N ≤ ‖sR‖ := by
    have h := (hS.norm_le_symbol_sum_of_near_seed (a x) firstRepBasePointAtOne (by simpa using hS.constant_pos.le)).1
    rwa [hs]
  have hm0 := hS.constant_pos
  have t1 : m0 ^ 2 * N ^ 2 ≤ ‖sR‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hnear 2
  have u1 : |⟪r1, sR⟫| ≤ S * ρn * sd * (‖r1‖ * N) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖r1‖ * ‖sR‖ ≤ ‖r1‖ * (S * (ρn * sd * N)) := mul_le_mul_of_nonneg_left hsR (norm_nonneg _)
      _ = _ := by ring
  have u2 : ∀ b, |⟪r2 b, bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne (φ x)⟫| ≤ momentMapNormSum * sd * (‖r2‖ * P) := by
    intro b
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖r2 b‖ * ‖bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne (φ x)‖ ≤ ‖r2‖ * (momentMapNormSum * sd * P) :=
          mul_le_mul (PiLp.norm_apply_le _ b) (norm_polarizedMomentMap_le b _ _) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have hpin := hS.sq_norm_le_sum_inner_polarizedMomentMap (φ x) hv
  rw [Fin.sum_univ_three] at hpin
  change m0 * P ^ 2 ≤ _ at hpin
  have t5 : ∀ b, |bifundamentalDoubletFirstRep.currentDivergenceError b (e.connectionFormJKPart x) R (φ x)| + |bifundamentalDoubletFirstRep.currentDivergenceError b (e.connectionFormJKPart x) R' firstRepBasePointAtOne| ≤
      16 * ρn * sd * (N * (‖e.connectionFormJKPart x‖ * P)) := by
    intro b
    have hR' : ‖R'‖ ≤ ρn * P * N := norm_infinitesimalActionTensor_le _ _
    have h1 := (hW.algebraic_identities R (φ x) hV).2.2.2.2.1 b (e.connectionFormJKPart x)
    have h2 := (hW.algebraic_identities R' firstRepBasePointAtOne hV).2.2.2.2.1 b (e.connectionFormJKPart x)
    have hk := norm_nonneg (e.connectionFormJKPart x)
    have e1 : 8 * ‖e.connectionFormJKPart x‖ * ‖R‖ * P ≤ 8 * ‖e.connectionFormJKPart x‖ * (ρn * sd * N) * P := by gcongr
    have e2 : 8 * ‖e.connectionFormJKPart x‖ * ‖R'‖ * sd ≤ 8 * ‖e.connectionFormJKPart x‖ * (ρn * P * N) * sd := by gcongr
    linarith
  have t6 : |⟪complexStructure (quarterComplexGradient e f x), bifundamentalDoubletFirstRep.selfDualCurrent 1 R (φ x) + bifundamentalDoubletFirstRep.selfDualCurrent 2 R (φ x)⟫| ≤
      32 * ‖leftRightMulCLM (imaginaryUnits 0) 1‖ * selfDualCoeffAbsSum * momentMapNormSum * sd * (N * (‖quarterComplexGradient e f x‖ * P)) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hu : ‖complexStructure (quarterComplexGradient e f x)‖ ≤ ‖leftRightMulCLM (imaginaryUnits 0) 1‖ * ‖quarterComplexGradient e f x‖ := ContinuousLinearMap.le_opNorm _ _
    have j1 := norm_selfDualCurrent_le 1 (a x) (φ x)
    have j2 := norm_selfDualCurrent_le 2 (a x) (φ x)
    have m1 := norm_polarizedMomentMap_le 1 firstRepBasePointAtOne (φ x)
    have m2 := norm_polarizedMomentMap_le 2 firstRepBasePointAtOne (φ x)
    have hJ : ‖bifundamentalDoubletFirstRep.selfDualCurrent 1 R (φ x) + bifundamentalDoubletFirstRep.selfDualCurrent 2 R (φ x)‖ ≤ 16 * selfDualCoeffAbsSum * (momentMapNormSum * sd * P) * N := by
      refine (norm_add_le _ _).trans ?_
      have k1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m1 (by positivity : (0:ℝ) ≤ 8 * selfDualCoeffAbsSum)) hN
      have k2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m2 (by positivity : (0:ℝ) ≤ 8 * selfDualCoeffAbsSum)) hN
      linarith
    calc _ ≤ (‖leftRightMulCLM (imaginaryUnits 0) 1‖ * ‖quarterComplexGradient e f x‖) * (16 * selfDualCoeffAbsSum * (momentMapNormSum * sd * P) * N) :=
          mul_le_mul hu hJ (norm_nonneg _) (by positivity)
      _ ≤ _ := by
          have := norm_nonneg (leftRightMulCLM (imaginaryUnits 0) 1); have := norm_nonneg (quarterComplexGradient e f x)
          have : 0 ≤ ‖leftRightMulCLM (imaginaryUnits 0) 1‖ * selfDualCoeffAbsSum * momentMapNormSum * sd * (N * (‖quarterComplexGradient e f x‖ * P)) := by positivity
          nlinarith
  have l2 := sq_nonneg (lam x)
  have p1 := mul_le_mul_of_nonneg_left hpin l2
  have r0 := (abs_le.mp (u2 0)).1
  have r1' := (abs_le.mp (u2 1)).1
  have r2' := (abs_le.mp (u2 2)).1
  have s0 := t5 0
  have s1 := t5 1
  have s2 := t5 2
  have a0 := neg_abs_le (bifundamentalDoubletFirstRep.currentDivergenceError 0 (e.connectionFormJKPart x) R (φ x))
  have a1 := neg_abs_le (bifundamentalDoubletFirstRep.currentDivergenceError 1 (e.connectionFormJKPart x) R (φ x))
  have a2 := neg_abs_le (bifundamentalDoubletFirstRep.currentDivergenceError 2 (e.connectionFormJKPart x) R (φ x))
  have a0' := neg_abs_le (bifundamentalDoubletFirstRep.currentDivergenceError 0 (e.connectionFormJKPart x) R' firstRepBasePointAtOne)
  have a1' := neg_abs_le (bifundamentalDoubletFirstRep.currentDivergenceError 1 (e.connectionFormJKPart x) R' firstRepBasePointAtOne)
  have a2' := neg_abs_le (bifundamentalDoubletFirstRep.currentDivergenceError 2 (e.connectionFormJKPart x) R' firstRepBasePointAtOne)
  have u6 := (abs_le.mp t6).1
  have u1' := (abs_le.mp u1).2
  simp only [smul_eq_mul] at hkey
  linarith

end SymbolPairingCurrent
end MonopoleEquations
