import MonopoleEquations.APrioriEstimates.SymbolPairingCurrentBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedCurrentDivergence

def representationRhoNorm : ℝ := ‖bifundamentalDoubletFirstRep.infinitesimalAction (r := 2) (s := 2) (V := RepresentationSpace)‖
def symbolNorm : ℝ := ‖principalSymbol (W := RepresentationSpace) bifundamentalDoubletFirstRep.symbol‖
def basePointNorm : ℝ := ‖firstRepBasePointAtOne‖
def leftMulQuaternionINorm : ℝ := ‖leftRightMulCLM (imaginaryUnits 0) 1‖
def symbolRhoBound : ℝ := symbolNorm ^ 2 * representationRhoNorm ^ 2 * basePointNorm
def scaleMomentMapBound : ℝ := ‖InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings‖ * momentMapNormSum ^ 2 * basePointNorm
def bracketMomentMapBound : ℝ := ‖selfDualComponents RankTwoGaugeAlgebra‖ * ‖InfinitesimalGaugeAlgebra.bracket (r := 2) (s := 2)‖ * momentMapNormSum * basePointNorm

theorem boundConstants_nonneg : 0 ≤ representationRhoNorm ∧ 0 ≤ symbolNorm ∧ 0 ≤ basePointNorm ∧ 0 ≤ leftMulQuaternionINorm ∧ 0 ≤ symbolRhoBound ∧ 0 ≤ scaleMomentMapBound ∧ 0 ≤ bracketMomentMapBound := by
  have hμ := momentMapNormSum_nonneg
  refine ⟨norm_nonneg _, norm_nonneg _, norm_nonneg _, norm_nonneg _, ?_, ?_, ?_⟩
  · unfold symbolRhoBound symbolNorm representationRhoNorm basePointNorm; positivity
  · unfold scaleMomentMapBound basePointNorm; exact mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (norm_nonneg _)
  · unfold bracketMomentMapBound basePointNorm
    exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hμ) (norm_nonneg _)

theorem neg_divergence_symbolPairingCurrent_ge (hW : SelfDualCurrentIdentities) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hSB : SeedAndUnitaryGaugeReduction) {η : RepresentationSpace →L[ℝ] (Fin 4 → InfinitesimalGaugeAlgebra 2 2)}
    {Am : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2} {m0 : ℝ} (hS : SeedCoordinates η Am m0) {e : Frame} {U : Set RealFourSpace}
    {f lam : RealFourSpace → ℝ} {a : GaugePotential 2 2} {φ : RealFourSpace → RepresentationSpace} (hsol : IsUnitaryGaugeSolution e U f lam a φ) {x : RealFourSpace} (hx : x ∈ U) :
    -divergence e (0 : Connection ℝ) (fun y => symbolPairingCurrent (a y) (φ y)) x ≥
      m0 ^ 2 * ‖a x‖ ^ 2 - symbolRhoBound * ‖φ x‖ * ‖a x‖ ^ 2 + 2 * m0 * (lam x ^ 2 * ‖φ x‖ ^ 2) -
      3 * scaleMomentMapBound * (lam x ^ 2 * ‖φ x‖ ^ 2) * ‖φ x‖ - 3 * bracketMomentMapBound * ‖φ x‖ * ‖a x‖ ^ 2 -
      24 * representationRhoNorm * basePointNorm * (‖a x‖ * (‖e.connectionFormJKPart x‖ * ‖φ x‖)) -
      32 * leftMulQuaternionINorm * selfDualCoeffAbsSum * (‖a x‖ * (‖quarterComplexGradient e f x‖ * polarizedMomentMapJKNorm (φ x))) := by
  unfold symbolRhoBound scaleMomentMapBound bracketMomentMapBound symbolNorm representationRhoNorm basePointNorm leftMulQuaternionINorm
  have hug := hsol.isUnitaryGauge
  have he := hug.frame_isSmoothOn
  obtain ⟨-, -, -, hsA, hpt, hcov, -, -⟩ := hSB e U f he hug.contDiffOn_f
  have hv : φ x ∈ normalSlice := hug.mem_normalSlice x hx
  have hkey := neg_divergence_symbolPairingCurrent_eq hW hV hSB hsol hx
  set C := seedCovariantDeriv e f φ x
  set R := infinitesimalActionTensor (a x) firstRepBasePointAtOne
  set R' := infinitesimalActionTensor (a x) (φ x)
  set sC := principalSymbol bifundamentalDoubletFirstRep.symbol C
  set sR := principalSymbol bifundamentalDoubletFirstRep.symbol R
  set sR' := principalSymbol bifundamentalDoubletFirstRep.symbol R'
  have hCR : ⟪C, R⟫ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [infinitesimalActionTensor_apply, real_inner_comm]
    exact (hcov a φ hug x hx).1 i (a x i)
  have hcA : twistedCovariantDeriv e f (fun y => seedPotential e f y + a y) (fun y => firstRepBasePointAtOne + φ y) x = C + R + R' := by
    refine PiLp.ext fun i => ?_
    rw [(hcov a φ hug x hx).2 i]
    simp only [PiLp.add_apply, infinitesimalActionTensor_apply, R, R', C, map_add, add_assoc]
  have hsymb : sC + sR + sR' = 0 := by
    simp only [sC, sR, sR']
    rw [← map_add, ← map_add, ← hcA]
    exact hsol.principalSymbol_eq_zero x hx
  have hsC : sC = -(sR + sR') := by
    rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact hsymb
  have hT1 : ⟪sC, sR⟫ = -‖sR‖ ^ 2 - ⟪sR', sR⟫ := by
    rw [hsC, inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq]; ring
  have hA0 : ∀ j, DifferentiableAt ℝ (fun y => seedPotential e f y j) x := fun j =>
    he.differentiableAt (contDiffOn_piLp_iff.mp hsA j) hx
  have ha : ∀ j, DifferentiableAt ℝ (fun y => a y j) x := fun j =>
    he.differentiableAt (contDiffOn_piLp_iff.mp hug.contDiffOn_potential j) hx
  have hF1 := selfDualFieldStrength_add_smul (e := e) hA0 ha 1
  rw [show (fun y => seedPotential e f y + (1:ℝ) • a y) = fun y => seedPotential e f y + a y from
    funext fun y => by rw [one_smul]] at hF1
  have hLb : ∀ b, selfDualComponents RankTwoGaugeAlgebra (fieldStrengthLinearPart e (seedPotential e f) a x) b = lam x ^ 2 •
      (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + φ x) (firstRepBasePointAtOne + φ x) b - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne firstRepBasePointAtOne b) - selfDualComponents RankTwoGaugeAlgebra (fieldStrengthQuadraticPart (a x)) b := by
    intro b
    have hb := congrArg (fun z : SelfDualTensor RankTwoGaugeAlgebra => z b) hF1
    simp only [PiLp.add_apply, PiLp.smul_apply, one_smul, one_pow] at hb
    have hq := hsol.selfDualFieldStrength_eq x hx b
    have hfp := ((hpt x hx).1 b).1
    have hts := (hpt x hx).2.2.1 b
    linear_combination (norm := module) hq - hb - hfp + (lam x ^ 2) • hts
  have hL := fun b => inner_scaledMomentMap_sub_polarizedMomentMap_eq hV b _ _ _ _ (hLb b)
  have hE : ∀ (B : CotangentTensor RepresentationSpace) (w : RepresentationSpace), currentDivergenceErrorBilinearSum (e.connectionFormJKPart x) B w =
      bifundamentalDoubletFirstRep.currentDivergenceError 0 (e.connectionFormJKPart x) B w + (bifundamentalDoubletFirstRep.currentDivergenceError 1 (e.connectionFormJKPart x) B w + bifundamentalDoubletFirstRep.currentDivergenceError 2 (e.connectionFormJKPart x) B w) :=
    fun _ _ => rfl
  have hX : selfDualCurrentBilinearSumOneTwo R (φ x) + selfDualCurrentBilinearSumOneTwo R' firstRepBasePointAtOne =
      (2:ℝ) • (bifundamentalDoubletFirstRep.selfDualCurrent 1 R (φ x) + bifundamentalDoubletFirstRep.selfDualCurrent 2 R (φ x)) := by
    show bifundamentalDoubletFirstRep.selfDualCurrent 1 R (φ x) + bifundamentalDoubletFirstRep.selfDualCurrent 2 R (φ x) + (bifundamentalDoubletFirstRep.selfDualCurrent 1 R' firstRepBasePointAtOne + bifundamentalDoubletFirstRep.selfDualCurrent 2 R' firstRepBasePointAtOne) = _
    rw [selfDualCurrent_infinitesimalActionTensor_swap hV, selfDualCurrent_infinitesimalActionTensor_swap hV]; module
  rw [hE, hE, hX, inner_smul_right, inner_smul_right, hCR, hT1, hL 0, hL 1, hL 2] at hkey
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
  have hR' : ‖R'‖ ≤ ρn * P * N := norm_infinitesimalActionTensor_le _ _
  have hsR : ‖sR‖ ≤ S * (ρn * sd * N) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hR hS0)
  have hsR' : ‖sR'‖ ≤ S * (ρn * P * N) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hR' hS0)
  have hnear : m0 * N ≤ ‖sR‖ := by
    have h := (hS.norm_le_symbol_sum_of_near_seed (a x) firstRepBasePointAtOne (by simpa using hS.constant_pos.le)).1
    have hs : sR = ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a x i) firstRepBasePointAtOne) := by simp [sR, R, principalSymbol]
    rwa [hs]
  have hm0 := hS.constant_pos
  have t1 : m0 ^ 2 * N ^ 2 ≤ ‖sR‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hnear 2
  have t2 : |⟪sR', sR⟫| ≤ (S ^ 2 * ρn ^ 2 * sd) * P * N ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖sR'‖ * ‖sR‖ ≤ (S * (ρn * P * N)) * (S * (ρn * sd * N)) :=
          mul_le_mul hsR' hsR (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hpin := hS.sq_norm_le_sum_inner_polarizedMomentMap (φ x) hv
  rw [Fin.sum_univ_three] at hpin
  change m0 * P ^ 2 ≤ _ at hpin
  have t3 : ∀ b, |⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap b (φ x) (φ x)), bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne (φ x)⟫| ≤
      (‖InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings‖ * momentMapNormSum ^ 2 * sd) * P ^ 3 := by
    intro b
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 : ‖InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap b (φ x) (φ x))‖ ≤ ‖InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings‖ * (momentMapNormSum * P * P) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (norm_polarizedMomentMap_le b _ _) (norm_nonneg _))
    calc _ ≤ (‖InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings‖ * (momentMapNormSum * P * P)) * (momentMapNormSum * sd * P) :=
          mul_le_mul h1 (norm_polarizedMomentMap_le b _ _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have habs_inner : ∀ b, |⟪selfDualComponents RankTwoGaugeAlgebra (fieldStrengthQuadraticPart (a x)) b, bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne (φ x)⟫| ≤
      (‖selfDualComponents RankTwoGaugeAlgebra‖ * ‖InfinitesimalGaugeAlgebra.bracket (r := 2) (s := 2)‖ * momentMapNormSum * sd) * P * N ^ 2 := by
    intro b
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 : ‖selfDualComponents RankTwoGaugeAlgebra (fieldStrengthQuadraticPart (a x)) b‖ ≤ ‖selfDualComponents RankTwoGaugeAlgebra‖ * (‖InfinitesimalGaugeAlgebra.bracket (r := 2) (s := 2)‖ * N * N) :=
      (PiLp.norm_apply_le _ b).trans ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_fieldStrengthQuadraticPart_le _) (norm_nonneg _)))
    calc _ ≤ (‖selfDualComponents RankTwoGaugeAlgebra‖ * (‖InfinitesimalGaugeAlgebra.bracket (r := 2) (s := 2)‖ * N * N)) * (momentMapNormSum * sd * P) :=
          mul_le_mul h1 (norm_polarizedMomentMap_le b _ _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have t5 : ∀ b, |bifundamentalDoubletFirstRep.currentDivergenceError b (e.connectionFormJKPart x) R (φ x)| + |bifundamentalDoubletFirstRep.currentDivergenceError b (e.connectionFormJKPart x) R' firstRepBasePointAtOne| ≤
      16 * ρn * sd * (N * (‖e.connectionFormJKPart x‖ * P)) := by
    intro b
    have h1 := (hW.algebraic_identities R (φ x) hV).2.2.2.2.1 b (e.connectionFormJKPart x)
    have h2 := (hW.algebraic_identities R' firstRepBasePointAtOne hV).2.2.2.2.1 b (e.connectionFormJKPart x)
    have hk := norm_nonneg (e.connectionFormJKPart x)
    have e1 : 8 * ‖e.connectionFormJKPart x‖ * ‖R‖ * P ≤ 8 * ‖e.connectionFormJKPart x‖ * (ρn * sd * N) * P := by gcongr
    have e2 : 8 * ‖e.connectionFormJKPart x‖ * ‖R'‖ * sd ≤ 8 * ‖e.connectionFormJKPart x‖ * (ρn * P * N) * sd := by gcongr
    linarith
  have t6 : |⟪complexStructure (quarterComplexGradient e f x), bifundamentalDoubletFirstRep.selfDualCurrent 1 R (φ x) + bifundamentalDoubletFirstRep.selfDualCurrent 2 R (φ x)⟫| ≤
      16 * ‖leftRightMulCLM (imaginaryUnits 0) 1‖ * selfDualCoeffAbsSum * (N * (‖quarterComplexGradient e f x‖ * polarizedMomentMapJKNorm (φ x))) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hu : ‖complexStructure (quarterComplexGradient e f x)‖ ≤ ‖leftRightMulCLM (imaginaryUnits 0) 1‖ * ‖quarterComplexGradient e f x‖ := ContinuousLinearMap.le_opNorm _ _
    have hm := norm_polarizedMomentMap_le_polarizedMomentMapJKNorm (φ x)
    have j1 := norm_selfDualCurrent_le 1 (a x) (φ x)
    have j2 := norm_selfDualCurrent_le 2 (a x) (φ x)
    have hJ : ‖bifundamentalDoubletFirstRep.selfDualCurrent 1 R (φ x) + bifundamentalDoubletFirstRep.selfDualCurrent 2 R (φ x)‖ ≤ 16 * selfDualCoeffAbsSum * polarizedMomentMapJKNorm (φ x) * N := by
      refine (norm_add_le _ _).trans ?_
      have k1 : 8 * selfDualCoeffAbsSum * ‖bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne (φ x)‖ * N ≤ 8 * selfDualCoeffAbsSum * polarizedMomentMapJKNorm (φ x) * N := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm.1 (by positivity : (0:ℝ) ≤ 8 * selfDualCoeffAbsSum)) hN
        linarith
      have k2 : 8 * selfDualCoeffAbsSum * ‖bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne (φ x)‖ * N ≤ 8 * selfDualCoeffAbsSum * polarizedMomentMapJKNorm (φ x) * N := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm.2 (by positivity : (0:ℝ) ≤ 8 * selfDualCoeffAbsSum)) hN
        linarith
      linarith
    calc _ ≤ (‖leftRightMulCLM (imaginaryUnits 0) 1‖ * ‖quarterComplexGradient e f x‖) * (16 * selfDualCoeffAbsSum * polarizedMomentMapJKNorm (φ x) * N) :=
          mul_le_mul hu hJ (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have l2 := sq_nonneg (lam x)
  have p1 := mul_le_mul_of_nonneg_left hpin l2
  have p3 : ∀ b, -((‖InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings‖ * momentMapNormSum ^ 2 * sd) * P ^ 3) ≤
      ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap b (φ x) (φ x)), bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne (φ x)⟫ := fun b => (abs_le.mp (t3 b)).1
  have q0 := mul_le_mul_of_nonneg_left (p3 0) l2
  have q1 := mul_le_mul_of_nonneg_left (p3 1) l2
  have q2 := mul_le_mul_of_nonneg_left (p3 2) l2
  have r0 := (abs_le.mp (habs_inner 0)).2
  have r1 := (abs_le.mp (habs_inner 1)).2
  have r2 := (abs_le.mp (habs_inner 2)).2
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
  have u2 := (abs_le.mp t2).1
  simp only [smul_eq_mul] at hkey
  linarith

end PerturbedCurrentDivergence
end MonopoleEquations
