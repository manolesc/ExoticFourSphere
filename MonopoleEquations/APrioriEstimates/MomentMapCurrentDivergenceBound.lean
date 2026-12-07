import MonopoleEquations.APrioriEstimates.MomentMapBasePointExpansion
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace PerturbationNonlinearCurrent

theorem momentMapJKNorm_sq_le_currentDivergence (hW : SelfDualCurrentIdentities) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hmu : ∀ b : Fin 3, b ≠ 0 → bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne firstRepBasePointAtOne = 0)
    (B : CotangentTensor RepresentationSpace) (a : CotangentTensor RankTwoGaugeAlgebra) (φ : RepresentationSpace) (κ : CotangentTensor ℍ) (ph : SelfDualTensor ℝ) (lam w : ℝ) (hφ : ‖φ‖ ≤ 1) (hw : 0 ≤ w)
    (hs : principalSymbol bifundamentalDoubletFirstRep.symbol (B + infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) = 0) :
    w * (1 * lam ^ 2 * polarizedMomentMapJKNorm φ ^ 2) ≤
      w * (bifundamentalDoubletFirstRep.selfDualQuadraticForm 1 (B + infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) + bifundamentalDoubletFirstRep.selfDualQuadraticForm 2 (B + infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) +
        ⟪ph 1 • diagonalImagUnit + lam ^ 2 • (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + φ) (firstRepBasePointAtOne + φ) 1 - unitSelfDualI 1 • diagonalImagUnit), bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) 1⟫ +
        ⟪ph 2 • diagonalImagUnit + lam ^ 2 • (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + φ) (firstRepBasePointAtOne + φ) 2 - unitSelfDualI 2 • diagonalImagUnit), bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) 2⟫ +
        bifundamentalDoubletFirstRep.currentDivergenceError 1 κ (B + infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ) + bifundamentalDoubletFirstRep.currentDivergenceError 2 κ (B + infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ)) -
      1 / 2 * (w * (bifundamentalDoubletFirstRep.selfDualQuadraticForm 1 B + bifundamentalDoubletFirstRep.selfDualQuadraticForm 2 B + ⟪ph 1 • diagonalImagUnit, bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) 1⟫ +
          ⟪ph 2 • diagonalImagUnit, bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) 2⟫ + bifundamentalDoubletFirstRep.currentDivergenceError 1 κ B (firstRepBasePointAtOne + φ) + bifundamentalDoubletFirstRep.currentDivergenceError 2 κ B (firstRepBasePointAtOne + φ)) -
        w * (bifundamentalDoubletFirstRep.selfDualQuadraticForm 1 (-B) + bifundamentalDoubletFirstRep.selfDualQuadraticForm 2 (-B) + ⟪ph 1 • diagonalImagUnit, bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne - φ) 1⟫ +
          ⟪ph 2 • diagonalImagUnit, bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne - φ) 2⟫ + bifundamentalDoubletFirstRep.currentDivergenceError 1 κ (-B) (firstRepBasePointAtOne - φ) + bifundamentalDoubletFirstRep.currentDivergenceError 2 κ (-B) (firstRepBasePointAtOne - φ))) +
      combinedBoundConstant * w * (lam ^ 2 * ‖φ‖ ^ 4 + (|ph 1| + |ph 2|) * ‖φ‖ ^ 2 + ‖κ‖ * (‖a‖ + ‖B‖ * ‖φ‖)) := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have hT : 0 ≤ bifundamentalDoubletFirstRep.selfDualQuadraticForm 1 (B + infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) + bifundamentalDoubletFirstRep.selfDualQuadraticForm 2 (B + infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) := by
    obtain ⟨h1, h2, -⟩ := hW.algebraic_identities (B + infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ) hV
    rw [hs, norm_zero, Fin.sum_univ_three] at h1
    have := antiholomorphicPartNormSq_nonneg bifundamentalDoubletFirstRep (B + infinitesimalActionComponents a (firstRepBasePointAtOne + φ))
    have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    linarith
  have hTn : ∀ b, bifundamentalDoubletFirstRep.selfDualQuadraticForm b (-B) = bifundamentalDoubletFirstRep.selfDualQuadraticForm b B := fun b => selfDualQuadraticForm_neg bifundamentalDoubletFirstRep b B
  have hF : ∀ b : Fin 3, b ≠ 0 →
      ⟪ph b • diagonalImagUnit + lam ^ 2 • (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + φ) (firstRepBasePointAtOne + φ) b - unitSelfDualI b • diagonalImagUnit), bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) b⟫ =
      2 * (ph b * ⟪diagonalImagUnit, bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne φ⟫) + ph b * ⟪diagonalImagUnit, bifundamentalDoubletFirstRep.polarizedMomentMap b φ φ⟫ +
        lam ^ 2 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) b), bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) b⟫ := by
    intro b hb
    rw [unitSelfDualI_eq_zero_of_ne_zero b hb, zero_smul, sub_zero, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have : bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + φ) (firstRepBasePointAtOne + φ) b = InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) b) := rfl
    rw [this]
    conv_lhs => rw [show ⟪diagonalImagUnit, bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) b⟫ = 2 * ⟪diagonalImagUnit, bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne φ⟫ + ⟪diagonalImagUnit, bifundamentalDoubletFirstRep.polarizedMomentMap b φ φ⟫ by
      rw [momentMap_basePoint_add hV hmu b hb, inner_add_right, real_inner_smul_right]]
    ring
  have hY : ∀ b : Fin 3, b ≠ 0 → ⟪ph b • diagonalImagUnit, bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) b⟫ =
      2 * (ph b * ⟪diagonalImagUnit, bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne φ⟫) + ph b * ⟪diagonalImagUnit, bifundamentalDoubletFirstRep.polarizedMomentMap b φ φ⟫ := by
    intro b hb
    rw [real_inner_smul_left, momentMap_basePoint_add hV hmu b hb, inner_add_right, real_inner_smul_right]; ring
  have hZ : ∀ b : Fin 3, b ≠ 0 → ⟪ph b • diagonalImagUnit, bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne - φ) b⟫ =
      -(2 * (ph b * ⟪diagonalImagUnit, bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne φ⟫)) + ph b * ⟪diagonalImagUnit, bifundamentalDoubletFirstRep.polarizedMomentMap b φ φ⟫ := by
    intro b hb
    rw [real_inner_smul_left, momentMap_basePoint_sub hV hmu b hb, inner_add_right, inner_neg_right, real_inner_smul_right]; ring
  have hE1 : ∀ b, bifundamentalDoubletFirstRep.currentDivergenceError b κ (B + infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ) = bifundamentalDoubletFirstRep.currentDivergenceError b κ B firstRepBasePointAtOne + bifundamentalDoubletFirstRep.currentDivergenceError b κ B φ +
      bifundamentalDoubletFirstRep.currentDivergenceError b κ (infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ) := fun b => by
    rw [currentDivergenceError_add_left, currentDivergenceError_add_right bifundamentalDoubletFirstRep b κ B firstRepBasePointAtOne φ]
  have hE2 : ∀ b, bifundamentalDoubletFirstRep.currentDivergenceError b κ B (firstRepBasePointAtOne + φ) = bifundamentalDoubletFirstRep.currentDivergenceError b κ B firstRepBasePointAtOne + bifundamentalDoubletFirstRep.currentDivergenceError b κ B φ := fun b =>
    currentDivergenceError_add_right bifundamentalDoubletFirstRep b κ B firstRepBasePointAtOne φ
  have hE3 : ∀ b, bifundamentalDoubletFirstRep.currentDivergenceError b κ (-B) (firstRepBasePointAtOne - φ) = -bifundamentalDoubletFirstRep.currentDivergenceError b κ B firstRepBasePointAtOne + bifundamentalDoubletFirstRep.currentDivergenceError b κ B φ := fun b => by
    rw [currentDivergenceError_neg_left, currentDivergenceError_sub_right]; ring
  rw [hF 1 h10, hF 2 h20, hY 1 h10, hY 2 h20, hZ 1 h10, hZ 2 h20, hE1, hE1, hE2, hE2, hE3, hE3, hTn, hTn]
  have hC := polarizedMomentMapNormSum_nonneg
  have hv : ∀ b : Fin 3, b ≠ 0 → ‖bifundamentalDoubletFirstRep.polarizedMomentMap b φ φ‖ ≤ polarizedMomentMapNormSum * ‖φ‖ ^ 2 := fun b hb =>
    (norm_polarizedMomentMap_le b hb φ φ).trans (le_of_eq (by ring))
  have hS : ∀ b : Fin 3, b ≠ 0 → lam ^ 2 * ‖bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne φ‖ ^ 2 ≤
      lam ^ 2 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) b), bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) b⟫ + lam ^ 2 * (polarizedMomentMapNormSum * ‖φ‖ ^ 2) ^ 2 / 2 := by
    intro b hb
    have h1 := norm_sq_div_two_le_inner_couplingScale (bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) b)
    have h2 := two_mul_norm_sq_sub_norm_sq_le_norm_two_smul_add_sq (bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne φ) (bifundamentalDoubletFirstRep.polarizedMomentMap b φ φ)
    rw [← momentMap_basePoint_add hV hmu b hb] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hv b hb) 2
    have h4 : ‖bifundamentalDoubletFirstRep.polarizedMomentMap b firstRepBasePointAtOne φ‖ ^ 2 ≤ ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) b), bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) b⟫ +
        (polarizedMomentMapNormSum * ‖φ‖ ^ 2) ^ 2 / 2 := by linarith
    have := mul_le_mul_of_nonneg_left h4 (sq_nonneg lam)
    linarith
  have hP : ∀ b : Fin 3, b ≠ 0 → -(|ph b| * (‖diagonalImagUnit‖ * (polarizedMomentMapNormSum * ‖φ‖ ^ 2))) ≤ ph b * ⟪diagonalImagUnit, bifundamentalDoubletFirstRep.polarizedMomentMap b φ φ⟫ := by
    intro b hb
    have h1 : |ph b * ⟪diagonalImagUnit, bifundamentalDoubletFirstRep.polarizedMomentMap b φ φ⟫| ≤ |ph b| * (‖diagonalImagUnit‖ * (polarizedMomentMapNormSum * ‖φ‖ ^ 2)) := by
      rw [abs_mul]
      gcongr
      exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact hv b hb)
    linarith [neg_abs_le (ph b * ⟪diagonalImagUnit, bifundamentalDoubletFirstRep.polarizedMomentMap b φ φ⟫)]
  have hEB : ∀ b, -(8 * ‖κ‖ * ‖B‖ * ‖φ‖) ≤ bifundamentalDoubletFirstRep.currentDivergenceError b κ B φ := fun b =>
    (abs_le.1 ((hW.algebraic_identities B φ hV).2.2.2.2.1 b κ)).1
  have hΨn : ‖firstRepBasePointAtOne + φ‖ ≤ ‖firstRepBasePointAtOne‖ + 1 := (norm_add_le _ _).trans (by linarith)
  have hER : ∀ b, -(8 * ‖κ‖ * (‖bifundamentalDoubletFirstRep.infinitesimalAction‖ * (‖firstRepBasePointAtOne‖ + 1) ^ 2) * ‖a‖) ≤
      bifundamentalDoubletFirstRep.currentDivergenceError b κ (infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ) := by
    intro b
    have h1 := (abs_le.1 ((hW.algebraic_identities (infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ) hV).2.2.2.2.1 b κ)).1
    have hR := norm_infinitesimalActionComponents_le a (firstRepBasePointAtOne + φ)
    have h2 : 8 * ‖κ‖ * ‖infinitesimalActionComponents a (firstRepBasePointAtOne + φ)‖ * ‖firstRepBasePointAtOne + φ‖ ≤ 8 * ‖κ‖ * (‖bifundamentalDoubletFirstRep.infinitesimalAction‖ * (‖firstRepBasePointAtOne‖ + 1) ^ 2) * ‖a‖ :=
      calc 8 * ‖κ‖ * ‖infinitesimalActionComponents a (firstRepBasePointAtOne + φ)‖ * ‖firstRepBasePointAtOne + φ‖ ≤ 8 * ‖κ‖ * (‖bifundamentalDoubletFirstRep.infinitesimalAction‖ * ‖firstRepBasePointAtOne + φ‖ * ‖a‖) * ‖firstRepBasePointAtOne + φ‖ := by
            gcongr
        _ = 8 * ‖κ‖ * (‖bifundamentalDoubletFirstRep.infinitesimalAction‖ * ‖firstRepBasePointAtOne + φ‖ ^ 2) * ‖a‖ := by ring
        _ ≤ 8 * ‖κ‖ * (‖bifundamentalDoubletFirstRep.infinitesimalAction‖ * (‖firstRepBasePointAtOne‖ + 1) ^ 2) * ‖a‖ := by gcongr
    linarith
  have hmu23 : polarizedMomentMapJKNorm φ ^ 2 = ‖bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne φ‖ ^ 2 + ‖bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne φ‖ ^ 2 := by
    unfold polarizedMomentMapJKNorm; rw [Real.sq_sqrt (by positivity)]
  obtain ⟨hK1, hK2, hK3, -, -⟩ := combinedBoundConstant_lower_bounds
  obtain ⟨hKe1, hKe2⟩ := errorBoundConstant_lower_bounds
  have hk := norm_nonneg κ
  have hG1 := mul_le_mul_of_nonneg_right hK1 (by positivity : 0 ≤ lam ^ 2 * ‖φ‖ ^ 4)
  have hG2 := mul_le_mul_of_nonneg_right hK2 (by positivity : 0 ≤ (|ph 1| + |ph 2|) * ‖φ‖ ^ 2)
  have hG3 := mul_le_mul_of_nonneg_right hK3 (by positivity : 0 ≤ ‖κ‖ * (‖a‖ + ‖B‖ * ‖φ‖))
  have hmul := mul_le_mul_of_nonneg_right hKe1 (by positivity : 0 ≤ ‖κ‖ * ‖B‖ * ‖φ‖)
  have hG5 := mul_le_mul_of_nonneg_right hKe2 (by positivity : 0 ≤ ‖κ‖ * ‖a‖)
  have hG6 : 0 ≤ ‖diagonalImagUnit‖ * polarizedMomentMapNormSum * (|ph 1| + |ph 2|) * ‖φ‖ ^ 2 := by positivity
  have hlam : lam ^ 2 * (‖bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne φ‖ ^ 2 + ‖bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne φ‖ ^ 2) ≤
      bifundamentalDoubletFirstRep.selfDualQuadraticForm 1 (B + infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) + bifundamentalDoubletFirstRep.selfDualQuadraticForm 2 (B + infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) +
      ph 1 * ⟪diagonalImagUnit, bifundamentalDoubletFirstRep.polarizedMomentMap 1 φ φ⟫ + ph 2 * ⟪diagonalImagUnit, bifundamentalDoubletFirstRep.polarizedMomentMap 2 φ φ⟫ +
      lam ^ 2 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) 1), bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) 1⟫ +
      lam ^ 2 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) 2), bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ) 2⟫ +
      bifundamentalDoubletFirstRep.currentDivergenceError 1 κ B φ + bifundamentalDoubletFirstRep.currentDivergenceError 1 κ (infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ) +
      bifundamentalDoubletFirstRep.currentDivergenceError 2 κ B φ + bifundamentalDoubletFirstRep.currentDivergenceError 2 κ (infinitesimalActionComponents a (firstRepBasePointAtOne + φ)) (firstRepBasePointAtOne + φ) +
      combinedBoundConstant * (lam ^ 2 * ‖φ‖ ^ 4 + (|ph 1| + |ph 2|) * ‖φ‖ ^ 2 + ‖κ‖ * (‖a‖ + ‖B‖ * ‖φ‖)) := by
    nlinarith [hS 1 h10, hS 2 h20, hP 1 h10, hP 2 h20, hEB 1, hEB 2, hER 1, hER 2, abs_nonneg (ph 1),
      abs_nonneg (ph 2)]
  rw [hmu23]
  have := mul_le_mul_of_nonneg_left hlam hw
  linarith

end PerturbationNonlinearCurrent
end MonopoleEquations
