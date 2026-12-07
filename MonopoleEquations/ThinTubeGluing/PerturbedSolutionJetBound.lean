import MonopoleEquations.ThinTubeGluing.FieldSmoothnessJetNorm
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace LocalJetEnergyBound

theorem jetNormSq_zero_le_of_isPerturbedSolution (K : ℝ) : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ (D : LocalConfiguration 2 2 RepresentationSpace) (NF : Fin 3 → RealFourSpace × RepresentationSpace → InfinitesimalGaugeAlgebra 2 2)
    (ND : RealFourSpace × RepresentationSpace → RepresentationSpace) (d : ℕ), 1 ≤ d → D.IsPerturbedSolution bifundamentalDoubletFirstRep firstRepCouplings NF ND d K → ∀ y ∈ D.domain,
    D.jetNormSq bifundamentalDoubletFirstRep 0 y ≤ B0 + 2 * (‖covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor y‖ ^ 2 + ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2) := by
  obtain ⟨Kμ, hKμ, hμ⟩ := exists_norm_sq_scaledMomentMap_le bifundamentalDoubletFirstRep firstRepCouplings
  set S := 3 * K ^ 3 / 4 * quaternionBasisProductNormSum with hS
  refine ⟨6 * K ^ 2 + 2 * Kμ * K ^ 4 + 8 * (‖bifundamentalDoubletFirstRep.quaternionMul‖ * S * K) ^ 2, by positivity, ?_⟩
  intro D NF ND d hd h y hy
  have hΦ := h.norm_spinor_le y hy
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hΦ
  have hN : ∀ a, ‖NF a (y, D.spinor y)‖ ≤ K := fun a => by
    have := (h.curvatureNonlinearity_bounded a).norm_iteratedFDeriv_le 0 (Nat.zero_le _) y hy (D.spinor y) hΦ
    simpa [norm_iteratedFDeriv_zero] using this
  have hsw : ‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings D.frame D.potential D.spinor y‖ ^ 2 ≤ 3 * K ^ 2 := by
    rw [piLp_norm_sq_eq_sum, Fin.sum_univ_three]
    have : ∀ a, ‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings D.frame D.potential D.spinor y a‖ ^ 2 ≤ K ^ 2 := fun a => by
      have e1 : bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings D.frame D.potential D.spinor y a = NF a (y, D.spinor y) := h.curvatureResidual_eq a y hy
      rw [e1]; exact pow_le_pow_left₀ (norm_nonneg _) (hN a) 2
    linarith [this 0, this 1, this 2]
  have htm : ‖bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (D.spinor y) (D.spinor y)‖ ^ 2 ≤ Kμ * K ^ 4 := by
    refine (hμ _).trans (mul_le_mul_of_nonneg_left ?_ hKμ)
    exact pow_le_pow_left₀ (norm_nonneg _) hΦ 4
  have hfP : ‖selfDualFieldStrength D.frame D.potential y‖ ^ 2 ≤ 6 * K ^ 2 + 2 * Kμ * K ^ 4 := by
    have e2 : selfDualFieldStrength D.frame D.potential y = bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings D.frame D.potential D.spinor y + bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (D.spinor y) (D.spinor y) := by
      simp [QuaternionicRepresentation.curvatureResidual]
    rw [e2]
    have h3 := norm_add_le (bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings D.frame D.potential D.spinor y) (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (D.spinor y) (D.spinor y))
    have h4 : ‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings D.frame D.potential D.spinor y + bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (D.spinor y) (D.spinor y)‖ ^ 2 ≤
        (‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings D.frame D.potential D.spinor y‖ + ‖bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (D.spinor y) (D.spinor y)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg (‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings D.frame D.potential D.spinor y‖ - ‖bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (D.spinor y) (D.spinor y)‖)]
  have hfr : FrameBoundedOn D.frame D.domain 1 K := frameBoundedOn_mono h.frameBoundedOn subset_rfl hd le_rfl
  have hsp : ∑ i, (‖bifundamentalDoubletFirstRep.quaternionMul‖ * ‖D.frame.selfDualConnectionForm y i‖ * ‖D.spinor y‖) ^ 2 ≤ 4 * (‖bifundamentalDoubletFirstRep.quaternionMul‖ * S * K) ^ 2 := by
    have : ∀ i, (‖bifundamentalDoubletFirstRep.quaternionMul‖ * ‖D.frame.selfDualConnectionForm y i‖ * ‖D.spinor y‖) ^ 2 ≤ (‖bifundamentalDoubletFirstRep.quaternionMul‖ * S * K) ^ 2 := fun i => by
      have hs := norm_selfDualConnectionForm_le h.isSmooth.frame_isSmoothOn hy hfr i
      have h5 : ‖bifundamentalDoubletFirstRep.quaternionMul‖ * ‖D.frame.selfDualConnectionForm y i‖ * ‖D.spinor y‖ ≤ ‖bifundamentalDoubletFirstRep.quaternionMul‖ * S * K :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs (norm_nonneg _)) hΦ (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hs))
      exact pow_le_pow_left₀ (by positivity) h5 2
    rw [Fin.sum_univ_four]; linarith [this 0, this 1, this 2, this 3]
  have hj := jetNormSq_zero_le bifundamentalDoubletFirstRep D y
  nlinarith [sq_nonneg ‖antiSelfDualFieldStrength D.frame D.potential y‖]

end LocalJetEnergyBound
end MonopoleEquations
