import MonopoleEquations.RadialAndCylinderGauges.SumOfSquaresSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SpinorCurrentSumOfSquares
open PlanarFieldEquations

theorem smul_add_fderiv_log_eq_fderiv_smul_add_bracket {p : ℂ → ℝ} {f : ℂ → GaugeAlgebra} {z : ℂ} (B : GaugeAlgebra) (v : ℂ) (hp : DifferentiableAt ℝ p z)
    (hp0 : p z ≠ 0) (hf : DifferentiableAt ℝ f z) :
    p z • (fderiv ℝ f z v + InfinitesimalGaugeAlgebra.bracket B (f z) + fderiv ℝ (fun y => Real.log (p y)) z v • f z) =
      fderiv ℝ (fun y => p y • f y) z v + InfinitesimalGaugeAlgebra.bracket B (p z • f z) := by
  rw [fderiv_smul_apply hp hf, fderiv_log_apply hp hp0, map_smul]
  have : p z * (fderiv ℝ p z v / p z) = fderiv ℝ p z v := by field_simp
  rw [smul_add, smul_add, smul_smul, this]; abel

theorem fieldEquations_fst (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) (a : Fin 3) :
    (fieldEquations t m c z).fst a = selfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z) a - scaledPolarizedMomentMap t (spinorField c z) (spinorField c z) a := by
  show (bifundamentalDoubletFirstRep.curvatureResidual t m.orthonormalFrame (liftedPotential c) (liftedSpinor c) (complexEmbedding z)) a = _
  simp only [QuaternionicRepresentation.curvatureResidual, liftedSpinor, complexCoord_complexEmbedding, PiLp.sub_apply, QuaternionicRepresentation.scaledMomentMap, scaledPolarizedMomentMap]
  rfl

theorem normSq_selfDual_sub_antiSelfDual_mul_volumeDensity [Fact FieldEquationsCoordFormulas] (t : GaugeFactor 2 2 → ℝ) {m : WarpedMetric} {U : Set ℂ} {c : ℂ → FieldSpace} (hm : m.IsSmoothPositiveOn U)
    (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U) :
    (couplingWeightedNormSq t (selfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z)) - couplingWeightedNormSq t (antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z))) * m.volumeDensity z =
    4 * (couplingWeightedInner t (adjointCovDerivRe m c (weightedFirstFiberPotential m c) z) (adjointCovDerivIm m c (weightedSecondFiberPotential m c) z) - couplingWeightedInner t (adjointCovDerivIm m c (weightedFirstFiberPotential m c) z) (adjointCovDerivRe m c (weightedSecondFiberPotential m c) z) +
      couplingWeightedInner t (curvatureReIm m c z) (InfinitesimalGaugeAlgebra.bracket (weightedSecondFiberPotential m c z) (weightedFirstFiberPotential m c z))) := by
  have ho := hm.isOpen
  obtain ⟨-, h0, h1, h2, h3, h4, h5, -⟩ := (Fact.out : FieldEquationsCoordFormulas) m U hm t c z hz (differentiableAt_of_contDiffOn_of_isOpen hc ho hz)
  rw [fieldEquations_fst, smul_sub] at h0 h1 h2
  rw [smul_sub, ← add_sub_assoc] at h1
  have h0' := sub_left_inj.mp h0
  have h1' := sub_left_inj.mp h1
  have h2' := sub_left_inj.mp h2
  set s := Real.exp (m.logConformalFactor z) with hs_def
  have hs : s ≠ 0 := (Real.exp_pos _).ne'
  have hs2 : Real.exp (2 * m.logConformalFactor z) = s ^ 2 := by rw [hs_def, sq, ← Real.exp_add]; ring_nf
  rw [hs2] at h1' h4
  set F := selfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z)
  set G := antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z)
  have d0 := sq_mul_couplingWeightedInner_sub_eq_four_mul t hs h0' h3
  have d1 := sq_mul_couplingWeightedInner_sub_eq_four_mul t (pow_ne_zero 2 hs) h1' h4
  rw [couplingWeightedInner_smul_right] at d1
  have d1' : s ^ 2 * (couplingWeightedInner t (F 1) (F 1) - couplingWeightedInner t (G 1) (G 1)) = 4 * couplingWeightedInner t (curvatureReIm m c z) (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (firstFiberPotential c z)) :=
    mul_left_cancel₀ (pow_ne_zero 2 hs) (by linear_combination d1)
  have d2 := sq_mul_couplingWeightedInner_sub_eq_four_mul t hs (u := curvatureReSecondFiber m c z) (v := -curvatureImFirstFiber m c z) (by rw [h2', sub_eq_add_neg])
    (by rw [h5, sub_neg_eq_add])
  rw [couplingWeightedInner_neg_right] at d2
  have hP0 : m.firstFiberWarp z ≠ 0 := (hm.fiberWarps_pos z hz).1.ne'
  have hQ0 : m.secondFiberWarp z ≠ 0 := (hm.fiberWarps_pos z hz).2.ne'
  have hPd := differentiableAt_of_contDiffOn_of_isOpen hm.contDiffOn_firstFiberWarp ho hz
  have hQd := differentiableAt_of_contDiffOn_of_isOpen hm.contDiffOn_secondFiberWarp ho hz
  have ha1 := differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_fst_apply hc 1) ho hz
  have ha3 := differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_fst_apply hc 3) ho hz
  have R1 : m.firstFiberWarp z • curvatureReFirstFiber m c z = adjointCovDerivRe m c (weightedFirstFiberPotential m c) z := smul_add_fderiv_log_eq_fderiv_smul_add_bracket (potentialRe m c z) 1 hPd hP0 ha1
  have R2 : m.secondFiberWarp z • curvatureImSecondFiber m c z = adjointCovDerivIm m c (weightedSecondFiberPotential m c) z := smul_add_fderiv_log_eq_fderiv_smul_add_bracket (potentialIm m c z) Complex.I hQd hQ0 ha3
  have R3 : m.secondFiberWarp z • curvatureReSecondFiber m c z = adjointCovDerivRe m c (weightedSecondFiberPotential m c) z := smul_add_fderiv_log_eq_fderiv_smul_add_bracket (potentialRe m c z) 1 hQd hQ0 ha3
  have R4 : m.firstFiberWarp z • curvatureImFirstFiber m c z = adjointCovDerivIm m c (weightedFirstFiberPotential m c) z := smul_add_fderiv_log_eq_fderiv_smul_add_bracket (potentialIm m c z) Complex.I hPd hP0 ha1
  have hA : couplingWeightedInner t (adjointCovDerivRe m c (weightedFirstFiberPotential m c) z) (adjointCovDerivIm m c (weightedSecondFiberPotential m c) z) = m.firstFiberWarp z * m.secondFiberWarp z * couplingWeightedInner t (curvatureReFirstFiber m c z) (curvatureImSecondFiber m c z) := by
    rw [← R1, ← R2, couplingWeightedInner_smul_left, couplingWeightedInner_smul_right]; ring
  have hB : couplingWeightedInner t (adjointCovDerivIm m c (weightedFirstFiberPotential m c) z) (adjointCovDerivRe m c (weightedSecondFiberPotential m c) z) = m.firstFiberWarp z * m.secondFiberWarp z * couplingWeightedInner t (curvatureReSecondFiber m c z) (curvatureImFirstFiber m c z) := by
    rw [← R3, ← R4, couplingWeightedInner_smul_left, couplingWeightedInner_smul_right, couplingWeightedInner_comm t (curvatureImFirstFiber m c z)]; ring
  have hC : couplingWeightedInner t (curvatureReIm m c z) (InfinitesimalGaugeAlgebra.bracket (weightedSecondFiberPotential m c z) (weightedFirstFiberPotential m c z)) =
      m.firstFiberWarp z * m.secondFiberWarp z * couplingWeightedInner t (curvatureReIm m c z) (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (firstFiberPotential c z)) := by
    show couplingWeightedInner t (curvatureReIm m c z) (InfinitesimalGaugeAlgebra.bracket (m.secondFiberWarp z • secondFiberPotential c z) (m.firstFiberWarp z • firstFiberPotential c z)) = _
    rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, couplingWeightedInner_smul_right, couplingWeightedInner_smul_right]; ring
  have hvol : m.volumeDensity z = s ^ 2 * (m.firstFiberWarp z * m.secondFiberWarp z) := by
    rw [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, hs2]
  rw [couplingWeightedNormSq_eq_sum, couplingWeightedNormSq_eq_sum, Fin.sum_univ_three, Fin.sum_univ_three, hvol, hA, hB, hC]
  linear_combination (m.firstFiberWarp z * m.secondFiberWarp z) * d0 + (m.firstFiberWarp z * m.secondFiberWarp z) * d1' + (m.firstFiberWarp z * m.secondFiberWarp z) * d2
end SpinorCurrentSumOfSquares
end MonopoleEquations
