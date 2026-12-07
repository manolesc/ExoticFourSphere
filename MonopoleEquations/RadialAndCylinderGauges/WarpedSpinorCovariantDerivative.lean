import MonopoleEquations.RadialAndCylinderGauges.WarpedFieldStrengthComponents
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace WarpedFieldEquations
open PlanarFieldEquations

theorem quaternionMul_quaternionMul (a b : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.quaternionMul b v) = bifundamentalDoubletFirstRep.quaternionMul (a * b) v := by
  rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_mul]; rfl
theorem quaternionMul_one (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul 1 v = v := by rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one]; rfl
theorem imaginaryUnits_zero_mul_self : imaginaryUnits 0 * imaginaryUnits 0 = -1 := by ext <;> simp [imaginaryUnits, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
theorem imaginaryUnits_one_mul_self : imaginaryUnits 1 * imaginaryUnits 1 = -1 := by ext <;> simp [imaginaryUnits, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
theorem imaginaryUnits_two_mul_self : imaginaryUnits 2 * imaginaryUnits 2 = -1 := by ext <;> simp [imaginaryUnits, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
theorem imaginaryUnits_zero_mul_two : imaginaryUnits 0 * imaginaryUnits 2 = -imaginaryUnits 1 := by ext <;> simp [imaginaryUnits, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
theorem imaginaryUnits_two_mul_zero : imaginaryUnits 2 * imaginaryUnits 0 = imaginaryUnits 1 := by ext <;> simp [imaginaryUnits, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
theorem star_quaternionBasis_zero : star (quaternionBasis 0) = 1 := by ext <;> simp [imaginaryUnits, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
theorem star_quaternionBasis_one : star (quaternionBasis 1) = -imaginaryUnits 0 := by ext <;> simp [imaginaryUnits, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
theorem star_quaternionBasis_two : star (quaternionBasis 2) = -imaginaryUnits 1 := by ext <;> simp [imaginaryUnits, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
theorem star_quaternionBasis_three : star (quaternionBasis 3) = -imaginaryUnits 2 := by ext <;> simp [imaginaryUnits, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]

variable {m : WarpedMetric} {U : Set ℂ} {z : ℂ} (hm : m.IsSmoothPositiveOn U) (hz : z ∈ U)
include hm hz

theorem derivAlong_logConformalWarpProduct : derivAlongReal (logConformalWarpProduct m) z = derivAlongReal m.logConformalFactor z + derivAlongReal (logFirstFiberWarp m) z + derivAlongReal (logSecondFiberWarp m) z ∧
    derivAlongImag (logConformalWarpProduct m) z = derivAlongImag m.logConformalFactor z + derivAlongImag (logFirstFiberWarp m) z + derivAlongImag (logSecondFiberWarp m) z := by
  have hσ : DifferentiableAt ℝ m.logConformalFactor z := differentiableAt_of_contDiffOn_of_isOpen hm.contDiffOn_logConformalFactor hm.isOpen hz
  have hlP : DifferentiableAt ℝ (logFirstFiberWarp m) z :=
    show DifferentiableAt ℝ (fun w => Real.log (m.firstFiberWarp w)) z from
      (differentiableAt_of_contDiffOn_of_isOpen hm.contDiffOn_firstFiberWarp hm.isOpen hz).log (hm.fiberWarps_pos z hz).1.ne'
  have hlQ : DifferentiableAt ℝ (logSecondFiberWarp m) z :=
    show DifferentiableAt ℝ (fun w => Real.log (m.secondFiberWarp w)) z from
      (differentiableAt_of_contDiffOn_of_isOpen hm.contDiffOn_secondFiberWarp hm.isOpen hz).log (hm.fiberWarps_pos z hz).2.ne'
  have heq : logConformalWarpProduct m =ᶠ[𝓝 z] fun w => m.logConformalFactor w + logFirstFiberWarp m w + logSecondFiberWarp m w := by
    filter_upwards [hm.isOpen.mem_nhds hz] with w hw
    simp only [logConformalWarpProduct, logFirstFiberWarp, logSecondFiberWarp, WarpedMetric.fiberWarpProduct]
    rw [Real.log_mul (hm.fiberWarps_pos w hw).1.ne' (hm.fiberWarps_pos w hw).2.ne']; ring
  have hd := ((hσ.hasFDerivAt.add hlP.hasFDerivAt).add hlQ.hasFDerivAt).fderiv
  unfold derivAlongReal derivAlongImag
  rw [heq.fderiv_eq, show (fun w => m.logConformalFactor w + logFirstFiberWarp m w + logSecondFiberWarp m w) = m.logConformalFactor + logFirstFiberWarp m + logSecondFiberWarp m from rfl, hd]
  simp

variable [Fact WarpedFrameFormulas] {c : ℂ → FieldSpace} {f : ℂ → MatterSpace} (hf : DifferentiableAt ℝ f z)
include hf

theorem exp_smul_spinorCovariantDeriv_zero : Real.exp (m.logConformalFactor z) • spinorCovariantDeriv m c f z 0 = matterCovDerivRe m c f z - (derivAlongImag m.logConformalFactor z / 2) • imaginaryUnitAction 1 (f z) := by
  have h := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz f hf
  have hs : Real.exp (m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  simp only [spinorCovariantDeriv, covariantDeriv, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, liftedPotential, complexCoord_complexEmbedding, PiLp.toLp_apply]
  rw [h.1, orthonormalFrame_selfDualConnectionForm_complexEmbedding hm hz]
  simp [matterCovDerivRe, potentialRe, imaginaryUnitAction, map_smul, Real.exp_neg, smul_smul]
  all_goals (match_scalars <;> field_simp)

theorem exp_smul_spinorCovariantDeriv_two : Real.exp (m.logConformalFactor z) • spinorCovariantDeriv m c f z 2 = matterCovDerivIm m c f z + (derivAlongReal m.logConformalFactor z / 2) • imaginaryUnitAction 1 (f z) := by
  have h := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz f hf
  have hs : Real.exp (m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  simp only [spinorCovariantDeriv, covariantDeriv, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, liftedPotential, complexCoord_complexEmbedding, PiLp.toLp_apply]
  rw [h.2.2.1, orthonormalFrame_selfDualConnectionForm_complexEmbedding hm hz]
  simp [matterCovDerivIm, potentialIm, imaginaryUnitAction, map_smul, Real.exp_neg, smul_smul]
  all_goals (match_scalars <;> field_simp)

theorem spinorCovariantDeriv_one : spinorCovariantDeriv m c f z 1 = infinitesimalRepresentation (firstFiberPotential c z) (f z) +
      (Real.exp (-m.logConformalFactor z) / 2) • (derivAlongReal (logFirstFiberWarp m) z • imaginaryUnitAction 0 (f z) - derivAlongImag (logFirstFiberWarp m) z • imaginaryUnitAction 2 (f z)) := by
  have h := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz f hf
  simp only [spinorCovariantDeriv, covariantDeriv, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, liftedPotential, complexCoord_complexEmbedding, PiLp.toLp_apply]
  rw [h.2.1, orthonormalFrame_selfDualConnectionForm_complexEmbedding hm hz]
  simp [imaginaryUnitAction, firstFiberPotential, map_smul, map_sub]
  all_goals abel

theorem spinorCovariantDeriv_three : spinorCovariantDeriv m c f z 3 = infinitesimalRepresentation (secondFiberPotential c z) (f z) +
      (Real.exp (-m.logConformalFactor z) / 2) • (derivAlongImag (logSecondFiberWarp m) z • imaginaryUnitAction 0 (f z) + derivAlongReal (logSecondFiberWarp m) z • imaginaryUnitAction 2 (f z)) := by
  have h := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz f hf
  simp only [spinorCovariantDeriv, covariantDeriv, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, liftedPotential, complexCoord_complexEmbedding, PiLp.toLp_apply]
  rw [h.2.2.2, orthonormalFrame_selfDualConnectionForm_complexEmbedding hm hz]
  simp [imaginaryUnitAction, secondFiberPotential, map_smul, map_add]
  all_goals abel

theorem exp_smul_chiralOperator_eq_scaledChiralOperator : Real.exp (m.logConformalFactor z) • bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (fun x => f (planeComplexCoord x)) (complexEmbedding z) = scaledChiralOperator m c f z := by
  have hD : bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (fun x => f (planeComplexCoord x)) (complexEmbedding z) = ∑ i, bifundamentalDoubletFirstRep.symbol i (spinorCovariantDeriv m c f z i) := rfl
  have hs : Real.exp (m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  have e0 := exp_smul_spinorCovariantDeriv_zero hm hz hf (c := c)
  have e2 := exp_smul_spinorCovariantDeriv_two hm hz hf (c := c)
  rw [hD, Fin.sum_univ_four, smul_add, smul_add, smul_add]
  simp only [QuaternionicRepresentation.symbol, star_quaternionBasis_zero, star_quaternionBasis_one, star_quaternionBasis_two, star_quaternionBasis_three, map_neg, ContinuousLinearMap.neg_apply, smul_neg, ← map_smul, e0, e2]
  rw [spinorCovariantDeriv_one hm hz hf, spinorCovariantDeriv_three hm hz hf, scaledChiralOperator, (derivAlong_logConformalWarpProduct hm hz).1, (derivAlong_logConformalWarpProduct hm hz).2]
  simp [imaginaryUnitAction, map_smul, map_add, map_sub, quaternionMul_quaternionMul, quaternionMul_one, imaginaryUnits_zero_mul_self, imaginaryUnits_one_mul_self, imaginaryUnits_two_mul_self, imaginaryUnits_zero_mul_two, imaginaryUnits_two_mul_zero, Real.exp_neg, smul_smul]
  all_goals (match_scalars <;> field_simp <;> ring)

end WarpedFieldEquations
end MonopoleEquations
