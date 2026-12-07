import MonopoleEquations.RadialAndCylinderGauges.HyperbolicProductSeedDerivatives
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace HyperbolicProductSeedField
open PlanarFieldEquations

theorem equationSpace_ext {v w : EquationSpace} (h : ∀ a, v.fst a = w.fst a) (h2 : v.snd = w.snd) : v = w := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ h2
  apply WithLp.ofLp_injective 2
  funext i; exact h i
theorem selfDualTensor_ext {v w : SelfDualTensor GaugeAlgebra} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  apply PiLp.ext; intro i; fin_cases i <;> assumption
theorem cotangentTensor_ext {v w : CotangentTensor MatterSpace} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) (h3 : v 3 = w 3) : v = w := by
  apply PiLp.ext; intro i; fin_cases i <;> assumption
theorem equationSpace_ext_of_apply_zero_one_two {v w : EquationSpace} (h0 : v.fst 0 = w.fst 0) (h1 : v.fst 1 = w.fst 1) (h2 : v.fst 2 = w.fst 2)
    (h : v.snd = w.snd) : v = w := by
  apply equationSpace_ext _ h; intro i; fin_cases i <;> assumption

theorem star_imaginaryUnits_zero : star (imaginaryUnits 0) = -imaginaryUnits 0 := by
  ext <;> simp [imaginaryUnits, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
theorem imaginaryUnits_zero_mul_self : imaginaryUnits 0 * imaginaryUnits 0 = -1 := by
  ext <;> simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem imaginaryUnits_two_mul_zero : imaginaryUnits 2 * imaginaryUnits 0 = imaginaryUnits 1 := by
  ext <;> simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionMul_quaternionMul (a b : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.quaternionMul b v) = bifundamentalDoubletFirstRep.quaternionMul (a * b) v := by
  rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_mul]; rfl
theorem quaternionMul_one (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul 1 v = v := by rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one]; rfl

theorem gaugeAction_diagonalBasisSum_basePointSpinor : infinitesimalRepresentation diagonalBasisSum basePointSpinor = -imaginaryUnitAction 0 basePointSpinor := by
  have h := (QuaternionicRepresentationFacts.basePointStabilizerIsLine 1 (Or.inl rfl) (imaginaryUnits 0) diagonalBasisSum star_imaginaryUnits_zero).mpr ⟨1, by simp, by simp [diagonalBasisSum]⟩
  rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
theorem imaginaryUnitAction_zero_zero_basePointSpinor : imaginaryUnitAction 0 (imaginaryUnitAction 0 basePointSpinor) = -basePointSpinor := by
  simp only [imaginaryUnitAction]; rw [quaternionMul_quaternionMul, imaginaryUnits_zero_mul_self, map_neg, ContinuousLinearMap.neg_apply, quaternionMul_one]
theorem imaginaryUnitAction_two_zero_basePointSpinor : imaginaryUnitAction 2 (imaginaryUnitAction 0 basePointSpinor) = imaginaryUnitAction 1 basePointSpinor := by
  simp only [imaginaryUnitAction]; rw [quaternionMul_quaternionMul, imaginaryUnits_two_mul_zero]
theorem scaledPolarizedMomentMap_basePointSpinor (t₀ t' : ℝ) : scaledPolarizedMomentMap (doubletCouplings t₀ t') basePointSpinor basePointSpinor 0 = diagonalBasisSum ∧ scaledPolarizedMomentMap (doubletCouplings t₀ t') basePointSpinor basePointSpinor 1 = 0 ∧
    scaledPolarizedMomentMap (doubletCouplings t₀ t') basePointSpinor basePointSpinor 2 = 0 := by
  have h := (QuaternionicRepresentationFacts.firstRepBasePointMomentProperties 1 (Or.inl rfl)).2.1 t₀ t'
  exact ⟨(h 0).trans (by simp [diagonalBasisSum]), (h 1).trans (by simp), (h 2).trans (by simp)⟩
theorem doubletFirstDefect_basePointSpinor (t₀ t' : ℝ) : doubletFirstDefect t₀ t' basePointSpinor = 0 := (QuaternionicRepresentationFacts.firstRepBasePointMomentProperties 1 (Or.inl rfl)).2.2.1 t₀ t'

@[simp] theorem derivAlongReal_const {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (c : A) (z : ℂ) :
    derivAlongReal (fun _ => c) z = 0 := by simp [derivAlongReal]
@[simp] theorem derivAlongImag_const {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (c : A) (z : ℂ) :
    derivAlongImag (fun _ => c) z = 0 := by simp [derivAlongImag]
theorem bracket_self (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.bracket ξ ξ = 0 := by simp [InfinitesimalGaugeAlgebra.bracket]
theorem couplingWeightedInner_smul_smul (t : GaugeFactor 2 2 → ℝ) (a b : ℝ) (ξ η : GaugeAlgebra) : couplingWeightedInner t (a • ξ) (b • η) = a * b * couplingWeightedInner t ξ η := by
  simp only [couplingWeightedInner, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_; ring
theorem couplingWeightedInner_zero_right (t : GaugeFactor 2 2 → ℝ) (ξ : GaugeAlgebra) : couplingWeightedInner t ξ 0 = 0 := by simp [couplingWeightedInner]
theorem couplingWeightedInner_diagonalBasisSum_self (t₀ t' : ℝ) : couplingWeightedInner (doubletCouplings t₀ t') diagonalBasisSum diagonalBasisSum = 3 := by
  simp [couplingWeightedInner, diagonalBasisSum, InfinitesimalGaugeAlgebra.basisVector, doubletCouplings, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three,
    EuclideanSpace.single_apply, GaugeAlgebraBasisIndex.factor, Fintype.sum_prod_type]
  norm_num

variable [Fact FieldEquationsCoordFormulas] [Fact InterpolatedMetricFamilyProperties]

theorem hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ := (Fact.out : InterpolatedMetricFamilyProperties).2.2.1
theorem scalarCurvature_hyperbolicPlaneProductMetric (z : ℂ) : hyperbolicPlaneProductMetric.scalarCurvature z = -4 := ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.1 z).1
theorem differentiableAt_hyperbolicProductSeed (z : ℂ) : DifferentiableAt ℝ hyperbolicProductSeed z := contDiff_hyperbolicProductSeed.differentiable (by simp) z
theorem spinorField_hyperbolicProductSeed : spinorField hyperbolicProductSeed = fun _ => basePointSpinor := rfl
theorem firstFiberPotential_hyperbolicProductSeed (z : ℂ) : firstFiberPotential hyperbolicProductSeed z = (Real.tanh z.re / 2) • diagonalBasisSum := rfl
theorem secondFiberPotential_hyperbolicProductSeed (z : ℂ) : secondFiberPotential hyperbolicProductSeed z = (Real.tanh z.im / 2) • diagonalBasisSum := rfl
theorem exp_logConformalFactor_hyperbolicPlaneProductMetric (z : ℂ) : Real.exp (hyperbolicPlaneProductMetric.logConformalFactor z) = 1 := by simp [hyperbolicPlaneProductMetric]
theorem exp_two_mul_logConformalFactor_hyperbolicPlaneProduct (z : ℂ) : Real.exp (2 * hyperbolicPlaneProductMetric.logConformalFactor z) = 1 := by simp [hyperbolicPlaneProductMetric]
theorem exp_neg_logConformalFactor_hyperbolicPlaneProductMetric (z : ℂ) : Real.exp (-hyperbolicPlaneProductMetric.logConformalFactor z) = 1 := by simp [hyperbolicPlaneProductMetric]

theorem spinorCovariantDeriv_hyperbolicProductSeed (z : ℂ) : spinorCovariantDeriv hyperbolicPlaneProductMetric hyperbolicProductSeed (spinorField hyperbolicProductSeed) z = 0 := by
  obtain ⟨-, -, -, -, -, -, -, hf⟩ := (Fact.out : FieldEquationsCoordFormulas) hyperbolicPlaneProductMetric Set.univ hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ (fun _ => 0) hyperbolicProductSeed z
    (Set.mem_univ z) (differentiableAt_hyperbolicProductSeed z)
  obtain ⟨-, hN0, hN2, hN1, hN3⟩ := hf (spinorField hyperbolicProductSeed) (by rw [spinorField_hyperbolicProductSeed]; exact differentiableAt_const basePointSpinor)
  rw [exp_logConformalFactor_hyperbolicPlaneProductMetric, one_smul] at hN0 hN2
  rw [exp_neg_logConformalFactor_hyperbolicPlaneProductMetric] at hN1 hN3
  have hdt : derivAlongReal (spinorField hyperbolicProductSeed) z = 0 := by rw [spinorField_hyperbolicProductSeed]; exact derivAlongReal_const _ _
  have hdh : derivAlongImag (spinorField hyperbolicProductSeed) z = 0 := by rw [spinorField_hyperbolicProductSeed]; exact derivAlongImag_const _ _
  apply cotangentTensor_ext
  · rw [hN0]; simp [matterCovDerivRe, hdt, potentialRe_hyperbolicProductSeed, (derivAlong_logConformalFactor z).2, spinorField_hyperbolicProductSeed]
  · rw [hN1]; simp [(derivAlong_logFirstFiberWarp z).1, (derivAlong_logFirstFiberWarp z).2, firstFiberPotential_hyperbolicProductSeed, spinorField_hyperbolicProductSeed, gaugeAction_diagonalBasisSum_basePointSpinor]; module
  · rw [hN2]; simp [matterCovDerivIm, hdh, potentialIm_hyperbolicProductSeed, (derivAlong_logConformalFactor z).1, spinorField_hyperbolicProductSeed]
  · rw [hN3]; simp [(derivAlong_logSecondFiberWarp z).1, (derivAlong_logSecondFiberWarp z).2, secondFiberPotential_hyperbolicProductSeed, spinorField_hyperbolicProductSeed, gaugeAction_diagonalBasisSum_basePointSpinor]; module

theorem curvature_hyperbolicProductSeed (t : GaugeFactor 2 2 → ℝ) (z : ℂ) : curvatureReFirstFiber hyperbolicPlaneProductMetric hyperbolicProductSeed z = (1 / 2 : ℝ) • diagonalBasisSum ∧ curvatureImSecondFiber hyperbolicPlaneProductMetric hyperbolicProductSeed z = (1 / 2 : ℝ) • diagonalBasisSum ∧
    curvatureReSecondFiber hyperbolicPlaneProductMetric hyperbolicProductSeed z = 0 ∧ curvatureImFirstFiber hyperbolicPlaneProductMetric hyperbolicProductSeed z = 0 ∧ curvatureReIm hyperbolicPlaneProductMetric hyperbolicProductSeed z = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [curvatureReFirstFiber, adjointCovDerivRe, (derivAlong_firstFiberPotential z).1, potentialRe_hyperbolicProductSeed, (derivAlong_logFirstFiberWarp z).1, firstFiberPotential_hyperbolicProductSeed, smul_smul]
    rw [← add_smul]; congr 1; ring
  · simp [curvatureImSecondFiber, adjointCovDerivIm, (derivAlong_secondFiberPotential z).2, potentialIm_hyperbolicProductSeed, (derivAlong_logSecondFiberWarp z).2, secondFiberPotential_hyperbolicProductSeed, smul_smul]
    rw [← add_smul]; congr 1; ring
  · simp [curvatureReSecondFiber, adjointCovDerivRe, (derivAlong_secondFiberPotential z).1, potentialRe_hyperbolicProductSeed, (derivAlong_logSecondFiberWarp z).1]
  · simp [curvatureImFirstFiber, adjointCovDerivIm, (derivAlong_firstFiberPotential z).2, potentialIm_hyperbolicProductSeed, (derivAlong_logFirstFiberWarp z).2]
  · simp [curvatureReIm, potentialRe_hyperbolicProductSeed, potentialIm_hyperbolicProductSeed]

theorem fieldEquations_hyperbolicProductSeed (t₀ t' : ℝ) (z : ℂ) : fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric hyperbolicProductSeed z = 0 := by
  obtain ⟨hD, hF0, hF1, hF2, -⟩ := (Fact.out : FieldEquationsCoordFormulas) hyperbolicPlaneProductMetric Set.univ hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ (doubletCouplings t₀ t') hyperbolicProductSeed z
    (Set.mem_univ z) (differentiableAt_hyperbolicProductSeed z)
  rw [exp_logConformalFactor_hyperbolicPlaneProductMetric, one_smul] at hD hF0 hF2
  rw [exp_two_mul_logConformalFactor_hyperbolicPlaneProduct, one_smul] at hF1
  obtain ⟨h01, h23, h03, h21, hth⟩ := curvature_hyperbolicProductSeed (doubletCouplings t₀ t') z
  obtain ⟨m0, m1, m2⟩ := scaledPolarizedMomentMap_basePointSpinor t₀ t'
  apply equationSpace_ext_of_apply_zero_one_two
  · rw [hF0, h01, h23]; simp [spinorField_hyperbolicProductSeed, m0]; module
  · rw [hF1, hth]; simp [firstFiberPotential_hyperbolicProductSeed, secondFiberPotential_hyperbolicProductSeed, spinorField_hyperbolicProductSeed, m1, bracket_self]
  · rw [hF2, h03, h21]; simp [spinorField_hyperbolicProductSeed, m2]
  · rw [hD]
    simp [scaledChiralOperator, matterCovDerivRe, matterCovDerivIm, (derivAlong_logConformalWarpProduct z).1, (derivAlong_logConformalWarpProduct z).2, potentialRe_hyperbolicProductSeed, potentialIm_hyperbolicProductSeed, firstFiberPotential_hyperbolicProductSeed, secondFiberPotential_hyperbolicProductSeed, spinorField_hyperbolicProductSeed, gaugeAction_diagonalBasisSum_basePointSpinor, imaginaryUnitAction_zero_zero_basePointSpinor, imaginaryUnitAction_two_zero_basePointSpinor, exp_logConformalFactor_hyperbolicPlaneProductMetric]
    module

theorem antiSelfDualFieldStrength_hyperbolicProductSeed (z : ℂ) : antiSelfDualFieldStrength hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential hyperbolicProductSeed) (complexEmbedding z) = 0 := by
  obtain ⟨-, -, -, -, hM0, hM1, hg₂, -⟩ := (Fact.out : FieldEquationsCoordFormulas) hyperbolicPlaneProductMetric Set.univ hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ (fun _ => 0) hyperbolicProductSeed z
    (Set.mem_univ z) (differentiableAt_hyperbolicProductSeed z)
  rw [exp_logConformalFactor_hyperbolicPlaneProductMetric, one_smul] at hM0 hg₂
  rw [exp_two_mul_logConformalFactor_hyperbolicPlaneProduct, one_smul] at hM1
  obtain ⟨h01, h23, h03, h21, hth⟩ := curvature_hyperbolicProductSeed (fun _ => 0) z
  apply selfDualTensor_ext
  · rw [hM0, h01, h23]; simp
  · rw [hM1, hth]; simp [firstFiberPotential_hyperbolicProductSeed, secondFiberPotential_hyperbolicProductSeed, bracket_self]
  · rw [hg₂, h03, h21]; simp

theorem defectDensity_hyperbolicProductSeed (t₀ t' : ℝ) (z : ℂ) : planarDefectDensity t₀ t' hyperbolicPlaneProductMetric hyperbolicProductSeed z = 0 := by
  have h1 : covariantDeriv hyperbolicPlaneProductMetric.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential hyperbolicProductSeed)) (liftedSpinor hyperbolicProductSeed) (complexEmbedding z) = 0 := spinorCovariantDeriv_hyperbolicProductSeed z
  have h2 : (hyperbolicProductSeed z).snd = basePointSpinor := rfl
  simp [planarDefectDensity, h1, h2, antiSelfDualFieldStrength_hyperbolicProductSeed, doubletFirstDefect_basePointSpinor, scalarCurvature_hyperbolicPlaneProductMetric, sq_norm_basePointSpinor, couplingWeightedNormSq]

theorem spinorCurrent_hyperbolicProductSeed (t₀ t' : ℝ) (j : Fin 4) (z : ℂ) : spinorCurrent (doubletCouplings t₀ t') hyperbolicPlaneProductMetric hyperbolicProductSeed j z = 0 := by
  simp [spinorCurrent, fieldEquations_hyperbolicProductSeed, spinorCovariantDeriv_hyperbolicProductSeed]

theorem sumOfSquaresCurrentRe_hyperbolicProductSeed (t₀ t' : ℝ) (z : ℂ) : sumOfSquaresCurrentRe (doubletCouplings t₀ t') hyperbolicPlaneProductMetric hyperbolicProductSeed z = 3 * Real.sinh z.re * Real.cosh z.im := by
  have hDh : adjointCovDerivIm hyperbolicPlaneProductMetric hyperbolicProductSeed (weightedSecondFiberPotential hyperbolicPlaneProductMetric hyperbolicProductSeed) z = (Real.cosh z.im / 2) • diagonalBasisSum := by simp [adjointCovDerivIm, (derivAlong_weightedSecondFiberPotential z).2, potentialIm_hyperbolicProductSeed]
  have haδ : weightedFirstFiberPotential hyperbolicPlaneProductMetric hyperbolicProductSeed z = (Real.sinh z.re / 2) • diagonalBasisSum := by
    show Real.cosh z.re • (Real.tanh z.re / 2) • diagonalBasisSum = _
    rw [smul_smul]; congr 1
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos z.re).ne']
  simp only [sumOfSquaresCurrentRe, hDh, haδ, couplingWeightedInner_smul_smul, couplingWeightedInner_diagonalBasisSum_self, spinorCurrent_hyperbolicProductSeed]; ring

theorem sumOfSquaresCurrentIm_hyperbolicProductSeed (t₀ t' : ℝ) (z : ℂ) : sumOfSquaresCurrentIm (doubletCouplings t₀ t') hyperbolicPlaneProductMetric hyperbolicProductSeed z = 0 := by
  have hDt : adjointCovDerivRe hyperbolicPlaneProductMetric hyperbolicProductSeed (weightedSecondFiberPotential hyperbolicPlaneProductMetric hyperbolicProductSeed) z = 0 := by simp [adjointCovDerivRe, (derivAlong_weightedSecondFiberPotential z).1, potentialRe_hyperbolicProductSeed]
  simp [sumOfSquaresCurrentIm, hDt, couplingWeightedInner_zero_right, spinorCurrent_hyperbolicProductSeed]

end HyperbolicProductSeedField
end MonopoleEquations
