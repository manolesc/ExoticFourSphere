import MonopoleEquations.WeightedAnalysis.ConnectionWeightLogDeriv
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations.CovariantDerivCoefficient
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem fibreCommutator_infinitesimalToFibreAlgebra (ξ : GaugeAlgebra) (w : ModelFibreAlgebra) : fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) w = commutatorRep ξ w := rfl
theorem basePotential_zero_eq (D : CouplingPath) (s : ℝ) (z : ℂ) : D.basePotential s z 0 = Real.exp ((D.warpedMetricAt s).logConformalFactor z) • (D.referenceConfigurationAt s z).fst 0 := rfl
theorem basePotential_one_eq (D : CouplingPath) (s : ℝ) (z : ℂ) : D.basePotential s z 1 = Real.exp ((D.warpedMetricAt s).logConformalFactor z) • (D.referenceConfigurationAt s z).fst 2 := rfl

theorem firstOrderOperator_fst (B : ℂ → ModelFibreAlgebra →L[ℝ] FibreTensorSpace) (u : ℂ → ModelFibreAlgebra) (z : ℂ) (j : Fin 4) :
    (firstOrderOperator pairedSlotInclusion B u z).fst j = lengthScale z • ((if j = 0 then fderiv ℝ u z 1 else 0) + (if j = 2 then fderiv ℝ u z Complex.I else 0)) +
      (B z (u z)).fst j := by
  simp [firstOrderOperator, Fin.sum_univ_two, pairedSlotInclusion, evenSlot, coordDirection]
theorem firstOrderOperator_snd (B : ℂ → ModelFibreAlgebra →L[ℝ] FibreTensorSpace) (u : ℂ → ModelFibreAlgebra) (z : ℂ) : (firstOrderOperator pairedSlotInclusion B u z).snd = (B z (u z)).snd := by
  simp [firstOrderOperator, Fin.sum_univ_two, pairedSlotInclusion, evenSlot, coordDirection]

theorem doubledLengthScale_eq_one_or_components_eq_zero [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) (hz : z ∈ originComplement) :
    doubledLengthScale z = 1 ∨ ((D.referenceConfigurationAt s z).fst 1 = 0 ∧ (D.referenceConfigurationAt s z).fst 3 = 0 ∧ (D.referenceConfigurationAt s z).snd = 0) := by
  by_cases h : 1 / 2 ≤ ‖z‖
  · exact Or.inl ((doubledLengthScale_spec z).2.2.2.2.2.1 h)
  · right
    have hc : PlanarFieldEquations.radialCutoff z = 1 := (cutoff_mem_Icc_and_support z).2.2.1 (by linarith)
    obtain ⟨-, -, -, h1, h3, hp⟩ := referenceConfiguration_symm_and_components _ ((coneExponentAt_spec_of_isAdmissible hD).2.1 s).1 (D.path.exponentsAt s) z hz
    refine ⟨?_, ?_, ?_⟩
    · have : firstFiberPotential (D.referenceConfigurationAt s) z = _ := h1; simp only [hc, sub_self, zero_mul, zero_div, zero_smul] at this; exact this
    · have : secondFiberPotential (D.referenceConfigurationAt s) z = _ := h3; simp only [hc, sub_self, zero_mul, zero_div, zero_smul] at this; exact this
    · have : spinorField (D.referenceConfigurationAt s) z = _ := hp; simp only [hc, sub_self, zero_smul] at this; exact this

theorem gaugeCovariantDerivative_connectionWeight_smul [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] [Fact FibreAlgebraOperationsContinuousLinear] {D : CouplingPath} (hD : D.IsAdmissible)
    (s : ℝ) (u : ℂ → ModelFibreAlgebra) (z : ℂ) (hz : z ∈ originComplement) (hu : DifferentiableAt ℝ u z) :
    D.gaugeCovariantDerivative s 0 (fun x => connectionWeight x • u x) z = slowWeight z • firstOrderOperator pairedSlotInclusion (covariantDerivCoeff D s) u z := by
  have hω := differentiableAt_connectionWeight hz
  have hωp := connectionWeight_pos z
  have hd : ∀ v, fderiv ℝ (fun x => connectionWeight x • u x) z v = connectionWeight z • fderiv ℝ u z v + fderiv ℝ connectionWeight z v • u z := by
    intro v; rw [show (fun x => connectionWeight x • u x) = connectionWeight • u from rfl, (hω.hasFDerivAt.smul hu.hasFDerivAt).fderiv]; simp
  have hdl0 : fderiv ℝ connectionWeight z 1 = connectionWeight z * partialLogDeriv connectionWeight z 0 := by simp only [partialLogDeriv, coordDirection]; field_simp; rfl
  have hdl1 : fderiv ℝ connectionWeight z Complex.I = connectionWeight z * partialLogDeriv connectionWeight z 1 := by simp only [partialLogDeriv, coordDirection]; field_simp; rfl
  have he := (lengthScale_slowWeight_bounds z).1
  have hσ : lengthScale z * Real.exp ((D.warpedMetricAt s).logConformalFactor z) = lengthScale z ^ D.coneExponentAt s := by
    rw [(coneExponentAt_spec_of_isAdmissible hD).2.2 s z, Real.rpow_sub_one he.ne']; field_simp
  have h1 : (D.baseConnectionWeight s z)⁻¹ * (Real.exp (-(D.warpedMetricAt s).logConformalFactor z) * connectionWeight z) = slowWeight z * lengthScale z := inv_baseConnectionWeight_mul_exp_neg_mul_connectionWeight hD s z
  have h3 : (D.baseConnectionWeight s z)⁻¹ * connectionWeight z = slowWeight z * (lengthScale z * Real.exp ((D.warpedMetricAt s).logConformalFactor z)) := by rw [hσ, inv_baseConnectionWeight_mul_connectionWeight hD]
  have hfo := doubledLengthScale_eq_one_or_components_eq_zero hD s z hz
  refine fibreTensorSpace_ext (fun j => ?_) ?_
  · rw [fibreTensorSpace_smul_fst, firstOrderOperator_fst, covariantDerivCoeff_fst]
    fin_cases j
    · simp only [CouplingPath.gaugeCovariantDerivative, derivAlongReal, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, toLp_prod_fst, cotangentTensor_toLp_apply, hd, fibreCommutator_infinitesimalToFibreAlgebra,
        map_smul, if_true, basePotential_zero_eq, commutatorRep_smul, ContinuousLinearMap.smul_apply, hdl0]
      simp only [Fin.isValue, Fin.reduceEq, if_false, add_zero, smul_add, smul_smul]
      linear_combination (norm := module) h1 • fderiv ℝ u z 1 + (partialLogDeriv connectionWeight z 0 • h1) • u z +
        h3 • commutatorRep ((D.referenceConfigurationAt s z).fst 0) (u z)
    · simp only [CouplingPath.gaugeCovariantDerivative, Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, toLp_prod_fst, cotangentTensor_toLp_apply,
        fibreCommutator_infinitesimalToFibreAlgebra, map_smul, firstFiberPotential, Fin.reduceEq, if_false, add_zero, smul_zero, zero_add, smul_smul]
      rcases hfo with h | ⟨h1', -, -⟩
      · linear_combination (norm := module) (inv_fiberConnectionWeight_mul_connectionWeight s z h) • commutatorRep ((D.referenceConfigurationAt s z).fst 1) (u z)
      · simp [h1', commutatorRep_zero]
    · simp only [CouplingPath.gaugeCovariantDerivative, derivAlongReal, derivAlongImag, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, toLp_prod_fst, cotangentTensor_toLp_apply, hd, fibreCommutator_infinitesimalToFibreAlgebra,
        map_smul, if_true, basePotential_one_eq, commutatorRep_smul, ContinuousLinearMap.smul_apply, hdl1]
      simp only [Fin.isValue, Fin.reduceEq, if_false, if_true, zero_add, add_zero, smul_add, smul_smul]
      linear_combination (norm := module) h1 • fderiv ℝ u z Complex.I + (partialLogDeriv connectionWeight z 1 • h1) • u z +
        h3 • commutatorRep ((D.referenceConfigurationAt s z).fst 2) (u z)
    · simp only [CouplingPath.gaugeCovariantDerivative, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, toLp_prod_fst, cotangentTensor_toLp_apply,
        fibreCommutator_infinitesimalToFibreAlgebra, map_smul, secondFiberPotential, Fin.reduceEq, if_false, add_zero, smul_zero, zero_add, smul_smul]
      rcases hfo with h | ⟨-, h3', -⟩
      · linear_combination (norm := module) (inv_fiberConnectionWeight_mul_connectionWeight s z h) • commutatorRep ((D.referenceConfigurationAt s z).fst 3) (u z)
      · simp [h3', commutatorRep_zero]
  · rw [fibreTensorSpace_smul_snd, firstOrderOperator_snd, covariantDerivCoeff_snd]
    simp only [CouplingPath.gaugeCovariantDerivative, toLp_prod_snd, zero_smul, sub_zero, positivePart_smul, positivePartEval_apply, ContinuousLinearMap.smul_apply, smul_smul]
    rcases hfo with h | ⟨-, -, hp⟩
    · linear_combination (norm := module) (inv_spinorWeight_mul_connectionWeight s z h) • (u z).positivePart (D.referenceConfigurationAt s z).snd
    · simp [hp]

theorem gaugeCovariantDerivative_comp_neg [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] [Fact FibreAlgebraOperationsContinuousLinear] {D : CouplingPath} (hD : D.IsAdmissible)
    (s : ℝ) (G G' : ℂ → ModelFibreAlgebra) (hG : ∀ x ∈ originComplement, G' x = fibreNegationSymmetry (G (-x))) (z : ℂ) (hz : z ∈ originComplement)
    (hd : DifferentiableAt ℝ G (-z)) : D.gaugeCovariantDerivative s 0 G' z = fibreTensorNegationSymmetry (D.gaugeCovariantDerivative s 0 G (-z)) := by
  have hG'ev : G' =ᶠ[𝓝 z] fun x => fibreNegationSymmetry (G (-x)) := by
    filter_upwards [isOpen_puncturedPlane.mem_nhds hz] with x hx; exact hG x hx
  have hfd : ∀ v, fderiv ℝ G' z v = -fibreNegationSymmetry (fderiv ℝ G (-z) v) := by
    intro v
    rw [hG'ev.fderiv_eq]
    have : HasFDerivAt (fun x => fibreNegationSymmetry (G (-x))) (fibreNegationSymmetry.comp ((fderiv ℝ G (-z)).comp (-ContinuousLinearMap.id ℝ ℂ))) z :=
      fibreNegationSymmetry.hasFDerivAt.comp z (hd.hasFDerivAt.comp z ((hasFDerivAt_id z).neg))
    rw [this.fderiv]; simp
  have hGz : G' z = fibreNegationSymmetry (G (-z)) := hG z hz
  obtain ⟨c0, c1, c2, c3, cs⟩ := referenceConfigurationAt_neg_equivariant hD s z hz
  obtain ⟨ea, eh, ef, eσ⟩ := weights_logConformalFactor_neg_eq hD s z
  refine fibreTensorSpace_ext (fun j => ?_) ?_
  · rw [(fibreTensorNegationSymmetry_components _).2 j]
    fin_cases j
    · simp only [CouplingPath.gaugeCovariantDerivative, derivAlongReal, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, toLp_prod_fst, cotangentTensor_toLp_apply, hfd, fibreCommutator_infinitesimalToFibreAlgebra,
        hGz, c0, commutatorRep_neg, ea, eσ, map_smul, map_add, fibreNegationSymmetry_commutatorRep, ContinuousLinearMap.neg_apply]
      module
    · simp only [CouplingPath.gaugeCovariantDerivative, Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, toLp_prod_fst, cotangentTensor_toLp_apply,
        fibreCommutator_infinitesimalToFibreAlgebra, hGz, c1, eh, map_smul, map_add, map_zero, fibreNegationSymmetry_commutatorRep, smul_zero, zero_add]
      module
    · simp only [CouplingPath.gaugeCovariantDerivative, derivAlongImag, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, toLp_prod_fst, cotangentTensor_toLp_apply, hfd, fibreCommutator_infinitesimalToFibreAlgebra,
        hGz, c2, commutatorRep_neg, ea, eσ, map_smul, map_add, fibreNegationSymmetry_commutatorRep, ContinuousLinearMap.neg_apply]
      module
    · simp only [CouplingPath.gaugeCovariantDerivative, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, toLp_prod_fst, cotangentTensor_toLp_apply,
        fibreCommutator_infinitesimalToFibreAlgebra, hGz, c3, eh, map_smul, map_add, map_zero, fibreNegationSymmetry_commutatorRep, smul_zero, zero_add]
      module
  · rw [(fibreTensorNegationSymmetry_components _).1]
    simp only [CouplingPath.gaugeCovariantDerivative, toLp_prod_snd, zero_smul, sub_zero, hGz, cs, positivePart_fibreNegationSymmetry_apply, ef, map_smul]

theorem gaugeCovariantDerivative_add_smul (D : CouplingPath) (s c c' a : ℝ) (G G' : ℂ → ModelFibreAlgebra) (z : ℂ) [Fact FieldComponentProperties] [Fact FibreAlgebraOperationsContinuousLinear]
    (hG : DifferentiableAt ℝ G z) (hG' : DifferentiableAt ℝ G' z) :
    D.gaugeCovariantDerivative s (c + a * c') (G + a • G') z = D.gaugeCovariantDerivative s c G z + a • D.gaugeCovariantDerivative s c' G' z := by
  have hd : ∀ v, fderiv ℝ (G + a • G') z v = fderiv ℝ G z v + a • fderiv ℝ G' z v := by
    intro v
    rw [(hG.hasFDerivAt.add (hG'.hasFDerivAt.const_smul a)).fderiv]
    simp
  have hc : ∀ ξ, commutatorRep ξ ((G + a • G') z) = commutatorRep ξ (G z) + a • commutatorRep ξ (G' z) := fun ξ => by
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  refine fibreTensorSpace_ext (fun j => ?_) ?_
  · fin_cases j <;> simp only [CouplingPath.gaugeCovariantDerivative, derivAlongReal, derivAlongImag, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, toLp_prod_fst, cotangentTensor_toLp_apply, fibreTensorSpace_add_fst, fibreTensorSpace_smul_fst,
      hd, fibreCommutator_infinitesimalToFibreAlgebra, hc] <;> module
  · simp only [CouplingPath.gaugeCovariantDerivative, toLp_prod_snd, fibreTensorSpace_add_snd, fibreTensorSpace_smul_snd, Pi.add_apply, Pi.smul_apply, positivePart_add, positivePart_smul,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module

theorem gaugeCovariantDerivative_fibreOne (D : CouplingPath) (s : ℝ) (z : ℂ) [Fact FieldComponentProperties] [Fact FibreAlgebraOperationsContinuousLinear] :
    D.gaugeCovariantDerivative s 1 (fun _ => fibreOne) z = 0 := by
  refine fibreTensorSpace_ext (fun j => ?_) ?_
  · fin_cases j <;> simp [CouplingPath.gaugeCovariantDerivative, derivAlongReal, derivAlongImag, fibreCommutator_fibreOne]
  · simp [CouplingPath.gaugeCovariantDerivative, positivePart_fibreOne]
end MonopoleEquations.CovariantDerivCoefficient
