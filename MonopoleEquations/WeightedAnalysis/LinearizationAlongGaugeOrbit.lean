import MonopoleEquations.WeightedAnalysis.InfinitesimalGaugeActionDerivatives
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace InfinitesimalGaugeActionComponents
open PlanarFieldEquations ModelDeformationComplex

theorem equationRep_fst (X : GaugeAlgebra) (y : EquationSpace) (k : Fin 3) : (equationRep X y).fst k = InfinitesimalGaugeAlgebra.bracket X (y.fst k) := rfl
theorem equationRep_snd (X : GaugeAlgebra) (y : EquationSpace) : (equationRep X y).snd = infinitesimalRepresentation X y.snd := rfl

theorem equationSpace_ext {y y' : EquationSpace} (h1 : ∀ k, y.fst k = y'.fst k) (h2 : y.snd = y'.snd) : y = y' := by
  apply WithLp.ofLp_injective
  exact Prod.ext (PiLp.ext h1) h2

theorem bracket_scaledPolarizedMomentMap (t : GaugeFactor 2 2 → ℝ) (X : GaugeAlgebra) (Φ : MatterSpace) (k : Fin 3) :
    InfinitesimalGaugeAlgebra.bracket X (scaledPolarizedMomentMap t Φ Φ k) = (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.polarizedMomentMap k Φ (infinitesimalRepresentation X Φ)) := by
  rw [scaledPolarizedMomentMap, ← InfinitesimalGaugeAlgebra.couplingScale_bracket, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.polarizedMomentMap_infinitesimalAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.polarizedMomentMap_comm k (infinitesimalRepresentation X Φ) Φ, two_smul, map_add]

theorem symbol_zero_apply (w : MatterSpace) : bifundamentalDoubletFirstRep.symbol 0 w = w := by
  have e : star (quaternionBasis 0) = 1 := by ext <;> simp [quaternionBasis]
  simp [QuaternionicRepresentation.symbol, e, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]

theorem symbol_one_apply (w : MatterSpace) : bifundamentalDoubletFirstRep.symbol 1 w = -imaginaryUnitAction 0 w := by
  have e : star (quaternionBasis 1) = -imaginaryUnits 0 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  simp [QuaternionicRepresentation.symbol, e, imaginaryUnitAction]

theorem symbol_two_apply (w : MatterSpace) : bifundamentalDoubletFirstRep.symbol 2 w = -imaginaryUnitAction 1 w := by
  have e : star (quaternionBasis 2) = -imaginaryUnits 1 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  simp [QuaternionicRepresentation.symbol, e, imaginaryUnitAction]

theorem symbol_three_apply (w : MatterSpace) : bifundamentalDoubletFirstRep.symbol 3 w = -imaginaryUnitAction 2 w := by
  have e : star (quaternionBasis 3) = -imaginaryUnits 2 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  simp [QuaternionicRepresentation.symbol, e, imaginaryUnitAction]

theorem gaugeAction_imaginaryUnitAction (X : GaugeAlgebra) (k : Fin 3) (w : MatterSpace) : infinitesimalRepresentation X (imaginaryUnitAction k w) = imaginaryUnitAction k (infinitesimalRepresentation X w) :=
  QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply bifundamentalDoubletFirstRep_isQuaternionicUnitary X (imaginaryUnits k) w

section
variable [Fact LinearizationCoordFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {c : ℂ → FieldSpace} {ξ : ℂ → GaugeAlgebra}
  (hc : ContDiffOn ℝ ∞ c U) (hξ : ContDiffOn ℝ ∞ ξ U) {z : ℂ} (hz : z ∈ U)
include hm hc hξ hz

theorem infinitesimalGaugeAction_fst_zero : (planarInfinitesimalGaugeAction m c ξ z).fst 0 = -(Real.exp (-m.logConformalFactor z) • adjointCovDerivRe m c ξ z) := by rw [infinitesimalGaugeAction_eq hm hc hξ hz]; rfl
theorem infinitesimalGaugeAction_fst_one : (planarInfinitesimalGaugeAction m c ξ z).fst 1 = -InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (ξ z) := by rw [infinitesimalGaugeAction_eq hm hc hξ hz]; rfl
theorem infinitesimalGaugeAction_fst_two : (planarInfinitesimalGaugeAction m c ξ z).fst 2 = -(Real.exp (-m.logConformalFactor z) • adjointCovDerivIm m c ξ z) := by rw [infinitesimalGaugeAction_eq hm hc hξ hz]; rfl
theorem infinitesimalGaugeAction_fst_three : (planarInfinitesimalGaugeAction m c ξ z).fst 3 = -InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (ξ z) := by rw [infinitesimalGaugeAction_eq hm hc hξ hz]; rfl

theorem deformation_infinitesimalGaugeAction_component_zero : Real.exp (m.logConformalFactor z) • (deformationFirstOrderPart m c (planarInfinitesimalGaugeAction m c ξ) z).fst.snd 0 =
    InfinitesimalGaugeAlgebra.bracket (ξ z) (curvatureReFirstFiber m c z + curvatureImSecondFiber m c z) := by
  rw [((Fact.out : LinearizationCoordFormulas) m U hm (fun _ => 1) c (planarInfinitesimalGaugeAction m c ξ) z hz (differentiableAt_of_contDiffOn hm.isOpen hc hz) (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_infinitesimalGaugeAction hm hc hξ) hz)).2.2.2.2.1]
  simp only [adjointCovDerivRe, adjointCovDerivIm, curvatureReFirstFiber, curvatureImSecondFiber]
  rw [derivAlongReal_firstFiberPotential_gaugeAction hm hc hξ hz, derivAlongImag_secondFiberPotential_gaugeAction hm hc hξ hz, firstFiberPotential_infinitesimalGaugeAction hm hc hξ hz, secondFiberPotential_infinitesimalGaugeAction hm hc hξ hz, potentialRe_infinitesimalGaugeAction hm hc hξ hz,
    potentialIm_infinitesimalGaugeAction hm hc hξ hz]
  simp only [adjointCovDerivRe, adjointCovDerivIm]
  apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective
  simp only [map_add, map_sub, map_neg, map_smul, InfinitesimalGaugeAlgebra.toGaugeAlgebra_bracket]
  simp only [smul_sub, smul_add, mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul, smul_mul_assoc,
    mul_smul_comm, smul_neg, mul_assoc]
  abel

theorem deformation_infinitesimalGaugeAction_component_two : Real.exp (m.logConformalFactor z) • (deformationFirstOrderPart m c (planarInfinitesimalGaugeAction m c ξ) z).fst.snd 2 =
    InfinitesimalGaugeAlgebra.bracket (ξ z) (curvatureReSecondFiber m c z - curvatureImFirstFiber m c z) := by
  rw [((Fact.out : LinearizationCoordFormulas) m U hm (fun _ => 1) c (planarInfinitesimalGaugeAction m c ξ) z hz (differentiableAt_of_contDiffOn hm.isOpen hc hz) (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_infinitesimalGaugeAction hm hc hξ) hz)).2.2.2.2.2.1]
  simp only [adjointCovDerivRe, adjointCovDerivIm, curvatureReSecondFiber, curvatureImFirstFiber]
  rw [derivAlongReal_secondFiberPotential_gaugeAction hm hc hξ hz, derivAlongImag_firstFiberPotential_gaugeAction hm hc hξ hz, firstFiberPotential_infinitesimalGaugeAction hm hc hξ hz, secondFiberPotential_infinitesimalGaugeAction hm hc hξ hz, potentialRe_infinitesimalGaugeAction hm hc hξ hz,
    potentialIm_infinitesimalGaugeAction hm hc hξ hz]
  simp only [adjointCovDerivRe, adjointCovDerivIm]
  apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective
  simp only [map_add, map_sub, map_neg, map_smul, InfinitesimalGaugeAlgebra.toGaugeAlgebra_bracket]
  simp only [smul_sub, smul_add, mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul, smul_mul_assoc,
    mul_smul_comm, smul_neg, mul_assoc]
  abel

theorem deformation_infinitesimalGaugeAction_component_one : Real.exp (2 * m.logConformalFactor z) • (deformationFirstOrderPart m c (planarInfinitesimalGaugeAction m c ξ) z).fst.snd 1 =
    InfinitesimalGaugeAlgebra.bracket (ξ z) (curvatureReIm m c z + Real.exp (2 * m.logConformalFactor z) • InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (firstFiberPotential c z)) := by
  rw [((Fact.out : LinearizationCoordFormulas) m U hm (fun _ => 1) c (planarInfinitesimalGaugeAction m c ξ) z hz (differentiableAt_of_contDiffOn hm.isOpen hc hz) (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_infinitesimalGaugeAction hm hc hξ) hz)).2.2.2.1]
  simp only [adjointCovDerivRe, adjointCovDerivIm, curvatureReIm]
  rw [derivAlongReal_potentialIm_gaugeAction hm hc hξ hz, derivAlongImag_potentialRe_gaugeAction hm hc hξ hz, derivAlongReal_derivAlongImag_gaugeParameter hm hc hξ hz, firstFiberPotential_infinitesimalGaugeAction hm hc hξ hz, secondFiberPotential_infinitesimalGaugeAction hm hc hξ hz,
    potentialRe_infinitesimalGaugeAction hm hc hξ hz, potentialIm_infinitesimalGaugeAction hm hc hξ hz]
  simp only [adjointCovDerivRe, adjointCovDerivIm]
  apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective
  simp only [map_add, map_sub, map_neg, map_smul, InfinitesimalGaugeAlgebra.toGaugeAlgebra_bracket]
  simp only [smul_sub, smul_add, mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul, smul_mul_assoc,
    mul_smul_comm, smul_neg, mul_assoc]
  abel

theorem deformation_infinitesimalGaugeAction_spinor : Real.exp (m.logConformalFactor z) • ((deformationFirstOrderPart m c (planarInfinitesimalGaugeAction m c ξ) z).snd +
    ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation ((planarInfinitesimalGaugeAction m c ξ z).fst i) (spinorField c z))) = infinitesimalRepresentation (ξ z) (scaledChiralOperator m c (spinorField c) z) := by
  rw [smul_add, ((Fact.out : LinearizationCoordFormulas) m U hm (fun _ => 1) c (planarInfinitesimalGaugeAction m c ξ) z hz (differentiableAt_of_contDiffOn hm.isOpen hc hz) (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_infinitesimalGaugeAction hm hc hξ) hz)).2.2.2.2.2.2.1, Fin.sum_univ_four, symbol_zero_apply, symbol_one_apply, symbol_two_apply, symbol_three_apply]
  simp only [scaledChiralOperator, matterCovDerivRe, matterCovDerivIm]
  rw [derivAlongReal_spinorField_gaugeAction hm hc hξ hz, derivAlongImag_spinorField_gaugeAction hm hc hξ hz, spinorField_infinitesimalGaugeAction hm hc hξ hz, infinitesimalGaugeAction_fst_zero hm hc hξ hz, infinitesimalGaugeAction_fst_one hm hc hξ hz,
    infinitesimalGaugeAction_fst_two hm hc hξ hz, infinitesimalGaugeAction_fst_three hm hc hξ hz]
  simp only [adjointCovDerivRe, adjointCovDerivIm]
  simp only [map_add, map_sub, map_neg, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.infinitesimalAction_bracket, gaugeAction_imaginaryUnitAction, smul_smul, exp_mul_exp_neg, smul_add, smul_sub, smul_neg]
  module

end

section
variable [Fact LinearizationCoordFormulas] [Fact FieldEquationsCoordFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {c : ℂ → FieldSpace} {ξ : ℂ → GaugeAlgebra}
  (hc : ContDiffOn ℝ ∞ c U) (hξ : ContDiffOn ℝ ∞ ξ U) {z : ℂ} (hz : z ∈ U) (t : GaugeFactor 2 2 → ℝ)
include hm hc hξ hz

theorem linearizedEquations_infinitesimalGaugeAction_fst (k : Fin 3) : (linearizedEquations t m c (planarInfinitesimalGaugeAction m c ξ) z).fst k =
    (deformationFirstOrderPart m c (planarInfinitesimalGaugeAction m c ξ) z).fst.snd k - InfinitesimalGaugeAlgebra.bracket (ξ z) (scaledPolarizedMomentMap t (spinorField c z) (spinorField c z) k) := by
  have hL := ((Fact.out : LinearizationCoordFormulas) m U hm t c (planarInfinitesimalGaugeAction m c ξ) z hz (differentiableAt_of_contDiffOn hm.isOpen hc hz)
    (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_infinitesimalGaugeAction hm hc hξ) hz)).2.1
  have h : (linearizedEquations t m c (planarInfinitesimalGaugeAction m c ξ) z).fst k =
      (deformationFirstOrderPart m c (planarInfinitesimalGaugeAction m c ξ) z).fst.snd k + (deformationMassPart t (spinorField c z) (planarInfinitesimalGaugeAction m c ξ z)).fst.snd k := by
    have := congrArg (fun w : DeformationTarget => w.fst.snd k) hL; simpa using this
  rw [h, bracket_scaledPolarizedMomentMap, ← spinorField_infinitesimalGaugeAction hm hc hξ hz]
  simp [deformationMassPart, QuaternionicRepresentation.scaledMomentMap, sub_eq_add_neg, spinorField]

theorem linearizedEquations_infinitesimalGaugeAction_snd : (linearizedEquations t m c (planarInfinitesimalGaugeAction m c ξ) z).snd =
    (deformationFirstOrderPart m c (planarInfinitesimalGaugeAction m c ξ) z).snd + ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation ((planarInfinitesimalGaugeAction m c ξ z).fst i) (spinorField c z)) := by
  have hL := ((Fact.out : LinearizationCoordFormulas) m U hm t c (planarInfinitesimalGaugeAction m c ξ) z hz (differentiableAt_of_contDiffOn hm.isOpen hc hz)
    (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_infinitesimalGaugeAction hm hc hξ) hz)).2.1
  have h : (linearizedEquations t m c (planarInfinitesimalGaugeAction m c ξ) z).snd =
      (deformationFirstOrderPart m c (planarInfinitesimalGaugeAction m c ξ) z).snd + (deformationMassPart t (spinorField c z) (planarInfinitesimalGaugeAction m c ξ z)).snd := by
    have := congrArg (fun w : DeformationTarget => w.snd) hL; simpa using this
  rw [h]; rfl

end

end InfinitesimalGaugeActionComponents

open InfinitesimalGaugeActionComponents PlanarFieldEquations ModelDeformationComplex in
theorem linearizationAlongGaugeOrbit_holds [Fact LinearizationCoordFormulas] [Fact FieldEquationsCoordFormulas] : LinearizationAlongGaugeOrbit := by
  intro m U hm t₀ t' c ξ hc hξ
  refine ⟨contDiffOn_infinitesimalGaugeAction hm hc hξ, fun z hz => ?_⟩
  have hE := (Fact.out : FieldEquationsCoordFormulas) m U hm (doubletCouplings t₀ t') c z hz (differentiableAt_of_contDiffOn hm.isOpen hc hz)
  have e1 : Real.exp (m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  have e2 : Real.exp (2 * m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  have h0 : (linearizedEquations (doubletCouplings t₀ t') m c (planarInfinitesimalGaugeAction m c ξ) z).fst 0 = (equationRep (ξ z) (fieldEquations (doubletCouplings t₀ t') m c z)).fst 0 := by
    apply smul_right_injective GaugeAlgebra e1
    simp only
    rw [linearizedEquations_infinitesimalGaugeAction_fst hm hc hξ hz, equationRep_fst, ← map_smul, hE.2.1, smul_sub, deformation_infinitesimalGaugeAction_component_zero hm hc hξ hz]
    simp only [map_add, map_sub, map_smul]
  have h1 : (linearizedEquations (doubletCouplings t₀ t') m c (planarInfinitesimalGaugeAction m c ξ) z).fst 1 = (equationRep (ξ z) (fieldEquations (doubletCouplings t₀ t') m c z)).fst 1 := by
    apply smul_right_injective GaugeAlgebra e2
    simp only
    rw [linearizedEquations_infinitesimalGaugeAction_fst hm hc hξ hz, equationRep_fst, ← map_smul, hE.2.2.1, smul_sub, deformation_infinitesimalGaugeAction_component_one hm hc hξ hz]
    simp only [map_add, map_sub, map_smul, smul_sub]
    abel
  have h2 : (linearizedEquations (doubletCouplings t₀ t') m c (planarInfinitesimalGaugeAction m c ξ) z).fst 2 = (equationRep (ξ z) (fieldEquations (doubletCouplings t₀ t') m c z)).fst 2 := by
    apply smul_right_injective GaugeAlgebra e1
    simp only
    rw [linearizedEquations_infinitesimalGaugeAction_fst hm hc hξ hz, equationRep_fst, ← map_smul, hE.2.2.2.1, smul_sub, deformation_infinitesimalGaugeAction_component_two hm hc hξ hz]
    simp only [map_add, map_sub, map_smul]
  refine equationSpace_ext (fun k => ?_) ?_
  · fin_cases k
    exacts [h0, h1, h2]
  · apply smul_right_injective MatterSpace e1
    simp only
    rw [linearizedEquations_infinitesimalGaugeAction_snd hm hc hξ hz, equationRep_snd, ← map_smul, hE.1, deformation_infinitesimalGaugeAction_spinor hm hc hξ hz]

instance instFactLinearizationAtInfinity [Fact LinearizationCoordFormulas] [Fact FieldEquationsCoordFormulas] : Fact LinearizationAlongGaugeOrbit :=
  ⟨linearizationAlongGaugeOrbit_holds⟩
end MonopoleEquations
