import MonopoleEquations.RadialAndCylinderGauges.GaugeCovarianceOfFieldEquations
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace GaugeActionFormulas
open PlanarFieldEquations
private theorem continuousSMul_fieldStrength : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul
attribute [local instance] continuousSMul_equationSpace continuousSMul_fieldStrength

theorem curvatureReIm_gaugeAction [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] [Fact FieldEquationsCoordFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U)
    {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U) :
    curvatureReIm m (planarGaugeAction m g c) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (curvatureReIm m c z) := by
  have hgd := differentiableAt_of_contDiffOn hm.isOpen hg.contDiffOn hz
  have hEg := ((Fact.out : FieldEquationsCoordFormulas) m U hm (fun _ => 0) (planarGaugeAction m g c) z hz
    (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_gaugeAction hm hg hc) hz)).2.2.2.2.2.1
  have hEc := ((Fact.out : FieldEquationsCoordFormulas) m U hm (fun _ => 0) c z hz (differentiableAt_of_contDiffOn hm.isOpen hc hz)).2.2.2.2.2.1
  have h1 : curvatureReIm m (planarGaugeAction m g c) z = Real.exp (2 * m.logConformalFactor z) • antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential (planarGaugeAction m g c)) (complexEmbedding z) 1 +
      Real.exp (2 * m.logConformalFactor z) • InfinitesimalGaugeAlgebra.bracket (secondFiberPotential (planarGaugeAction m g c) z) (firstFiberPotential (planarGaugeAction m g c) z) := by
    rw [hEg, sub_add_cancel]
  have h2 : curvatureReIm m c z = Real.exp (2 * m.logConformalFactor z) • antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z) 1 +
      Real.exp (2 * m.logConformalFactor z) • InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (firstFiberPotential c z) := by
    rw [hEc, sub_add_cancel]
  rw [h1, h2, antiSelfDualFieldStrength_gaugeAction hm hg hc hz, selfDualTensorMap_one_apply, secondFiberPotential_gaugeAction hm c hz hgd, firstFiberPotential_gaugeAction hm c hz hgd,
    ← InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary (hg.mem_unitary z hz), map_add, map_smul, map_smul]

theorem norm_sq_spinorCovariantDeriv_gaugeAction [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U) :
    ‖spinorCovariantDeriv m (planarGaugeAction m g c) (spinorField (planarGaugeAction m g c)) z‖ ^ 2 = ‖spinorCovariantDeriv m c (spinorField c) z‖ ^ 2 := by
  have hf : DifferentiableAt ℝ (spinorField c) z := differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_field_snd hc) hz
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := spinorCovariantDeriv_gaugeAction hm hg c hz hf j
  change ‖spinorCovariantDeriv m (planarGaugeAction m g c) (fun y => bifundamentalDoubletFirstRep.groupAction (g y) (spinorField c y)) z j‖ ^ 2 = _
  rw [this, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (hg.mem_unitary z hz)]

theorem defectDensity_gaugeAction [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U) (t₀ t' : ℝ) :
    planarDefectDensity t₀ t' m (planarGaugeAction m g c) z = planarDefectDensity t₀ t' m c z := by
  have e1 := norm_sq_spinorCovariantDeriv_gaugeAction hm hg hc hz
  change 2 * ‖spinorCovariantDeriv m (planarGaugeAction m g c) (spinorField (planarGaugeAction m g c)) z‖ ^ 2 + _ + _ + _ =
    2 * ‖spinorCovariantDeriv m c (spinorField c) z‖ ^ 2 + _ + _ + _
  rw [e1, antiSelfDualFieldStrength_gaugeAction hm hg hc hz, couplingWeightedNormSq_selfDualTensorMap_adjointAction _ (hg.mem_unitary z hz), gaugeAction_snd, FirstRepDefectZeroSet.doubletFirstDefect_groupAction _ _ (hg.mem_unitary z hz),
    bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (hg.mem_unitary z hz)]

theorem spinorCurrent_gaugeAction [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U) (t : GaugeFactor 2 2 → ℝ) (j : Fin 4) :
    spinorCurrent t m (planarGaugeAction m g c) j z = spinorCurrent t m c j z := by
  have hf : DifferentiableAt ℝ (spinorField c) z := differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_field_snd hc) hz
  have hu := hg.mem_unitary z hz
  unfold spinorCurrent
  rw [fieldEquations_gaugeAction hm hg hc t hz, equationSymmetryAction_one_one_snd]
  change ⟪bifundamentalDoubletFirstRep.symbol j (bifundamentalDoubletFirstRep.groupAction (g z) (spinorField c z)), _⟫ -
    ⟪bifundamentalDoubletFirstRep.groupAction (g z) (spinorField c z), spinorCovariantDeriv m (planarGaugeAction m g c) (fun y => bifundamentalDoubletFirstRep.groupAction (g y) (spinorField c y)) z j⟫ = _
  rw [spinorCovariantDeriv_gaugeAction hm hg c hz hf j, symbol_groupAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_groupAction hu, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_groupAction hu]

theorem weightedSecondFiberPotential_gaugeAction_eventuallyEq [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g)
    (c : ℂ → FieldSpace) {z : ℂ} (hz : z ∈ U) :
    weightedSecondFiberPotential m (planarGaugeAction m g c) =ᶠ[𝓝 z] fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (weightedSecondFiberPotential m c y) := by
  filter_upwards [hm.isOpen.mem_nhds hz] with y hy
  simp only [weightedSecondFiberPotential]
  rw [secondFiberPotential_gaugeAction hm c hy (differentiableAt_of_contDiffOn hm.isOpen hg.contDiffOn hy), map_smul]

theorem differentiableAt_weightedSecondFiberPotential {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) {z : ℂ}
    (hz : z ∈ U) : DifferentiableAt ℝ (weightedSecondFiberPotential m c) z :=
  differentiableAt_of_contDiffOn hm.isOpen (hm.contDiffOn_secondFiberWarp.smul (contDiffOn_fst_apply hc 3)) hz

theorem sumOfSquaresCurrent_gaugeAction [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U) (t : GaugeFactor 2 2 → ℝ) :
    sumOfSquaresCurrentRe t m (planarGaugeAction m g c) z = sumOfSquaresCurrentRe t m c z ∧ sumOfSquaresCurrentIm t m (planarGaugeAction m g c) z = sumOfSquaresCurrentIm t m c z := by
  have hgd := differentiableAt_of_contDiffOn hm.isOpen hg.contDiffOn hz
  have hδ : weightedFirstFiberPotential m (planarGaugeAction m g c) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (weightedFirstFiberPotential m c z) := by
    simp only [weightedFirstFiberPotential]; rw [firstFiberPotential_gaugeAction hm c hz hgd, map_smul]
  have hh : adjointCovDerivIm m (planarGaugeAction m g c) (weightedSecondFiberPotential m (planarGaugeAction m g c)) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (adjointCovDerivIm m c (weightedSecondFiberPotential m c) z) := by
    rw [adjointCovDerivIm_congr_of_eventuallyEq m _ (weightedSecondFiberPotential_gaugeAction_eventuallyEq hm hg c hz), adjointCovDerivIm_gaugeAction hm hg c hz (differentiableAt_weightedSecondFiberPotential hm hc hz)]
  have ht : adjointCovDerivRe m (planarGaugeAction m g c) (weightedSecondFiberPotential m (planarGaugeAction m g c)) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (adjointCovDerivRe m c (weightedSecondFiberPotential m c) z) := by
    rw [adjointCovDerivRe_congr_of_eventuallyEq m _ (weightedSecondFiberPotential_gaugeAction_eventuallyEq hm hg c hz), adjointCovDerivRe_gaugeAction hm hg c hz (differentiableAt_weightedSecondFiberPotential hm hc hz)]
  constructor
  · simp only [sumOfSquaresCurrentRe]; rw [hδ, hh, couplingWeightedInner_adjointAction t (hg.mem_unitary z hz), spinorCurrent_gaugeAction hm hg hc hz]
  · simp only [sumOfSquaresCurrentIm]; rw [hδ, ht, couplingWeightedInner_adjointAction t (hg.mem_unitary z hz), spinorCurrent_gaugeAction hm hg hc hz]

theorem perturbedEquations_gaugeAction [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U) (e : ℂ → BoundedPolynomialMap)
    (t : GaugeFactor 2 2 → ℝ) (he : (e z).IsEquivariant) :
    perturbedEquations t m e (planarGaugeAction m g c) z = equationSymmetryAction (1, 1, g z) (perturbedEquations t m e c z) := by
  unfold perturbedEquations
  rw [fieldEquations_gaugeAction hm hg hc t hz, gaugeAction_snd, eval_groupAction_of_isEquivariant he (hg.mem_unitary z hz), map_sub]

end GaugeActionFormulas
end MonopoleEquations
