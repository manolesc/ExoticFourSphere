import MonopoleEquations.RadialAndCylinderGauges.GaugeActionComplexCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace GaugeActionFormulas
open PlanarFieldEquations

private theorem continuousSMul_fieldStrength : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul
attribute [local instance] continuousSMul_equationSpace continuousSMul_fieldStrength

def constantSpinLift (g : ℂ → GaugeAmbientAlgebra 2 2) (x : RealFourSpace) : SpinGaugeMonoid 2 2 := ((1 : ℍ), (1 : ℍ), g (planeComplexCoord x))

theorem contDiffOn_liftedPotential {U : Set ℂ} {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (liftedPotential c) (planeComplexCoord ⁻¹' U) :=
  ((orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc).comp contDiff_complexCoord.contDiffOn fun _ hx => hx

theorem contDiffOn_liftedSpinor {U : Set ℂ} {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (liftedSpinor c) (planeComplexCoord ⁻¹' U) :=
  ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc).comp contDiff_complexCoord.contDiffOn fun _ hx => hx

theorem liftedPotential_gaugeAction [Fact InvariantUnderFiberTranslations] (m : WarpedMetric) (g : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) :
    liftedPotential (planarGaugeAction m g c) = gaugeTransform m.orthonormalFrame (fun x => g (planeComplexCoord x)) (liftedPotential c) :=
  (((Fact.out : InvariantUnderFiberTranslations) m 0 c c 0 0).2.2.2.2.2.2.1 g).symm

theorem liftedPotential_gaugeAction_eq_transitionPotential [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) (c : ℂ → FieldSpace) :
    ∀ x ∈ planeComplexCoord ⁻¹' U, liftedPotential (planarGaugeAction m g c) x = transitionPotential m.orthonormalFrame id (constantSpinLift g) (liftedPotential c) x := by
  intro x _
  rw [liftedPotential_gaugeAction]
  exact congrFun ((isTransition_and_transitionPotential_eq_gaugeTransform hm hg).2 (liftedPotential c)).symm x

theorem liftedSpinor_gaugeAction (m : WarpedMetric) (g : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) (x : RealFourSpace) :
    liftedSpinor (planarGaugeAction m g c) x = bifundamentalDoubletFirstRep.positiveAction (constantSpinLift g x) (liftedSpinor c (id x)) := by
  simp [liftedSpinor, planarGaugeAction, constantSpinLift, positiveAction_one_one]

theorem pullback_id_frameChange_one_one {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Γ : Connection W) (g : ℂ → GaugeAmbientAlgebra 2 2) :
    Γ.pullback id (SpinGaugeMonoid.frameChange fun x => ((1 : ℍ), (1 : ℍ), g (planeComplexCoord x))) = Γ := by
  funext x i
  simp [Connection.pullback, SpinGaugeMonoid.frameChange, leftRightMulCLM_one_one]

theorem isParallel_groupAction_positiveSpinorConnection [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) (c : ℂ → FieldSpace) :
    IsParallel m.orthonormalFrame (planeComplexCoord ⁻¹' U) (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential (planarGaugeAction m g c)))
      (fun x => bifundamentalDoubletFirstRep.groupAction (g (planeComplexCoord x))) := by
  have h := ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint bifundamentalDoubletFirstRep_isQuaternionicUnitary (isTransition_and_transitionPotential_eq_gaugeTransform hm hg).1 (liftedPotential_gaugeAction_eq_transitionPotential hm hg c)).1
  rw [pullback_id_frameChange_one_one] at h
  simpa [positiveAction_one_one] using h

theorem isParallel_adjointAction_adjointConnection [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) (c : ℂ → FieldSpace) :
    IsParallel m.orthonormalFrame (planeComplexCoord ⁻¹' U) (adjointConnection (liftedPotential c)) (adjointConnection (liftedPotential (planarGaugeAction m g c)))
      (fun x => InfinitesimalGaugeAlgebra.adjointAction (g (planeComplexCoord x))) := by
  have h := ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint (P := bifundamentalDoubletFirstRep) bifundamentalDoubletFirstRep_isQuaternionicUnitary (isTransition_and_transitionPotential_eq_gaugeTransform hm hg).1 (liftedPotential_gaugeAction_eq_transitionPotential hm hg c)).2.2
  rw [pullback_id_frameChange_one_one] at h
  simpa [SpinGaugeMonoid.gaugePart, constantSpinLift] using h

theorem fieldEquations_gaugeAction [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) (t : GaugeFactor 2 2 → ℝ) {z : ℂ} (hz : z ∈ U) :
    fieldEquations t m (planarGaugeAction m g c) z = equationSymmetryAction (1, 1, g z) (fieldEquations t m c z) := by
  have h := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition bifundamentalDoubletFirstRep_isQuaternionicUnitary (isTransition_and_transitionPotential_eq_gaugeTransform hm hg).1 (contDiffOn_liftedPotential hc) (contDiffOn_liftedSpinor hc) (liftedPotential_gaugeAction_eq_transitionPotential hm hg c)).1
    (fun x _ => liftedSpinor_gaugeAction m g c x) (complexEmbedding z) (complexEmbedding_mem_preimage hz)
  simp only [SpinGaugeMonoid.gaugePart, id, complexCoord_complexEmbedding] at h
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact h.2 t
  · exact h.1

theorem differentiableAt_comp_complexCoord {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) : DifferentiableAt ℝ (fun y => f (planeComplexCoord y)) (complexEmbedding z) := by
  have h := contDiff_complexCoord.differentiable (by simp) (complexEmbedding z)
  rw [← complexCoord_complexEmbedding z] at hf
  exact hf.comp _ h

theorem spinorCovariantDeriv_gaugeAction [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) (c : ℂ → FieldSpace) {z : ℂ} (hz : z ∈ U) {f : ℂ → MatterSpace} (hf : DifferentiableAt ℝ f z) (j : Fin 4) :
    spinorCovariantDeriv m (planarGaugeAction m g c) (fun y => bifundamentalDoubletFirstRep.groupAction (g y) (f y)) z j = bifundamentalDoubletFirstRep.groupAction (g z) (spinorCovariantDeriv m c f z j) := by
  have h := (Fact.out : ParallelMapProperties).covariantDerivAlong_map_eq (isOpen_complexCoord_preimage hm) (isParallel_groupAction_positiveSpinorConnection hm hg c) (complexEmbedding z) (complexEmbedding_mem_preimage hz)
    (differentiableAt_comp_complexCoord hf) j
  rw [complexCoord_complexEmbedding] at h
  exact h

theorem divergence_gaugeAction [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) (c : ℂ → FieldSpace) {z : ℂ} (hz : z ∈ U) {a : RealFourSpace → CotangentTensor GaugeAlgebra} (ha : DifferentiableAt ℝ a (complexEmbedding z)) :
    divergence m.orthonormalFrame (adjointConnection (liftedPotential (planarGaugeAction m g c))) (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g (planeComplexCoord y))) (a y)) (complexEmbedding z) =
      InfinitesimalGaugeAlgebra.adjointAction (g z) (divergence m.orthonormalFrame (adjointConnection (liftedPotential c)) a (complexEmbedding z)) := by
  have hT := ((Fact.out : ParallelMapProperties).isParallel_cotangentTensorMap (isOpen_complexCoord_preimage hm) (isParallel_adjointAction_adjointConnection hm hg c)).1
  unfold divergence
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (Fact.out : ParallelMapProperties).covariantDerivAlong_map_eq (isOpen_complexCoord_preimage hm) hT (complexEmbedding z) (complexEmbedding_mem_preimage hz) ha i
  simp only [covariantDeriv_apply]
  rw [h, cotangentTensorMap_one_apply, complexCoord_complexEmbedding]

theorem adjointCovDerivIm_eq_smul_covariantDerivAlong [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (c : ℂ → FieldSpace) {z : ℂ} (hz : z ∈ U)
    {f : ℂ → GaugeAlgebra} (hf : DifferentiableAt ℝ f z) :
    adjointCovDerivIm m c f z = Real.exp (m.logConformalFactor z) • covariantDerivAlong m.orthonormalFrame (adjointConnection (liftedPotential c)) 2 (fun x => f (planeComplexCoord x)) (complexEmbedding z) := by
  obtain ⟨_, _, h2, _⟩ := directionalDeriv_comp_complexCoord hm f hz hf
  simp [covariantDerivAlong, h2, adjointConnection, liftedPotential, complexCoord_complexEmbedding, adjointCovDerivIm, potentialIm, smul_add, smul_smul, ← Real.exp_add, map_smul]

theorem adjointCovDerivRe_eq_smul_covariantDerivAlong [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (c : ℂ → FieldSpace) {z : ℂ} (hz : z ∈ U)
    {f : ℂ → GaugeAlgebra} (hf : DifferentiableAt ℝ f z) :
    adjointCovDerivRe m c f z = Real.exp (m.logConformalFactor z) • covariantDerivAlong m.orthonormalFrame (adjointConnection (liftedPotential c)) 0 (fun x => f (planeComplexCoord x)) (complexEmbedding z) := by
  obtain ⟨h0, _, _, _⟩ := directionalDeriv_comp_complexCoord hm f hz hf
  simp [covariantDerivAlong, h0, adjointConnection, liftedPotential, complexCoord_complexEmbedding, adjointCovDerivRe, potentialRe, smul_add, smul_smul, ← Real.exp_add, map_smul]

theorem differentiableAt_adjointAction {g : ℂ → GaugeAmbientAlgebra 2 2} {f : ℂ → GaugeAlgebra} {z : ℂ} (hg : DifferentiableAt ℝ g z) (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (f y)) z :=
  ((InfinitesimalGaugeAlgebra.contDiff_adjointAction.differentiable (by simp) (g z)).comp z hg).clm_apply hf

theorem adjointCovDerivIm_gaugeAction [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) (c : ℂ → FieldSpace) {z : ℂ} (hz : z ∈ U) {f : ℂ → GaugeAlgebra} (hf : DifferentiableAt ℝ f z) :
    adjointCovDerivIm m (planarGaugeAction m g c) (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (f y)) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (adjointCovDerivIm m c f z) := by
  have hgd := differentiableAt_of_contDiffOn hm.isOpen hg.contDiffOn hz
  rw [adjointCovDerivIm_eq_smul_covariantDerivAlong hm _ hz (differentiableAt_adjointAction hgd hf), adjointCovDerivIm_eq_smul_covariantDerivAlong hm c hz hf]
  have h := (Fact.out : ParallelMapProperties).covariantDerivAlong_map_eq (isOpen_complexCoord_preimage hm) (isParallel_adjointAction_adjointConnection hm hg c) (complexEmbedding z) (complexEmbedding_mem_preimage hz)
    (differentiableAt_comp_complexCoord hf) 2
  rw [complexCoord_complexEmbedding] at h
  rw [h, map_smul]

theorem adjointCovDerivRe_gaugeAction [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) (c : ℂ → FieldSpace) {z : ℂ} (hz : z ∈ U) {f : ℂ → GaugeAlgebra} (hf : DifferentiableAt ℝ f z) :
    adjointCovDerivRe m (planarGaugeAction m g c) (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (f y)) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (adjointCovDerivRe m c f z) := by
  have hgd := differentiableAt_of_contDiffOn hm.isOpen hg.contDiffOn hz
  rw [adjointCovDerivRe_eq_smul_covariantDerivAlong hm _ hz (differentiableAt_adjointAction hgd hf), adjointCovDerivRe_eq_smul_covariantDerivAlong hm c hz hf]
  have h := (Fact.out : ParallelMapProperties).covariantDerivAlong_map_eq (isOpen_complexCoord_preimage hm) (isParallel_adjointAction_adjointConnection hm hg c) (complexEmbedding z) (complexEmbedding_mem_preimage hz)
    (differentiableAt_comp_complexCoord hf) 0
  rw [complexCoord_complexEmbedding] at h
  rw [h, map_smul]

theorem adjointCovDerivIm_congr_of_eventuallyEq (m : WarpedMetric) (c : ℂ → FieldSpace) {f f' : ℂ → GaugeAlgebra} {z : ℂ} (h : f =ᶠ[𝓝 z] f') :
    adjointCovDerivIm m c f z = adjointCovDerivIm m c f' z := by
  simp only [adjointCovDerivIm, derivAlongImag, h.fderiv_eq, h.eq_of_nhds]

theorem adjointCovDerivRe_congr_of_eventuallyEq (m : WarpedMetric) (c : ℂ → FieldSpace) {f f' : ℂ → GaugeAlgebra} {z : ℂ} (h : f =ᶠ[𝓝 z] f') :
    adjointCovDerivRe m c f z = adjointCovDerivRe m c f' z := by
  simp only [adjointCovDerivRe, derivAlongReal, h.fderiv_eq, h.eq_of_nhds]

theorem antiSelfDualFieldStrength_gaugeAction [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U) :
    antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential (planarGaugeAction m g c)) (complexEmbedding z) = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g z)) (antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z)) := by
  have h := ((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition (isTransition_and_transitionPotential_eq_gaugeTransform hm hg).1 (contDiffOn_liftedPotential hc) (liftedPotential_gaugeAction_eq_transitionPotential hm hg c) (complexEmbedding z)
    (complexEmbedding_mem_preimage hz)).2.2.1
  simpa [SpinGaugeMonoid.gaugePart, id, complexCoord_complexEmbedding] using h

end GaugeActionFormulas
end MonopoleEquations
