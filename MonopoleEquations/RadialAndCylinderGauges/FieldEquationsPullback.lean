import MonopoleEquations.RadialAndCylinderGauges.ComplexCoordFiberwiseExtension
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FieldPullbackCovariance
open PlanarFieldEquations

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem frameChange_complexEmbedding (α : ℂ → ℝ) (h : GaugeAmbientAlgebra 2 2) (z : ℂ) : frameChange α h (complexEmbedding z) = rotationLift (α z) h := by
  simp [frameChange, complexCoord_complexEmbedding]

theorem complexEmbedding_mem_preimage {U : Set ℂ} {z : ℂ} (hz : z ∈ U) : complexEmbedding z ∈ planeComplexCoord ⁻¹' U := by
  simp [Set.mem_preimage, complexCoord_complexEmbedding, hz]

theorem liftedPotential_fieldPullback (ψ : ℂ → ℂ) (α : ℂ → ℝ) (h : GaugeAmbientAlgebra 2 2) (m : WarpedMetric) (c : ℂ → FieldSpace) (x : RealFourSpace) :
    liftedPotential (fieldPullback ψ (fun z => rotationLift (α z) h) c) x = transitionPotential m.orthonormalFrame (fiberwiseExtension ψ) (frameChange α h) (liftedPotential c) x := by
  ext i : 1
  simp only [transitionPotential, gaugeTransform, gaugePart_frameChange]
  simp [liftedPotential, fieldPullback, fieldSymmetryAction, pullbackPotential, pullbackTensorMap, complexCoord_fiberwiseExtension, map_sum, map_smul]
  rfl

theorem liftedSpinor_fieldPullback (ψ : ℂ → ℂ) (α : ℂ → ℝ) (h : GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) (x : RealFourSpace) :
    liftedSpinor (fieldPullback ψ (fun z => rotationLift (α z) h) c) x = bifundamentalDoubletFirstRep.positiveAction (frameChange α h x) (liftedSpinor c (fiberwiseExtension ψ x)) := by
  simp [liftedSpinor, fieldPullback, fieldSymmetryAction, complexCoord_fiberwiseExtension, frameChange]

theorem contDiffOn_liftedPotential {U' : Set ℂ} {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U') :
    ContDiffOn ℝ ∞ (liftedPotential c) (planeComplexCoord ⁻¹' U') := by
  have h := (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).contDiff.comp_contDiffOn
    (hc.comp contDiff_complexCoord.contDiffOn (fun x hx => hx : Set.MapsTo planeComplexCoord (planeComplexCoord ⁻¹' U') U'))
  exact h

theorem contDiffOn_liftedSpinor {U' : Set ℂ} {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U') :
    ContDiffOn ℝ ∞ (liftedSpinor c) (planeComplexCoord ⁻¹' U') := by
  have h := (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).contDiff.comp_contDiffOn
    (hc.comp contDiff_complexCoord.contDiffOn (fun x hx => hx : Set.MapsTo planeComplexCoord (planeComplexCoord ⁻¹' U') U'))
  exact h

section
variable {U U' : Set ℂ} {m m' : WarpedMetric} {ψ : ℂ → ℂ} {α : ℂ → ℝ}

theorem contDiffOn_frameChange (hC : ConformalCoordChange U m U' m' ψ α) (h : GaugeAmbientAlgebra 2 2) : ContDiffOn ℝ ∞ (frameChange α h) (planeComplexCoord ⁻¹' U) := by
  have ha : ContDiffOn ℝ ∞ (fun x => α (planeComplexCoord x)) (planeComplexCoord ⁻¹' U) :=
    hC.contDiffOn_arg.comp contDiff_complexCoord.contDiffOn fun x hx => hx
  have h1 : ContDiffOn ℝ ∞ (fun x => quaternionExpJ (-(α (planeComplexCoord x)) / 2)) (planeComplexCoord ⁻¹' U) :=
    contDiff_quaternionExpJ.comp_contDiffOn (ha.neg.div_const 2)
  have h2 : ContDiffOn ℝ ∞ (fun x => quaternionExpJ (α (planeComplexCoord x) / 2)) (planeComplexCoord ⁻¹' U) :=
    contDiff_quaternionExpJ.comp_contDiffOn (ha.div_const 2)
  exact h1.prodMk (h2.prodMk contDiffOn_const)

theorem isTransition_fiberwiseExtension (hC : ConformalCoordChange U m U' m' ψ α) (hW : WarpedFrameFormulas) (hA : FrameChangeActionProperties) {h : GaugeAmbientAlgebra 2 2}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) : IsTransition m.orthonormalFrame (planeComplexCoord ⁻¹' U) m'.orthonormalFrame (planeComplexCoord ⁻¹' U') (fiberwiseExtension ψ) (frameChange α h) where
  isLocalIsometry := isLocalIsometry_fiberwiseExtension hC hW h
  contDiffOn := contDiffOn_frameChange hC h
  mem_unitary := fun _ _ => hA.2.2.2.2.1 _ _ hh

theorem contDiffOn_fieldPullback (hC : ConformalCoordChange U m U' m' ψ α) (hA : FrameChangeActionProperties) (h : GaugeAmbientAlgebra 2 2) {c : ℂ → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c U') : ContDiffOn ℝ ∞ (fieldPullback ψ (fun z => rotationLift (α z) h) c) U := by
  have hr : ContDiffOn ℝ ∞ (fun z => rotationLift (α z) h) U := by
    have h1 : ContDiffOn ℝ ∞ (fun z => quaternionExpJ (-(α z) / 2)) U :=
      contDiff_quaternionExpJ.comp_contDiffOn (hC.contDiffOn_arg.neg.div_const 2)
    have h2 : ContDiffOn ℝ ∞ (fun z => quaternionExpJ (α z / 2)) U :=
      contDiff_quaternionExpJ.comp_contDiffOn (hC.contDiffOn_arg.div_const 2)
    exact h1.prodMk (h2.prodMk contDiffOn_const)
  have hX : ContDiffOn ℝ ∞ (fun z => fieldSymmetryAction (rotationLift (α z) h)) U :=
    hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.comp_contDiffOn hr
  exact hX.clm_apply (hc.comp (contDiffOn_of_conformalCoordChange hC) hC.mapsTo)

theorem volumeDensity_eq_mul_norm_deriv_sq (hC : ConformalCoordChange U m U' m' ψ α) {z : ℂ} (hz : z ∈ U) :
    m.volumeDensity z = m'.volumeDensity (ψ z) * ‖deriv ψ z‖ ^ 2 := by
  rw [hC.deriv_eq z hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, hC.firstFiberWarp_eq z hz, hC.secondFiberWarp_eq z hz]
  have : Real.exp (2 * m.logConformalFactor z) = Real.exp (2 * m'.logConformalFactor (ψ z)) * Real.exp (m.logConformalFactor z - m'.logConformalFactor (ψ z)) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [this]; ring

theorem scalarCurvature_eq_of_conformalCoordChange (hC : ConformalCoordChange U m U' m' ψ α) (hW : WarpedFrameFormulas) {z : ℂ} (hz : z ∈ U) :
    m.scalarCurvature z = m'.scalarCurvature (ψ z) := by
  have := ((Fact.out : NaturalUnderLocalIsometry).curvatureAsTensor_eq_and_scalarCurvature_eq (isLocalIsometry_fiberwiseExtension hC hW 1) (complexEmbedding z) (complexEmbedding_mem_preimage hz)).2
  simp only [WarpedMetric.scalarCurvature]
  rw [this, fiberwiseExtension_complexEmbedding]

theorem fieldEquations_fieldPullback (hC : ConformalCoordChange U m U' m' ψ α) (hW : WarpedFrameFormulas) (hA : FrameChangeActionProperties) {h : GaugeAmbientAlgebra 2 2}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U') {z : ℂ} (hz : z ∈ U)
    (t : GaugeFactor 2 2 → ℝ) :
    fieldEquations t m (fieldPullback ψ (fun z => rotationLift (α z) h) c) z = equationSymmetryAction (rotationLift (α z) h) (fieldEquations t m' c (ψ z)) := by
  have H := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition bifundamentalDoubletFirstRep_isQuaternionicUnitary (isTransition_fiberwiseExtension hC hW hA hh) (contDiffOn_liftedPotential hc) (contDiffOn_liftedSpinor hc)
    (fun x _ => liftedPotential_fieldPullback ψ α h m c x)).1 (fun x _ => liftedSpinor_fieldPullback ψ α h c x) (complexEmbedding z) (complexEmbedding_mem_preimage hz)
  rw [fiberwiseExtension_complexEmbedding, frameChange_complexEmbedding] at H
  simp only [fieldEquations, H.1, H.2 t, gaugePart_frameChange]
  rfl

end
end FieldPullbackCovariance
end MonopoleEquations
