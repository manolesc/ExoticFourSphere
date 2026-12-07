import MonopoleEquations.RadialAndCylinderGauges.LiftedSpinorCurrent
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SpinorCurrentSumOfSquares
open PlanarFieldEquations

theorem contDiff_couplingWeightedNormSq (t : GaugeFactor 2 2 → ℝ) : ContDiff ℝ ∞ (couplingWeightedNormSq t) := by
  show ContDiff ℝ ∞ (fun η : SelfDualTensor GaugeAlgebra => ∑ a, ∑ α : GaugeAlgebraBasisIndex 2 2, (η a α) ^ 2 / t α.factor)
  refine ContDiff.sum fun a _ => ContDiff.sum fun α _ => ?_
  have h1 : ContDiff ℝ ∞ (fun η : SelfDualTensor GaugeAlgebra => η a) := (contDiff_piLp 2).1 contDiff_id a
  have h2 : ContDiff ℝ ∞ (fun ξ : GaugeAlgebra => ξ α) := (contDiff_piLp 2).1 contDiff_id α
  have : ContDiff ℝ ∞ (fun η : SelfDualTensor GaugeAlgebra => η a α) := h2.comp h1
  exact (this.pow 2).div_const _

theorem contDiff_doubletFirstDefect (t₀ t' : ℝ) : ContDiff ℝ ∞ (doubletFirstDefect t₀ t') := by
  have hq : doubletFirstDefect t₀ t' = fun v => bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings t₀ t') v - (‖v‖ ^ 2) ^ 2 / 3 := funext fun v => by
    have := ((Fact.out : DoubletFirstMomentNormSqDecomp) t₀ t' v).1
    rw [this]; ring
  rw [hq]
  exact (bifundamentalDoubletFirstRep.contDiff_weightedMomentMapNormSq _).sub (((contDiff_norm_sq ℝ).pow 2).div_const 3)

theorem mapsTo_complexEmbedding_preimage_complexCoord {U : Set ℂ} : Set.MapsTo complexEmbedding U (planeComplexCoord ⁻¹' U) := fun z hz => by
  show planeComplexCoord (complexEmbedding z) ∈ U; rw [complexCoord_complexEmbedding]; exact hz

theorem contDiffOn_defectDensity [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} {c : ℂ → FieldSpace} (hm : m.IsSmoothPositiveOn U)
    (hc : ContDiffOn ℝ ∞ c U) (t₀ t' : ℝ) : ContDiffOn ℝ ∞ (planarDefectDensity t₀ t' m c) U := by
  obtain ⟨hwf, hA, hΦ⟩ := orthonormalFrame_isSmoothOn_and_lifted_contDiffOn hm hc
  have hP := ((Fact.out : GaugeConnectionIdentities).connections_isMetricOn QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary hwf hA).2.1
  have hfs := ((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature hwf hA).2.1
  have hl := contDiff_complexEmbedding.contDiffOn (s := U)
  have hcov : ContDiffOn ℝ ∞ (fun z => covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding z)) U :=
    (contDiffOn_covariantDeriv hwf hP.contDiffOn hΦ).comp hl mapsTo_complexEmbedding_preimage_complexCoord
  have hfM : ContDiffOn ℝ ∞ (fun z => antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z)) U :=
    ((antiSelfDualComponents GaugeAlgebra).contDiff.comp_contDiffOn hfs).comp hl mapsTo_complexEmbedding_preimage_complexCoord
  have hsc : ContDiffOn ℝ ∞ (fun z => m.orthonormalFrame.scalarCurvature (complexEmbedding z)) U :=
    (Frame.IsSmoothOn.contDiffOn_scalarCurvature hwf).comp hl mapsTo_complexEmbedding_preimage_complexCoord
  have hph := contDiffOn_spinorField hc
  show ContDiffOn ℝ ∞ (fun z => 2 * ‖covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding z)‖ ^ 2 +
    couplingWeightedNormSq (doubletCouplings t₀ t') (antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z)) + doubletFirstDefect t₀ t' (spinorField c z) +
    (‖spinorField c z‖ ^ 2 + 3 / 4 * m.orthonormalFrame.scalarCurvature (complexEmbedding z)) ^ 2 / 3) U
  exact (((contDiffOn_const.mul ((contDiff_norm_sq ℝ).comp_contDiffOn hcov)).add
    ((contDiff_couplingWeightedNormSq _).comp_contDiffOn hfM)).add ((contDiff_doubletFirstDefect t₀ t').comp_contDiffOn hph)).add
    ((((contDiff_norm_sq ℝ).comp_contDiffOn hph).add (contDiffOn_const.mul hsc)).pow 2 |>.div_const 3)
end SpinorCurrentSumOfSquares
open SpinorCurrentSumOfSquares PlanarFieldEquations

theorem pointwiseSumOfSquaresIdentity_of_warpedFormulas [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] [Fact WarpedCurvatureDivergenceFormulas] [Fact FieldEquationsCoordFormulas] : PointwiseSumOfSquaresIdentity := by
  intro m U hm t₀ t' c h₀ h' hc
  have ho := hm.isOpen
  set t := doubletCouplings t₀ t' with ht
  have hδ := contDiffOn_weightedFirstFiberPotential hm hc
  have hμ := contDiffOn_weightedSecondFiberPotential hm hc
  have hW : ContDiffOn ℝ ∞ m.fiberWarpProduct U := hm.contDiffOn_firstFiberWarp.mul hm.contDiffOn_secondFiberWarp
  have hE : ContDiffOn ℝ ∞ (fun y => Real.exp (m.logConformalFactor y)) U := Real.contDiff_exp.comp_contDiffOn hm.contDiffOn_logConformalFactor
  have hX1 : ContDiffOn ℝ ∞ (fun y => 4 * couplingWeightedInner t (weightedFirstFiberPotential m c y) (adjointCovDerivIm m c (weightedSecondFiberPotential m c) y)) U :=
    contDiffOn_const.mul (contDiffOn_couplingWeightedInner t hδ (contDiffOn_adjointCovDerivIm hm hc hμ))
  have hX2 : ContDiffOn ℝ ∞ (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * spinorCurrent t m c 0 y) U :=
    (hW.mul hE).mul (contDiffOn_spinorCurrent hm hc t 0)
  have hY1 : ContDiffOn ℝ ∞ (fun y => -4 * couplingWeightedInner t (weightedFirstFiberPotential m c y) (adjointCovDerivRe m c (weightedSecondFiberPotential m c) y)) U :=
    contDiffOn_const.mul (contDiffOn_couplingWeightedInner t hδ (contDiffOn_adjointCovDerivRe hm hc hμ))
  have hY2 : ContDiffOn ℝ ∞ (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * spinorCurrent t m c 2 y) U :=
    (hW.mul hE).mul (contDiffOn_spinorCurrent hm hc t 2)
  have hXt : sumOfSquaresCurrentRe t m c = fun y => 4 * couplingWeightedInner t (weightedFirstFiberPotential m c y) (adjointCovDerivIm m c (weightedSecondFiberPotential m c) y) +
      2 * (m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * spinorCurrent t m c 0 y) := by
    funext y; simp only [sumOfSquaresCurrentRe]; ring
  have hXh : sumOfSquaresCurrentIm t m c = fun y => -4 * couplingWeightedInner t (weightedFirstFiberPotential m c y) (adjointCovDerivRe m c (weightedSecondFiberPotential m c) y) +
      2 * (m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * spinorCurrent t m c 2 y) := by
    funext y; simp only [sumOfSquaresCurrentIm]; ring
  refine ⟨?_, ?_, contDiffOn_defectDensity hm hc t₀ t', fun z hz => ?_⟩
  · rw [hXt]; exact hX1.add (contDiffOn_const.mul hX2)
  · rw [hXh]; exact hY1.add (contDiffOn_const.mul hY2)
  have hx : complexEmbedding z ∈ planeComplexCoord ⁻¹' U := mapsTo_complexEmbedding_preimage_complexCoord hz
  have hdt : derivAlongReal (sumOfSquaresCurrentRe t m c) z = derivAlongReal (fun y => 4 * couplingWeightedInner t (weightedFirstFiberPotential m c y) (adjointCovDerivIm m c (weightedSecondFiberPotential m c) y)) z +
      2 * derivAlongReal (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * spinorCurrent t m c 0 y) z := by
    rw [hXt]; simp only [derivAlongReal]
    rw [fderiv_add_apply (differentiableAt_of_contDiffOn_of_isOpen hX1 ho hz) (differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_const.mul hX2) ho hz), fderiv_const_mul_apply (differentiableAt_of_contDiffOn_of_isOpen hX2 ho hz)]
  have hdh : derivAlongImag (sumOfSquaresCurrentIm t m c) z = derivAlongImag (fun y => -4 * couplingWeightedInner t (weightedFirstFiberPotential m c y) (adjointCovDerivRe m c (weightedSecondFiberPotential m c) y)) z +
      2 * derivAlongImag (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * spinorCurrent t m c 2 y) z := by
    rw [hXh]; simp only [derivAlongImag]
    rw [fderiv_add_apply (differentiableAt_of_contDiffOn_of_isOpen hY1 ho hz) (differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_const.mul hY2) ho hz), fderiv_const_mul_apply (differentiableAt_of_contDiffOn_of_isOpen hY2 ho hz)]
  have hΦz : liftedSpinor c (complexEmbedding z) = spinorField c z := by simp only [liftedSpinor, complexCoord_complexEmbedding]; rfl
  have hdv := divergence_liftedSpinorCurrent_eq hm hc hx
  have hk1 := volumeDensity_mul_divergence_liftedSpinorCurrent hm hc t hz
  have hk2a := normSq_selfDual_sub_antiSelfDual_mul_volumeDensity t hm hc hz
  have hk2b := derivAlongReal_add_derivAlongImag_inner_fiberPotentials t hm hc hz
  have hn := couplingWeightedNormSq_sub_scaledMomentMap t (doubletCouplings_ne_zero h₀ h') (selfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z)) (liftedSpinor c (complexEmbedding z))
  have hdef := ((Fact.out : DoubletFirstMomentNormSqDecomp) t₀ t' (liftedSpinor c (complexEmbedding z))).1
  have hQd : equationWeightedNormSq t (fieldEquations t m c z) = 2 * ‖bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor c) (complexEmbedding z)‖ ^ 2 +
      couplingWeightedNormSq t (selfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z) - bifundamentalDoubletFirstRep.scaledMomentMap t (liftedSpinor c (complexEmbedding z)) (liftedSpinor c (complexEmbedding z))) := rfl
  have hdfc : planarDefectDensity t₀ t' m c z = 2 * ‖covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding z)‖ ^ 2 +
      couplingWeightedNormSq t (antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z)) + doubletFirstDefect t₀ t' (liftedSpinor c (complexEmbedding z)) +
      (‖liftedSpinor c (complexEmbedding z)‖ ^ 2 + 3 / 4 * m.orthonormalFrame.scalarCurvature (complexEmbedding z)) ^ 2 / 3 := by
    rw [hΦz]; rfl
  have hsc : m.scalarCurvature z = m.orthonormalFrame.scalarCurvature (complexEmbedding z) := rfl
  rw [hQd, hdfc, hdt, hdh, hsc, hn]
  linear_combination m.volumeDensity z * hdef - 2 * m.volumeDensity z * hdv + 2 * hk1 + hk2a - hk2b

instance instFactSumOfSquaresIdentity [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] [Fact WarpedCurvatureDivergenceFormulas]
    [Fact FieldEquationsCoordFormulas] : Fact PointwiseSumOfSquaresIdentity := ⟨pointwiseSumOfSquaresIdentity_of_warpedFormulas⟩
end MonopoleEquations
