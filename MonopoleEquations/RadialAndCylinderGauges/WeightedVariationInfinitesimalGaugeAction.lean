import MonopoleEquations.RadialAndCylinderGauges.InfinitesimalGaugeActionSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FieldGaugeAction
open PlanarFieldEquations

theorem derivAlong_toGaugeAlgebra {ξ : ℂ → GaugeAlgebra} (hξ : ContDiffOn ℝ ∞ ξ puncturedPlane) {z : ℂ} (hz : z ∈ puncturedPlane) :
    derivAlongReal (fun z => InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z)) z = InfinitesimalGaugeAlgebra.toGaugeAlgebra (derivAlongReal ξ z) ∧ derivAlongImag (fun z => InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z)) z = InfinitesimalGaugeAlgebra.toGaugeAlgebra (derivAlongImag ξ z) := by
  have hd : DifferentiableAt ℝ ξ z := (hξ.differentiableOn (by simp)).differentiableAt (isOpen_puncturedPlane.mem_nhds hz)
  have h : HasFDerivAt (fun z => InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z)) ((InfinitesimalGaugeAlgebra.toGaugeAlgebra : GaugeAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2).comp (fderiv ℝ ξ z)) z := by
    have := (InfinitesimalGaugeAlgebra.toGaugeAlgebra : GaugeAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2).hasFDerivAt.comp z hd.hasFDerivAt; exact this
  simp only [derivAlongReal, derivAlongImag, h.fderiv]
  exact ⟨rfl, rfl⟩

variable [Fact FrameChangeActionProperties] [Fact WeightedAlgebraMapProperties] [Fact AwayFromOriginCalculus] [Fact ScaledDerivBigOCalculus] [Fact WeightedVariationCharacterization] [Fact InterpolatedMetricFamilyProperties] [Fact LinearizationCoordFormulas]

theorem weightedVariation_infinitesimalGaugeAction {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y : Fin 4 → ℝ} {c : ℂ → FieldSpace} {ξ : ℂ → GaugeAlgebra}
    (hc : WeightedConfiguration τ y c) (hξ : WeightedInfinitesimalGauge y ξ) : WeightedVariation τ (planarInfinitesimalGaugeAction (warpedMetric τ) c ξ) := by
  have hm := warpedMetric_isSmoothPositiveOn hτ
  obtain ⟨csm, ceq, -, cB, cAt, cAh, -, -, -, tAt, tAh, t1, t3, tp, -⟩ := ((Fact.out : WeightedVariationCharacterization) τ hτ).2.2 y c hc
  have eξ : ξ = fun z => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z)) := funext fun z => (InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra _).symm
  have ξsm : ContDiffOn ℝ ∞ ξ puncturedPlane := by rw [eξ]; exact InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp_contDiffOn hξ.contDiffOn
  have ξfar : AllDerivsWeightedL2AwayFromOrigin ξ := by
    have := allDerivsWeightedL2AwayFromOrigin_continuousLinearMap (hξ.contDiffOn.sub contDiffOn_const) hξ.exists_bound_away_from_origin InfinitesimalGaugeAlgebra.ofGaugeAlgebra
    simpa [InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra] using this
  have ξeq : ∀ z ∈ puncturedPlane, ξ z = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (ξ (-z)) := fun z hz => eq_adjointAction_neg_of_weightedInfinitesimalGauge hξ hz
  refine weightedVariation_congr hτ ?_ fun z hz => (infinitesimalGaugeAction_eq_formula hm csm ξsm hz).symm
  rw [weightedVariation_iff hτ]
  have q : (0 : ℝ) < 1 / 4 := by norm_num
  have ξT : ScaledDerivBigONearOrigin 0 (1 / 4) ξ := by
    have := scaledDerivBigONearOrigin_continuousLinearMap q (scaledDerivBigONearOrigin_of_radius_le one_pos (scaledDerivBigONearOrigin_of_weightedAlgebraMap hξ).1 q (by norm_num)) InfinitesimalGaugeAlgebra.ofGaugeAlgebra
    simpa [InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra] using this
  have hnab : ScaledDerivBigONearOrigin (1 / 10) (1 / 4) (scaledCovariantDeriv y fun z => InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z)) :=
    scaledDerivBigONearOrigin_of_radius_le one_pos (scaledDerivBigONearOrigin_of_weightedAlgebraMap hξ).2 q (by norm_num)
  have hinv : ScaledDerivBigONearOrigin (-1) (1 / 4) fun z : ℂ => ‖z‖ ^ (-1 : ℝ) := scaledDerivBigONearOrigin_norm_rpow q (-1)
  refine ⟨contDiffOn_infinitesimalGaugeAction hm csm ξsm, fun z hz => infinitesimalGaugeAction_eq_fieldSymmetryAction_neg τ ξsm ceq ξeq hz, ⟨1 / 4, q, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have T0 : ScaledDerivBigONearOrigin (-(9 / 10)) (1 / 4) fun z => -(‖z‖ ^ (-1 : ℝ) •
        InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((scaledCovariantDeriv y (fun z => InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z)) z).1) +
        InfinitesimalGaugeAlgebra.bracket (potentialRe (warpedMetric τ) c z - (z.im / ‖z‖ ^ 2) • torusVector y) (ξ z)) :=
      scaledDerivBigONearOrigin_neg q (scaledDerivBigONearOrigin_add q (scaledDerivBigONearOrigin_of_exponent_le q (scaledDerivBigONearOrigin_smul q hinv (scaledDerivBigONearOrigin_continuousLinearMap q (scaledDerivBigONearOrigin_continuousLinearMap q hnab (ContinuousLinearMap.fst ℝ _ _))
        InfinitesimalGaugeAlgebra.ofGaugeAlgebra)) (by norm_num)) (scaledDerivBigONearOrigin_of_exponent_le q (scaledDerivBigONearOrigin_bilinear q tAt ξT InfinitesimalGaugeAlgebra.bracket) (by norm_num)))
    refine scaledDerivBigONearOrigin_congr_puncturedDisc q T0 fun z hz => ?_
    obtain ⟨hzO, -, hz0⟩ := mem_puncturedPlane_and_norm_of_mem_puncturedDisc (le_refl _) hz
    have hn : (scaledCovariantDeriv y (fun z => InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z)) z).1 = ‖z‖ • derivAlongReal (fun z => InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z)) z +
        (z.im / ‖z‖) • (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) := rfl
    have hs : ‖z‖⁻¹ * (z.im / ‖z‖) = z.im / ‖z‖ ^ 2 := by field_simp
    rw [potentialRe_infinitesimalGaugeAction, hn, (derivAlong_toGaugeAlgebra ξsm hzO).1, Real.rpow_neg_one, map_add, map_smul, map_smul, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra,
      ← GaugeAlgebraBracketFormulas.bracket_def, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hz0.ne', one_smul, hs]
    simp only [adjointCovDerivRe, map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    abel
  · have T0 : ScaledDerivBigONearOrigin (-(9 / 10)) (1 / 4) fun z => -(‖z‖ ^ (-1 : ℝ) •
        InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((scaledCovariantDeriv y (fun z => InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z)) z).2) +
        InfinitesimalGaugeAlgebra.bracket (potentialIm (warpedMetric τ) c z + (z.re / ‖z‖ ^ 2) • torusVector y) (ξ z)) :=
      scaledDerivBigONearOrigin_neg q (scaledDerivBigONearOrigin_add q (scaledDerivBigONearOrigin_of_exponent_le q (scaledDerivBigONearOrigin_smul q hinv (scaledDerivBigONearOrigin_continuousLinearMap q (scaledDerivBigONearOrigin_continuousLinearMap q hnab (ContinuousLinearMap.snd ℝ _ _))
        InfinitesimalGaugeAlgebra.ofGaugeAlgebra)) (by norm_num)) (scaledDerivBigONearOrigin_of_exponent_le q (scaledDerivBigONearOrigin_bilinear q tAh ξT InfinitesimalGaugeAlgebra.bracket) (by norm_num)))
    refine scaledDerivBigONearOrigin_congr_puncturedDisc q T0 fun z hz => ?_
    obtain ⟨hzO, -, hz0⟩ := mem_puncturedPlane_and_norm_of_mem_puncturedDisc (le_refl _) hz
    have hn : (scaledCovariantDeriv y (fun z => InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z)) z).2 = ‖z‖ • derivAlongImag (fun z => InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z)) z -
        (z.re / ‖z‖) • (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) := rfl
    have hs : ‖z‖⁻¹ * (z.re / ‖z‖) = z.re / ‖z‖ ^ 2 := by field_simp
    rw [potentialIm_infinitesimalGaugeAction, hn, (derivAlong_toGaugeAlgebra ξsm hzO).2, Real.rpow_neg_one, map_sub, map_smul, map_smul, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra,
      ← GaugeAlgebraBracketFormulas.bracket_def, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hz0.ne', one_smul, hs]
    simp only [adjointCovDerivIm, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    abel
  · exact scaledDerivBigONearOrigin_congr_puncturedDisc q (scaledDerivBigONearOrigin_neg q (scaledDerivBigONearOrigin_of_exponent_le q (scaledDerivBigONearOrigin_bilinear q t1 ξT InfinitesimalGaugeAlgebra.bracket) (by norm_num)))
      fun z _ => (firstFiberPotential_infinitesimalGaugeAction _ _ _ _).symm
  · exact scaledDerivBigONearOrigin_congr_puncturedDisc q (scaledDerivBigONearOrigin_neg q (scaledDerivBigONearOrigin_of_exponent_le q (scaledDerivBigONearOrigin_bilinear q t3 ξT InfinitesimalGaugeAlgebra.bracket) (by norm_num)))
      fun z _ => (secondFiberPotential_infinitesimalGaugeAction _ _ _ _).symm
  · exact scaledDerivBigONearOrigin_congr_puncturedDisc q (scaledDerivBigONearOrigin_of_exponent_le q (scaledDerivBigONearOrigin_bilinear q ξT tp infinitesimalRepresentation) (by simp)) fun z _ => (spinorField_infinitesimalGaugeAction _ _ _ _).symm
  · have hAtB : AllDerivsBoundedAwayFromOrigin (potentialRe (warpedMetric τ) c) := allDerivsBoundedAwayFromOrigin_of_weightedL2 (contDiffOn_potentialRe hm csm) cAt
    have hAhB : AllDerivsBoundedAwayFromOrigin (potentialIm (warpedMetric τ) c) := allDerivsBoundedAwayFromOrigin_of_weightedL2 (contDiffOn_potentialIm hm csm) cAh
    have s1 : AllDerivsBoundedAwayFromOrigin (firstFiberPotential c) := by
      rw [show firstFiberPotential c = fun z => potentialFrameComponent 1 (c z) from funext fun z => (potentialFrameComponent_apply 1 (c z)).symm]
      exact allDerivsBoundedAwayFromOrigin_comp_contDiff csm cB (potentialFrameComponent 1).contDiff
    have s3 : AllDerivsBoundedAwayFromOrigin (secondFiberPotential c) := by
      rw [show secondFiberPotential c = fun z => potentialFrameComponent 3 (c z) from funext fun z => (potentialFrameComponent_apply 3 (c z)).symm]
      exact allDerivsBoundedAwayFromOrigin_comp_contDiff csm cB (potentialFrameComponent 3).contDiff
    have sp : AllDerivsBoundedAwayFromOrigin (spinorField c) := by
      rw [show spinorField c = fun z => orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace (c z) from funext fun z => (orthogonalSumSnd_apply (c z)).symm]
      exact allDerivsBoundedAwayFromOrigin_comp_contDiff csm cB (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff
    have brF : ∀ {A : ℂ → GaugeAlgebra}, ContDiffOn ℝ ∞ A puncturedPlane → AllDerivsBoundedAwayFromOrigin A → AllDerivsWeightedL2AwayFromOrigin fun z => InfinitesimalGaugeAlgebra.bracket (A z) (ξ z) :=
      fun hA hB => by simpa using allDerivsWeightedL2AwayFromOrigin_bilinear_of_bounded ξsm ξfar hA hB InfinitesimalGaugeAlgebra.bracket.flip
    have hDtS : ContDiffOn ℝ ∞ (adjointCovDerivRe (warpedMetric τ) c ξ) puncturedPlane := (contDiffOn_derivAlongReal ξsm).add (contDiffOn_bracket (contDiffOn_potentialRe hm csm) ξsm)
    have hDhS : ContDiffOn ℝ ∞ (adjointCovDerivIm (warpedMetric τ) c ξ) puncturedPlane := (contDiffOn_derivAlongImag ξsm).add (contDiffOn_bracket (contDiffOn_potentialIm hm csm) ξsm)
    have hDt : AllDerivsWeightedL2AwayFromOrigin (adjointCovDerivRe (warpedMetric τ) c ξ) :=
      allDerivsWeightedL2AwayFromOrigin_add (contDiffOn_derivAlongReal ξsm) (allDerivsWeightedL2AwayFromOrigin_derivAlongReal ξsm ξfar) (contDiffOn_bracket (contDiffOn_potentialRe hm csm) ξsm) (brF (contDiffOn_potentialRe hm csm) hAtB)
    have hDh : AllDerivsWeightedL2AwayFromOrigin (adjointCovDerivIm (warpedMetric τ) c ξ) :=
      allDerivsWeightedL2AwayFromOrigin_add (contDiffOn_derivAlongImag ξsm) (allDerivsWeightedL2AwayFromOrigin_derivAlongImag ξsm ξfar) (contDiffOn_bracket (contDiffOn_potentialIm hm csm) ξsm) (brF (contDiffOn_potentialIm hm csm) hAhB)
    have Qs : ContDiffOn ℝ ∞ (fun z => insertTComponent (-adjointCovDerivRe (warpedMetric τ) c ξ z) + insertHComponent (-adjointCovDerivIm (warpedMetric τ) c ξ z)) puncturedPlane :=
      (insertTComponent.contDiff.comp_contDiffOn hDtS.neg).add (insertHComponent.contDiff.comp_contDiffOn hDhS.neg)
    have Q : AllDerivsWeightedL2AwayFromOrigin fun z => insertTComponent (-adjointCovDerivRe (warpedMetric τ) c ξ z) + insertHComponent (-adjointCovDerivIm (warpedMetric τ) c ξ z) :=
      allDerivsWeightedL2AwayFromOrigin_add (insertTComponent.contDiff.comp_contDiffOn hDtS.neg) (allDerivsWeightedL2AwayFromOrigin_continuousLinearMap hDtS.neg (allDerivsWeightedL2AwayFromOrigin_neg hDtS hDt) insertTComponent)
        (insertHComponent.contDiff.comp_contDiffOn hDhS.neg) (allDerivsWeightedL2AwayFromOrigin_continuousLinearMap hDhS.neg (allDerivsWeightedL2AwayFromOrigin_neg hDhS hDh) insertHComponent)
    have es : ContDiffOn ℝ ∞ (fun z => Real.exp (-(warpedMetric τ).logConformalFactor z)) puncturedPlane :=
      (Real.contDiff_exp.comp contDiff_neg).comp_contDiffOn hm.contDiffOn_logConformalFactor
    have eB : AllDerivsBoundedAwayFromOrigin fun z => Real.exp (-(warpedMetric τ).logConformalFactor z) :=
      allDerivsBoundedAwayFromOrigin_comp_contDiff hm.contDiffOn_logConformalFactor (allDerivsBoundedAwayFromOrigin_logConformalFactor hτ) (G := fun x : ℝ => Real.exp (-x)) (Real.contDiff_exp.comp contDiff_neg)
    have P1 := allDerivsWeightedL2AwayFromOrigin_bilinear_of_bounded Qs Q es eB (ContinuousLinearMap.lsmul ℝ ℝ).flip
    have P1s : ContDiffOn ℝ ∞ (fun z => Real.exp (-(warpedMetric τ).logConformalFactor z) •
        (insertTComponent (-adjointCovDerivRe (warpedMetric τ) c ξ z) + insertHComponent (-adjointCovDerivIm (warpedMetric τ) c ξ z))) puncturedPlane := es.smul Qs
    have b1s := (contDiffOn_bracket (contDiffOn_firstFiberPotential csm) ξsm).neg
    have b3s := (contDiffOn_bracket (contDiffOn_secondFiberPotential csm) ξsm).neg
    have rps : ContDiffOn ℝ ∞ (fun z => infinitesimalRepresentation (ξ z) (spinorField c z)) puncturedPlane :=
      (infinitesimalRepresentation.contDiff.comp_contDiffOn ξsm).clm_apply (contDiffOn_spinorField csm)
    have P₂ := allDerivsWeightedL2AwayFromOrigin_continuousLinearMap b1s (allDerivsWeightedL2AwayFromOrigin_neg (contDiffOn_bracket (contDiffOn_firstFiberPotential csm) ξsm) (brF (contDiffOn_firstFiberPotential csm) s1)) insertFirstFiberComponent
    have P3 := allDerivsWeightedL2AwayFromOrigin_continuousLinearMap b3s (allDerivsWeightedL2AwayFromOrigin_neg (contDiffOn_bracket (contDiffOn_secondFiberPotential csm) ξsm) (brF (contDiffOn_secondFiberPotential csm) s3)) insertSecondFiberComponent
    have P4 := allDerivsWeightedL2AwayFromOrigin_continuousLinearMap rps (allDerivsWeightedL2AwayFromOrigin_bilinear_of_bounded ξsm ξfar (contDiffOn_spinorField csm) sp infinitesimalRepresentation) insertSpinorComponent
    have := allDerivsWeightedL2AwayFromOrigin_add ((P1s.add (insertFirstFiberComponent.contDiff.comp_contDiffOn b1s)).add (insertSecondFiberComponent.contDiff.comp_contDiffOn b3s))
      (allDerivsWeightedL2AwayFromOrigin_add (P1s.add (insertFirstFiberComponent.contDiff.comp_contDiffOn b1s)) (allDerivsWeightedL2AwayFromOrigin_add P1s (by simpa using P1)
        (insertFirstFiberComponent.contDiff.comp_contDiffOn b1s) P₂) (insertSecondFiberComponent.contDiff.comp_contDiffOn b3s) P3)
      (insertSpinorComponent.contDiff.comp_contDiffOn rps) P4
    exact this

end FieldGaugeAction
end MonopoleEquations
