import MonopoleEquations.AreaEstimates.GluingHypotheses
open scoped Manifold ContDiff Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.AreaChangeOfVariables
open MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions MonopoleEquations.SurfaceDegenerationHypotheses

theorem measurable_round : Measurable (round : ℝ → ℤ) := by
  have h : (round : ℝ → ℤ) = fun x => ⌊x + 1 / 2⌋ := by
    funext x; exact round_eq x
  rw [h]
  exact Int.measurable_floor.comp (measurable_id.add_const _)

theorem measurableSet_fundamentalRectangle (l : ℝ) : MeasurableSet (fundamentalRectangle l) := by
  have h1 : Measurable (realLatticeIndex l) :=
    measurable_round.comp (Complex.measurable_re.div_const l)
  have h2 : Measurable imagLatticeIndex :=
    measurable_round.comp (Complex.measurable_im.div_const (2 * π))
  exact (h1 (measurableSet_singleton 0)).inter (h2 (measurableSet_singleton 0))

theorem measurableSet_inter_setOf_le_of_continuousOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ} (hf : ContinuousOn f U) (b : ℝ) :
    MeasurableSet (U ∩ {z | b ≤ f z}) := by
  have h : U ∩ {z | b ≤ f z} = U \ (U ∩ f ⁻¹' Iio b) := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, mem_preimage, mem_Iio, not_and, not_lt]
    exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩
  rw [h]
  exact hU.measurableSet.diff (hf.isOpen_inter_preimage hU isOpen_Iio).measurableSet

theorem det_comp (A B : ℂ →L[ℝ] ℂ) : (A.comp B).det = A.det * B.det := by
  exact LinearMap.det_comp (A : ℂ →ₗ[ℝ] ℂ) (B : ℂ →ₗ[ℝ] ℂ)

theorem lintegral_exp_abs_det_fderiv_image {N Z : ℂ → ℂ} {U : ℂ → ℝ} (hN : Differentiable ℝ N) (hZ : Differentiable ℝ Z)
    (hinj : Function.Injective N) {S : Set ℂ} (hS : MeasurableSet S) :
    ∫⁻ z in S, ENNReal.ofReal (Real.exp (U (N z)) * |(fderiv ℝ (Z ∘ N) z).det|) =
      ∫⁻ x in N '' S, ENNReal.ofReal (Real.exp (U x) * |(fderiv ℝ Z x).det|) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun x _ => (hN x).hasFDerivAt.hasFDerivWithinAt) hinj.injOn]
  refine lintegral_congr fun z => ?_
  rw [fderiv_comp z (hZ (N z)) (hN z), det_comp, abs_mul, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

end MonopoleEquations.AreaChangeOfVariables
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions MonopoleEquations.AreaChangeOfVariables

theorem areaBoundCondition_holds [Fact DepthParameterHypotheses] [Fact GluingDictionary] [Fact SmoothDiffeoFamilyClosure] [Fact PunctureEstimatesHold] : AreaBoundCondition := by
  intro P hstd ⟨C₁, hC₁⟩
  refine ⟨C₁, 0, fun C hC g hTH _ σ b hb => ?_⟩
  have hpar : P.PathParameterBounds g.depth := (Fact.out : DepthParameterHypotheses) P g hTH
  have hdic : P.CoordinateCorrespondence g := (Fact.out : GluingDictionary) P g hTH
  have hdom := (hpar.collarLength_spec σ).2.2.1
  have hN : Differentiable ℝ (P.modulusChange g.depth P.baseModulus) := hdic.contDiff_modulusChange.1.differentiable (by simp)
  have hinj : Function.Injective (P.modulusChange g.depth P.baseModulus) := Function.LeftInverse.injective hdic.contDiff_modulusChange.2.2.1
  have hWp : IsOpen P.admissibleParams := isOpen_lt continuous_const continuous_snd
  obtain ⟨Zi, hZi⟩ := hstd.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.2
  have hmem : (P.shiftedDepth g.depth σ, P.interpolatedBound g.depth σ) ∈ P.admissibleParams := by
    have := hdom.1
    simp only [LengthIndependentData.admissibleParams, mem_ofPred_eq]; linarith
  have hZ : Differentiable ℝ (P.complexCoordinate (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ)) :=
    ((@Fact.out SmoothDiffeoFamilyClosure _ (ℝ × ℝ) ℝ ℂ _ _ _ _ _ _ P.admissibleParams _ _ (fun _ => id) (fun _ => id)).2.2.2 hWp hZi _ hmem).1.differentiable
      (by simp)
  have hcont : ContinuousOn (P.cuspDepthOfData ∘ P.modulusChange g.depth P.baseModulus) g.cuspComplement :=
    hstd.cuspDepthProperties.contDiffOn_cuspDepth.continuousOn.comp hN.continuous.continuousOn fun z hz => ((hdic.mem_cuspComplement_iff z).1.1 hz).1
  have hS : MeasurableSet ((g.cuspComplement ∩ fundamentalRectangle g.depth) ∩ {z | b ≤ (P.cuspDepthOfData ∘ P.modulusChange g.depth P.baseModulus) z}) := by
    have h : (g.cuspComplement ∩ fundamentalRectangle g.depth) ∩ {z | b ≤ (P.cuspDepthOfData ∘ P.modulusChange g.depth P.baseModulus) z} =
        (g.cuspComplement ∩ {z | b ≤ (P.cuspDepthOfData ∘ P.modulusChange g.depth P.baseModulus) z}) ∩ fundamentalRectangle g.depth := by
      ext z; simp only [mem_inter_iff]; tauto
    rw [h]
    exact (measurableSet_inter_setOf_le_of_continuousOn hdic.isOpen_cuspComplement hcont b).inter (measurableSet_fundamentalRectangle _)
  have hsub : P.modulusChange g.depth P.baseModulus '' ((g.cuspComplement ∩ fundamentalRectangle g.depth) ∩ {z | b ≤ (P.cuspDepthOfData ∘ P.modulusChange g.depth P.baseModulus) z}) ⊆
      P.densityRegion (scaleParameter P.constants g.depth) ∩ {x | b ≤ P.cuspDepthOfData x} := by
    rintro _ ⟨z, ⟨⟨hz, hF⟩, hbz⟩, rfl⟩
    exact ⟨⟨⟨(hdic.mem_fundamentalRectangle_iff z).1 hF, ((hdic.mem_cuspComplement_iff z).1.1 hz).1⟩, ((hdic.mem_cuspComplement_iff z).2.2 hz).1⟩, hbz⟩
  calc ∫⁻ z in (P.lengthFamily g).exceptionalSet ∩ {z | b ≤ (P.lengthFamily g).depth z},
        ENNReal.ofReal (Real.exp (((P.lengthFamily g).baseData σ).logDensity z) * |(fderiv ℝ ((P.lengthFamily g).baseData σ).coord z).det|)
      = ∫⁻ x in P.modulusChange g.depth P.baseModulus '' ((g.cuspComplement ∩ fundamentalRectangle g.depth) ∩ {z | b ≤ (P.cuspDepthOfData ∘ P.modulusChange g.depth P.baseModulus) z}),
          P.areaDensity (scaleParameter P.constants g.depth) (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ) x :=
        lintegral_exp_abs_det_fderiv_image (U := P.density (scaleParameter P.constants g.depth) (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ)) hN hZ hinj hS
    _ ≤ ∫⁻ x in P.densityRegion (scaleParameter P.constants g.depth) ∩ {x | b ≤ P.cuspDepthOfData x},
          P.areaDensity (scaleParameter P.constants g.depth) (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ) x := lintegral_mono_set hsub
    _ ≤ ENNReal.ofReal (C₁ / (1 + b)) := hC₁ _ _ _ hpar.scaleParameter_spec.1 hdom b hb
    _ ≤ ENNReal.ofReal (C / (1 + b)) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hC (by linarith))

instance instFactAreaBoundCondition [Fact DepthParameterHypotheses] [Fact GluingDictionary] [Fact SmoothDiffeoFamilyClosure]
    [Fact PunctureEstimatesHold] : Fact AreaBoundCondition := ⟨areaBoundCondition_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
