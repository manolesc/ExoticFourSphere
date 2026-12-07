import MonopoleEquations.RadialAndCylinderGauges.FieldGaugeActionDifferences
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FieldGaugeAction
open PlanarFieldEquations

section
variable [Fact AwayFromOriginCalculus] [Fact FrameChangeActionProperties]
theorem allDerivsWeightedL2AwayFromOrigin_clm_apply {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {F : ℂ → X →L[ℝ] Y} {f : ℂ → X}
    (hFs : ContDiffOn ℝ ∞ F puncturedPlane) (hF : AllDerivsWeightedL2AwayFromOrigin F) (hfs : ContDiffOn ℝ ∞ f puncturedPlane) (hf : AllDerivsBoundedAwayFromOrigin f) :
    AllDerivsWeightedL2AwayFromOrigin fun z => F z (f z) :=
  allDerivsWeightedL2AwayFromOrigin_bilinear_of_bounded hFs hF hfs hf (ContinuousLinearMap.id ℝ (X →L[ℝ] Y))

theorem allDerivsWeightedL2AwayFromOrigin_deriv_mul_star [Fact WeightedAlgebraMapProperties] {y : Fin 4 → ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2} (hweight : WeightedAlgebraMap y 1 g) :
    AllDerivsWeightedL2AwayFromOrigin (fun z => derivAlongReal g z * star (g z)) ∧ AllDerivsWeightedL2AwayFromOrigin (fun z => derivAlongImag g z * star (g z)) := by
  have hsm := hweight.contDiffOn
  have hB : AllDerivsBoundedAwayFromOrigin g := allDerivsBoundedAwayFromOrigin_of_weightedAlgebraMap hweight
  have hfar : AllDerivsWeightedL2AwayFromOrigin (fun z => g z - 1) := hweight.exists_bound_away_from_origin
  have hdt : AllDerivsWeightedL2AwayFromOrigin (derivAlongReal g) := by
    simpa [derivAlongReal_sub_const] using allDerivsWeightedL2AwayFromOrigin_derivAlongReal (hsm.sub contDiffOn_const) hfar
  have hdh : AllDerivsWeightedL2AwayFromOrigin (derivAlongImag g) := by
    simpa [derivAlongImag_sub_const] using allDerivsWeightedL2AwayFromOrigin_derivAlongImag (hsm.sub contDiffOn_const) hfar
  exact ⟨allDerivsWeightedL2AwayFromOrigin_bilinear_of_bounded (contDiffOn_derivAlongReal hsm) hdt (contDiffOn_star_comp hsm) (allDerivsBoundedAwayFromOrigin_star hsm hB) (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)),
    allDerivsWeightedL2AwayFromOrigin_bilinear_of_bounded (contDiffOn_derivAlongImag hsm) hdh (contDiffOn_star_comp hsm) (allDerivsBoundedAwayFromOrigin_star hsm hB) (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2))⟩
end

theorem mem_puncturedPlane_and_norm_of_mem_puncturedDisc {ρ : ℝ} (hρ : ρ ≤ 1 / 4) {z : ℂ} (hz : z ∈ puncturedDisc (2 * ρ)) :
    z ∈ puncturedPlane ∧ ‖z‖ ≤ 1 / 2 ∧ 0 < ‖z‖ := by
  obtain ⟨h1, h2⟩ := hz
  have h2' : z ≠ 0 := h2
  refine ⟨h2', ?_, norm_pos_iff.2 h2'⟩
  have : ‖z‖ < 2 * ρ := by simpa using h1
  linarith

variable [Fact FrameChangeActionProperties] [Fact WeightedAlgebraMapProperties] [Fact AwayFromOriginCalculus] [Fact ScaledDerivBigOCalculus] [Fact WeightedVariationCharacterization] [Fact GaugeActionCoordFormulas]
  [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact ConformalCoordChangeCovariance]

theorem weightedConfiguration_gaugeAction {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y : Fin 4 → ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2} {c : ℂ → FieldSpace}
    (hW : WeightedGauge y g) (hc : WeightedConfiguration τ y c) : WeightedConfiguration τ y (planarGaugeAction (warpedMetric τ) g c) := by
  obtain ⟨hweight, hU⟩ := hW
  have hIsG : IsSmoothUnitaryGauge puncturedPlane g := ⟨hweight.contDiffOn, hU⟩
  have hm := warpedMetric_isSmoothPositiveOn hτ
  obtain ⟨csm, ceq, cB, -⟩ := contDiffOn_and_tendsto_sub_seed_of_weightedConfiguration hτ hc
  obtain ⟨-, -, -, -, -, hcr, -⟩ := (Fact.out : SeedReferenceProperties)
  obtain ⟨crsm, -, hcrz⟩ := hcr τ hτ y
  obtain ⟨gsm, -, -, hG⟩ := (Fact.out : GaugeActionCoordFormulas) (warpedMetric τ) puncturedPlane hm g hIsG c csm
  obtain ⟨vsm, veq, ⟨ρ, hρ, h0, h2, h1, h3, hp⟩, vfar⟩ := (weightedVariation_iff hτ _).1 hc
  unfold WeightedConfiguration
  rw [weightedVariation_iff hτ]
  have hρ' : 0 < min ρ (1 / 4) := lt_min hρ (by norm_num)
  have hρ4 : min ρ (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hρ1 : min ρ (1 / 4) ≤ 1 := hρ4.trans (by norm_num)
  obtain ⟨hAd, hAct⟩ := scaledDerivBigONearOrigin_adjointAction_groupAction hweight hρ' hρ1
  have sh : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {a : ℝ}
      {f : ℂ → X}, ScaledDerivBigONearOrigin a ρ f → ScaledDerivBigONearOrigin a (min ρ (1 / 4)) f := fun hf => scaledDerivBigONearOrigin_of_radius_le hρ hf hρ' (min_le_left _ _)
  have hnab : ScaledDerivBigONearOrigin (1 / 10) (min ρ (1 / 4)) (scaledCovariantDeriv y g) := scaledDerivBigONearOrigin_of_radius_le one_pos (scaledDerivBigONearOrigin_of_weightedAlgebraMap hweight).2 hρ' hρ1
  have hgT : ScaledDerivBigONearOrigin 0 (min ρ (1 / 4)) g := scaledDerivBigONearOrigin_of_radius_le one_pos (scaledDerivBigONearOrigin_of_weightedAlgebraMap hweight).1 hρ' hρ1
  have hstT : ScaledDerivBigONearOrigin 0 (min ρ (1 / 4)) (fun z => star (g z)) := scaledDerivBigONearOrigin_continuousLinearMap hρ' hgT (GaugeAlgebraBracketFormulas.starCLM (r := 2) (s := 2))
  have hinv : ScaledDerivBigONearOrigin (-1) (min ρ (1 / 4)) fun z : ℂ => ‖z‖ ^ (-1 : ℝ) := scaledDerivBigONearOrigin_norm_rpow hρ' (-1)
  refine ⟨gsm.sub crsm, fun z hz => ?_, ⟨min ρ (1 / 4), hρ', ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [Pi.sub_apply]
    rw [gaugeAction_eq_fieldSymmetryAction_neg hτ hIsG hweight.mul_eq_mul_apply_neg csm ceq hz, (hcrz z hz).1, map_sub]
  · have T0 : ScaledDerivBigONearOrigin (-(9 / 10)) (min ρ (1 / 4)) fun z => InfinitesimalGaugeAlgebra.adjointAction (g z) (potentialRe (warpedMetric τ) (c - referenceConfiguration τ y) z) -
        ‖z‖ ^ (-1 : ℝ) • InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((scaledCovariantDeriv y g z).1 * star (g z)) :=
      scaledDerivBigONearOrigin_sub hρ' (scaledDerivBigONearOrigin_apply hρ' hAd (sh h0)) (scaledDerivBigONearOrigin_of_exponent_le hρ' (scaledDerivBigONearOrigin_smul hρ' hinv (scaledDerivBigONearOrigin_continuousLinearMap hρ'
        (scaledDerivBigONearOrigin_bilinear hρ' (scaledDerivBigONearOrigin_continuousLinearMap hρ' hnab (ContinuousLinearMap.fst ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2))) hstT
          (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2))) InfinitesimalGaugeAlgebra.ofGaugeAlgebra)) (by norm_num))
    refine scaledDerivBigONearOrigin_congr_puncturedDisc hρ' T0 fun z hz => ?_
    obtain ⟨hzO, hz2, hz0⟩ := mem_puncturedPlane_and_norm_of_mem_puncturedDisc hρ4 hz
    have hcr := (hcrz z hzO).2.2.1
    rw [radialCutoff_eq_one_of_norm_le hz2, one_mul] at hcr
    have e1 : potentialRe (warpedMetric τ) c z = potentialRe (warpedMetric τ) (c - referenceConfiguration τ y) z + (z.im / ‖z‖ ^ 2) • torusVector y := by
      rw [potentialRe_sub, hcr]; abel
    have hn : (scaledCovariantDeriv y g z).1 = ‖z‖ • derivAlongReal g z + (z.im / ‖z‖) •
        (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * g z - g z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) := rfl
    rw [potentialRe_sub _ (planarGaugeAction (warpedMetric τ) g c), (hG z hzO).1, e1, hcr, hn, Real.rpow_neg_one,
      inv_smul_ofGaugeAlgebra_mul_star_eq_add (Unitary.mul_star_self_of_mem (hU z hzO)) _ _ hz0.ne', map_add, map_smul, smul_sub]
    abel
  · have T0 : ScaledDerivBigONearOrigin (-(9 / 10)) (min ρ (1 / 4)) fun z => InfinitesimalGaugeAlgebra.adjointAction (g z) (potentialIm (warpedMetric τ) (c - referenceConfiguration τ y) z) -
        ‖z‖ ^ (-1 : ℝ) • InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((scaledCovariantDeriv y g z).2 * star (g z)) :=
      scaledDerivBigONearOrigin_sub hρ' (scaledDerivBigONearOrigin_apply hρ' hAd (sh h2)) (scaledDerivBigONearOrigin_of_exponent_le hρ' (scaledDerivBigONearOrigin_smul hρ' hinv (scaledDerivBigONearOrigin_continuousLinearMap hρ'
        (scaledDerivBigONearOrigin_bilinear hρ' (scaledDerivBigONearOrigin_continuousLinearMap hρ' hnab (ContinuousLinearMap.snd ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2))) hstT
          (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2))) InfinitesimalGaugeAlgebra.ofGaugeAlgebra)) (by norm_num))
    refine scaledDerivBigONearOrigin_congr_puncturedDisc hρ' T0 fun z hz => ?_
    obtain ⟨hzO, hz2, hz0⟩ := mem_puncturedPlane_and_norm_of_mem_puncturedDisc hρ4 hz
    have hcr := (hcrz z hzO).2.2.2.1
    rw [radialCutoff_eq_one_of_norm_le hz2, one_mul] at hcr
    have e1 : potentialIm (warpedMetric τ) c z = potentialIm (warpedMetric τ) (c - referenceConfiguration τ y) z + (-(z.re / ‖z‖ ^ 2)) • torusVector y := by
      rw [potentialIm_sub, hcr]; abel
    have hn : (scaledCovariantDeriv y g z).2 = ‖z‖ • derivAlongImag g z + (-z.re / ‖z‖) •
        (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * g z - g z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) := by
      show _ - _ = _
      rw [neg_div, neg_smul, sub_eq_add_neg]; rfl
    rw [potentialIm_sub _ (planarGaugeAction (warpedMetric τ) g c), (hG z hzO).2.1, e1, hcr, hn, Real.rpow_neg_one,
      inv_smul_ofGaugeAlgebra_mul_star_eq_add (Unitary.mul_star_self_of_mem (hU z hzO)) _ _ hz0.ne', map_add, map_smul, smul_sub, neg_div]
    abel
  · refine scaledDerivBigONearOrigin_congr_puncturedDisc hρ' (scaledDerivBigONearOrigin_apply hρ' hAd (sh h1)) fun z hz => ?_
    obtain ⟨hzO, hz2, hz0⟩ := mem_puncturedPlane_and_norm_of_mem_puncturedDisc hρ4 hz
    have hcr := (hcrz z hzO).2.2.2.2.1
    rw [radialCutoff_eq_one_of_norm_le hz2] at hcr
    simp only [sub_self, zero_mul, zero_div, zero_smul] at hcr
    simp only [firstFiberPotential_sub, hcr, (hG z hzO).2.2.1, sub_zero]
  · refine scaledDerivBigONearOrigin_congr_puncturedDisc hρ' (scaledDerivBigONearOrigin_apply hρ' hAd (sh h3)) fun z hz => ?_
    obtain ⟨hzO, hz2, hz0⟩ := mem_puncturedPlane_and_norm_of_mem_puncturedDisc hρ4 hz
    have hcr := (hcrz z hzO).2.2.2.2.2.1
    rw [radialCutoff_eq_one_of_norm_le hz2] at hcr
    simp only [sub_self, zero_mul, zero_div, zero_smul] at hcr
    simp only [secondFiberPotential_sub, hcr, (hG z hzO).2.2.2.1, sub_zero]
  · refine scaledDerivBigONearOrigin_congr_puncturedDisc hρ' (scaledDerivBigONearOrigin_apply hρ' hAct (sh hp)) fun z hz => ?_
    obtain ⟨hzO, hz2, hz0⟩ := mem_puncturedPlane_and_norm_of_mem_puncturedDisc hρ4 hz
    have hcr := (hcrz z hzO).2.2.2.2.2.2
    rw [radialCutoff_eq_one_of_norm_le hz2] at hcr
    simp only [sub_self, zero_smul] at hcr
    simp only [spinorField_sub, hcr, (hG z hzO).2.2.2.2.1, sub_zero]
  · have hfG := constGaugeFrameChange_sub_one_weightedL2_and_bounded ⟨hweight, hU⟩
    have hGs : ContDiffOn ℝ ∞ (fun z => constGaugeFrameChange (g z) - 1) puncturedPlane :=
      (contDiff_constGaugeFrameChange.comp_contDiffOn hweight.contDiffOn).sub contDiffOn_const
    have P1 : AllDerivsWeightedL2AwayFromOrigin fun z => (constGaugeFrameChange (g z) - 1) (c z) := allDerivsWeightedL2AwayFromOrigin_clm_apply hGs hfG.1 csm cB
    have P1s : ContDiffOn ℝ ∞ (fun z => (constGaugeFrameChange (g z) - 1) (c z)) puncturedPlane := hGs.clm_apply csm
    obtain ⟨hA, hB⟩ := allDerivsWeightedL2AwayFromOrigin_deriv_mul_star hweight
    have hAs : ContDiffOn ℝ ∞ (fun z => derivAlongReal g z * star (g z)) puncturedPlane := (contDiffOn_derivAlongReal hweight.contDiffOn).mul (contDiffOn_star_comp hweight.contDiffOn)
    have hBs : ContDiffOn ℝ ∞ (fun z => derivAlongImag g z * star (g z)) puncturedPlane := (contDiffOn_derivAlongImag hweight.contDiffOn).mul (contDiffOn_star_comp hweight.contDiffOn)
    have Q : AllDerivsWeightedL2AwayFromOrigin fun z => (insertTComponent.comp InfinitesimalGaugeAlgebra.ofGaugeAlgebra) (derivAlongReal g z * star (g z)) +
        (insertHComponent.comp InfinitesimalGaugeAlgebra.ofGaugeAlgebra) (derivAlongImag g z * star (g z)) :=
      allDerivsWeightedL2AwayFromOrigin_add (((insertTComponent.comp InfinitesimalGaugeAlgebra.ofGaugeAlgebra).contDiff.comp_contDiffOn hAs)) (allDerivsWeightedL2AwayFromOrigin_continuousLinearMap hAs hA _)
        (((insertHComponent.comp InfinitesimalGaugeAlgebra.ofGaugeAlgebra).contDiff.comp_contDiffOn hBs)) (allDerivsWeightedL2AwayFromOrigin_continuousLinearMap hBs hB _)
    have Qs : ContDiffOn ℝ ∞ (fun z => (insertTComponent.comp InfinitesimalGaugeAlgebra.ofGaugeAlgebra) (derivAlongReal g z * star (g z)) +
        (insertHComponent.comp InfinitesimalGaugeAlgebra.ofGaugeAlgebra) (derivAlongImag g z * star (g z))) puncturedPlane :=
      ((insertTComponent.comp InfinitesimalGaugeAlgebra.ofGaugeAlgebra).contDiff.comp_contDiffOn hAs).add
        ((insertHComponent.comp InfinitesimalGaugeAlgebra.ofGaugeAlgebra).contDiff.comp_contDiffOn hBs)
    have es : ContDiffOn ℝ ∞ (fun z => Real.exp (-(warpedMetric τ).logConformalFactor z)) puncturedPlane :=
      (Real.contDiff_exp.comp contDiff_neg).comp_contDiffOn hm.contDiffOn_logConformalFactor
    have eB : AllDerivsBoundedAwayFromOrigin fun z => Real.exp (-(warpedMetric τ).logConformalFactor z) :=
      allDerivsBoundedAwayFromOrigin_comp_contDiff hm.contDiffOn_logConformalFactor (allDerivsBoundedAwayFromOrigin_logConformalFactor hτ) (G := fun x : ℝ => Real.exp (-x)) (Real.contDiff_exp.comp contDiff_neg)
    have P₂ := allDerivsWeightedL2AwayFromOrigin_bilinear_of_bounded Qs Q es eB (ContinuousLinearMap.lsmul ℝ ℝ).flip
    have P2s : ContDiffOn ℝ ∞ (fun z => Real.exp (-(warpedMetric τ).logConformalFactor z) • ((insertTComponent.comp InfinitesimalGaugeAlgebra.ofGaugeAlgebra) (derivAlongReal g z * star (g z)) +
        (insertHComponent.comp InfinitesimalGaugeAlgebra.ofGaugeAlgebra) (derivAlongImag g z * star (g z)))) puncturedPlane := es.smul Qs
    have P12 := allDerivsWeightedL2AwayFromOrigin_sub P1s P1 P2s P₂
    have P := allDerivsWeightedL2AwayFromOrigin_add (P1s.sub P2s) P12 vsm vfar
    refine allDerivsWeightedL2AwayFromOrigin_congr ((P1s.sub P2s).add vsm) P fun z hz => ?_
    simp only [Pi.sub_apply, gaugeAction_eq hm hIsG csm hz, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lsmul_apply]
    abel

end FieldGaugeAction
end MonopoleEquations
