import MonopoleEquations.AreaEstimates.FaceOneThreeFieldTwistedCoordinate
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FaceOneThreeField
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem lengthFamily_latticeDiskCoordNormalForm {P : LengthIndependentData} {g : GluingData} (hT : P.GluingHypotheses g) (par : P.PathParameterBounds g.depth) (dict : P.CoordinateCorrespondence g) (hpun : PunctureEstimatesHold)
    (hpp : g.CutoffProfileProperties) (nk : NeckRescalingFamilyProperties) (ath' : TwoArtanhHalfProperties) (C : ℝ) : BaseGeometryConditions.LatticeDiskCoordNormalForm P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C := by
  intro j k z hz
  obtain ⟨hzZ, hz1, hz3, hz4⟩ := hz
  obtain ⟨hL, hl0, hlL, hl2000, hs1⟩ := depth_baseModulus_bounds hT par
  obtain ⟨hZ, hU, hα⟩ := lengthFamily_baseData_zero hT par
  have hN : ContDiff ℝ ∞ (P.modulusChange g.depth P.baseModulus) := dict.contDiff_modulusChange.1
  have hW : ContDiff ℝ ∞ (P.twistedCoordinate g.depth 1) := contDiff_twistedCoordinate hT par
  have pL := hpun g.depth hL
  obtain ⟨ez1, ez2, ez3, ez4, ez5, ez6, ez7, ez8⟩ := modulusChange_sub_torusLattice hT par dict hpun j k z hzZ hz1
  have hv := dict.normalizedBaseCoord_eq (z - g.torusLattice j k)
  have hz3' : -(6 / 5 * g.depth) < logNorm (localCoordAtOne (twistCoordOfLog g.depth (z - g.torusLattice j k))) := by
    rwa [hv.1, localCoordAtOne_conj, logNorm_conj] at hz3
  have hvL1 : twistCoordOfLog g.depth (z - g.torusLattice j k) ≠ 1 := by intro h; apply hz4; rw [hv.1, h, map_one]
  have hsz : ‖P.modulusChange g.depth P.baseModulus (z - g.torusLattice j k)‖ < 1 / 400 :=
    norm_modulusChange_lt_of_depth_lt hT par nk ath' _ hz1 (hT.standardHypotheses.initialDensityProperties.lt_neg_logNorm_or_eq_zero_of_near_zero g.depth (by linarith) _ ez7 hz1 (by linarith))
  have hzp := (pL.isOpen_offPunctures_and_invariant.2 (z - g.torusLattice j k) 0 0).2.2.1 ez7 0 0
  simp only [latticePoint_zero_zero, zero_add, zero_sub] at hzp
  have hvLne : twistCoordOfLog g.depth (z - g.torusLattice j k) ≠ 0 := fun h =>
    hzp.1 ((pL.analyticAt_twistCoordOfLog _ (by linarith) hzp.2).2.2.2.1.1 h)
  have hwv : twistCoordOfLog g.depth (P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus (z - g.torusLattice j k))) = P.radialTwistMap 1 (twistCoordOfLog g.depth (z - g.torusLattice j k)) := by
    rw [ez8, hv.2]
  have hWne : P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus (z - g.torusLattice j k)) ≠ -(puncturePos g.depth : ℂ) := by
    intro h
    have h0 : twistCoordOfLog g.depth (P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus (z - g.torusLattice j k))) = 0 := by
      rw [h]; exact twistCoordOfLog_neg_puncturePos g.depth pL
    rw [hwv] at h0; unfold LengthIndependentData.radialTwistMap at h0
    exact hvLne ((mul_eq_zero.1 h0).resolve_right (Complex.exp_ne_zero _))
  have anz := pL.analyticAt_twistCoordOfLog _ (by linarith) hWne
  obtain ⟨hlgW, hW1⟩ := neg_lt_logNorm_localCoordAtOne_radialTwistMap P _ g.depth (by linarith) hz3'
  have hlgW' : -(6 / 5 * g.depth) < logNorm (localCoordAtOne (twistCoordOfLog g.depth (P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus (z - g.torusLattice j k))))) := by
    rw [hwv]; exact hlgW
  have hvW1 : twistCoordOfLog g.depth (P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus (z - g.torusLattice j k))) ≠ 1 := by rw [hwv]; exact hW1 hvL1
  have hcs : Continuous fun y : ℂ => y - g.torusLattice j k := continuous_id.sub continuous_const
  have hcW : Continuous (fun y => P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k))) :=
    hW.continuous.comp (hN.continuous.comp hcs)
  have hev1 : ∀ᶠ y in 𝓝 z, -(6 / 5 * g.depth) < logNorm (localCoordAtOne (twistCoordOfLog g.depth (P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k))))) := by
    have h1 := eventually_neg_lt_logNorm_localCoordAtOne (6 / 5 * g.depth) (by linarith) _ hvW1 hlgW'
    have h2 : ContinuousAt (fun y => twistCoordOfLog g.depth (P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k)))) z :=
      ContinuousAt.comp (f := fun y => P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k))) (x := z)
        anz.1.continuousAt hcW.continuousAt
    exact h2.tendsto.eventually h1
  have hev2 : ∀ᶠ y in 𝓝 z, ‖P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k)‖ < 1 / 400 :=
    (hN.continuous.comp hcs).norm.continuousAt.eventually_lt continuousAt_const hsz
  have hev3 : ∀ᶠ y in 𝓝 z, y ∈ g.cuspComplement := dict.isOpen_cuspComplement.mem_nhds hzZ
  have hev4 : ∀ᶠ y in 𝓝 z, ‖y - g.torusLattice j k‖ < 1 :=
    hcs.norm.continuousAt.eventually_lt continuousAt_const hz1
  have hE : ∀ᶠ y in 𝓝 z, IsSmoothNear (P.fibreFactorHorizontalNeg j k) (P.modulusChange g.depth P.baseModulus y) ∧ P.fibreFactorHorizontalNeg j k (P.modulusChange g.depth P.baseModulus y) ≠ 0 ∧
      P.latticePhaseForm g.depth (P.modulusChange g.depth P.baseModulus y) = LengthIndependentData.logDerivative (P.fibreFactorHorizontalNeg j k) (P.modulusChange g.depth P.baseModulus y) -
        (j : ℂ) • fderiv ℝ (P.twistedCoordinate g.depth 1) (P.modulusChange g.depth P.baseModulus y) := by
    filter_upwards [hev2, hev3, hev4] with y h2 h3 h4
    obtain ⟨e1, -, -, -, e5, -⟩ := modulusChange_sub_torusLattice hT par dict hpun j k y h3 h4
    exact hT.standardHypotheses.phaseFormProperties.latticePhaseForm_eq_logDerivative_horizontalNeg g.depth j k (by linarith) _ e5 (by rw [e1, add_sub_cancel_right]; exact h2)
  obtain ⟨hEz1, hEz2, -⟩ := hE.self_of_nhds
  obtain ⟨ph, hph1, hph2, hph3⟩ := exists_local_log_of_isSmoothNear (isSmoothNear_comp hEz1 hN) hEz2
  refine ⟨ph, hph1, ?_, ?_⟩
  · filter_upwards [hph2, hev3, hev4] with y h1 h3 h4
    obtain ⟨e1, e2, -⟩ := modulusChange_sub_torusLattice hT par dict hpun j k y h3 h4
    rw [h1, Function.comp_apply, fibreFactorHorizontalNeg_eq, e1, add_sub_cancel_right, faceOneThreeField_twistCoordOfLog_modulusChange hT par hpun hpp nk _ h4,
      eq_faceOneThreeField_twistCoordOfLog hT dict]
  · refine ⟨fun Zc => twistCoordOfLog g.depth (Zc - g.torusLattice j k), fun Zc => (j : ℂ) * Zc, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hZ, Function.comp_apply]
      have : AnalyticAt ℂ (twistCoordOfLog g.depth) (P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus z) - g.torusLattice j k) := by
        rw [ez3, add_sub_cancel_right]; exact anz.1
      have h2 : AnalyticAt ℂ (fun Zc : ℂ => Zc - g.torusLattice j k) (P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus z)) := by fun_prop
      exact AnalyticAt.comp (g := twistCoordOfLog g.depth) (f := fun Zc : ℂ => Zc - g.torusLattice j k) this h2
    · rw [hZ, Function.comp_apply, deriv_comp_sub_const, ez3, add_sub_cancel_right]; exact anz.2.1
    · exact analyticAt_const.mul analyticAt_id
    · exact Filter.Eventually.of_forall fun y => contDiffAt_id
    · filter_upwards [hev1, hev3, hev4, hE, hph3] with y h1 h3 h4 h5 h6
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := modulusChange_sub_torusLattice hT par dict hpun j k y h3 h4
      refine ⟨?_, ?_, ?_⟩
      · show conj (g.twistedBaseCoord (id y - g.torusLattice j k)) = twistCoordOfLog g.depth (((P.lengthFamily g).baseData 0).coord y - g.torusLattice j k)
        rw [hZ, Function.comp_apply, e3, add_sub_cancel_right, e8, id]
      · show P.constants.basePotential (scaleParameter P.constants g.depth) .horizontalNeg (g.twistedBaseCoord (id y - g.torusLattice j k)) +
          2 * logNorm (deriv (fun Zc => twistCoordOfLog g.depth (Zc - g.torusLattice j k)) (((P.lengthFamily g).baseData 0).coord y)) = ((P.lengthFamily g).baseData 0).logDensity y
        have hUA : initialDensity P.constants g.depth (scaleParameter P.constants g.depth) (P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k)) + g.torusLattice j k) =
            initialDensity P.constants g.depth (scaleParameter P.constants g.depth) (P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k))) := by
          rw [(dict.modulusChange_add_lattice j k).1]; exact hT.standardHypotheses.initialDensityProperties.initialDensity_add_latticePoint g.depth _ (by linarith) _ j k
        rw [hU, hZ, Function.comp_apply, deriv_comp_sub_const]
        beta_reduce
        rw [e3, add_sub_cancel_right, hUA]
        have hd := hT.standardHypotheses.initialDensityProperties.lt_neg_logNorm_or_eq_zero_of_near_zero g.depth (by linarith) _ e6 e4 h1
        rw [hT.standardHypotheses.initialDensityProperties.initialDensity_eq_basePotentialNeck_of_near_zero g.depth _ (by linarith) _ e6 e4 (by linarith) hd, e8, Complex.conj_conj]
        obtain ⟨-, htl, -⟩ := par.scaleParameter_spec
        rw [htl, id]; unfold basePotentialNeck; ring
      · show (fderiv ℝ ph (id y)).comp (fderiv ℝ id y) = ((P.lengthFamily g).baseData 0).phaseDifferential y +
          fderiv ℝ ((fun Zc => (j : ℂ) * Zc) ∘ ((P.lengthFamily g).baseData 0).coord) y
        have hdN : HasFDerivAt (P.modulusChange g.depth P.baseModulus) (fderiv ℝ (P.modulusChange g.depth P.baseModulus) y) y :=
          (hN.differentiable (by simp) y).hasFDerivAt
        have hdE : HasFDerivAt (P.fibreFactorHorizontalNeg j k) (fderiv ℝ (P.fibreFactorHorizontalNeg j k) (P.modulusChange g.depth P.baseModulus y)) (P.modulusChange g.depth P.baseModulus y) :=
          (h5.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
        have hdW : HasFDerivAt (P.twistedCoordinate g.depth 1) (fderiv ℝ (P.twistedCoordinate g.depth 1) (P.modulusChange g.depth P.baseModulus y)) (P.modulusChange g.depth P.baseModulus y) :=
          (hW.differentiable (by simp) _).hasFDerivAt
        have hh : fderiv ℝ ((fun Zc => (j : ℂ) * Zc) ∘ (P.twistedCoordinate g.depth 1 ∘ P.modulusChange g.depth P.baseModulus)) y =
            (j : ℂ) • (fderiv ℝ (P.twistedCoordinate g.depth 1) (P.modulusChange g.depth P.baseModulus y)).comp (fderiv ℝ (P.modulusChange g.depth P.baseModulus) y) :=
          ((hdW.comp y hdN).const_smul (j : ℂ)).fderiv
        rw [id, fderiv_id, ContinuousLinearMap.comp_id, h6, hα, hZ, hh]
        beta_reduce
        rw [h5.2.2, (hdE.comp y hdN).fderiv]
        ext v
        simp [LengthIndependentData.logDerivative]

end MonopoleEquations.FaceOneThreeField

namespace MonopoleEquations.SurfaceDegenerationHypotheses

theorem latticeDiskNormalForm_holds [Fact DepthParameterHypotheses] [Fact GluingDictionary] [Fact PunctureEstimatesHold] [Fact BubbleGluing.ParameterBoundsHold] [Fact NeckRescalingFamilyProperties] [Fact TwoArtanhHalfProperties] :
    LatticeDiskNormalForm := by
  intro P g hT C
  exact FaceOneThreeField.lengthFamily_latticeDiskCoordNormalForm hT ((Fact.out : DepthParameterHypotheses) P g hT) ((Fact.out : GluingDictionary) P g hT) Fact.out
    ((Fact.out : BubbleGluing.ParameterBoundsHold) g hT.isAdmissible) Fact.out Fact.out C

instance instFactLatticeDiskNormalForm [Fact DepthParameterHypotheses] [Fact GluingDictionary]
    [Fact PunctureEstimatesHold] [Fact BubbleGluing.ParameterBoundsHold] [Fact NeckRescalingFamilyProperties] [Fact TwoArtanhHalfProperties] :
    Fact LatticeDiskNormalForm := ⟨latticeDiskNormalForm_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
