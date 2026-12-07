import MonopoleEquations.AreaEstimates.CuspDepthDerivative
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions MonopoleEquations.NearPunctureCoordinates

theorem cuspConditions_holds [Fact DepthParameterHypotheses] [Fact GluingDictionary] [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] : CuspConditions := by
  intro P hP _
  obtain ⟨b2, -, hb2⟩ := hP.densityProperties.exists_density_eq_cuspDensity_of_deep
  refine ⟨2 * punctureDepthThreshold P b2 + 2, 0, fun C hC g hg _ => ?_⟩
  intro σ j k z hz hCz
  have hDi := (Fact.out : GluingDictionary) P g hg
  have hPa := (Fact.out : DepthParameterHypotheses) P g hg
  have hl0 : 10 < P.baseModulus := hPa.scaleParameter_spec.2.2.2.2.1
  have hlL : P.baseModulus ≤ g.depth := hPa.scaleParameter_spec.2.2.2.2.2
  set N := P.modulusChange g.depth P.baseModulus with hN
  set τ := P.shiftedDepth g.depth σ with hτ
  set B' := P.interpolatedBound g.depth σ with hB'
  set t := scaleParameter P.constants g.depth with ht
  have hTm : P.InScaleRange t := hPa.scaleParameter_spec.1
  have hDom : P.IsOccurringParam τ B' := (hPa.collarLength_spec σ).2.2.1
  have hB : P.baseBound - 1 < B' := by linarith [hDom.1]
  have hzZB : z ∈ g.cuspComplement := hz.1
  have hx0G : N z ∈ P.densityDomain t := ((hDi.mem_cuspComplement_iff z).2.2 hzZB).2
  have hlat : g.torusLattice j k = rectangularLatticePoint g.depth j k := (hDi.modulusChange_add_lattice j k).1
  have hN1 : ‖N z - rectangularLatticePoint P.baseModulus j k‖ < 1 :=
    ((hP.modulusChangeSpec.map_near_latticePoint g.depth P.baseModulus (by linarith) hl0 z j k).1).mp (by rw [← hlat]; exact hz.2.1)
  have hbe0 : C ≤ P.cuspDepthOfData (N z) := hCz
  have hT : punctureDepthThreshold P b2 < |logNorm (twistCoordOfLog P.baseModulus (N z - rectangularLatticePoint P.baseModulus j k))| := by
    have := (cuspDepth_le_two_abs_logNorm hP hN1).1; linarith
  obtain ⟨G, s, hs, hGa, hGd, hGev⟩ := exists_analyticAt_cusp_coordinate hP hb2 hTm hDom hx0G hN1 hT
  obtain ⟨h, hha, hhev⟩ := exists_analyticAt_fiber_coordinate hP hTm hDom hx0G hN1 hT
  have hev := eventually_mem_densityDomain_near_puncture hP hTm hDom hx0G hN1 hT
  have hNs : ContDiff ℝ ∞ N := hDi.contDiff_modulusChange.1
  have hNd : ∀ y, DifferentiableAt ℝ N y := fun y => hNs.differentiable (by simp) y
  have hNc : ContinuousAt N z := hNs.continuous.continuousAt
  have hZs : ContDiff ℝ ∞ (P.complexCoordinate τ B') := contDiff_complexCoordinate hP hB
  have hZN : ContinuousAt (fun y => P.complexCoordinate τ B' (N y)) z := (hZs.continuous.comp hNs.continuous).continuousAt
  have hball : ∀ᶠ y in 𝓝 z, ‖y - g.torusLattice j k‖ < 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (x := z) (by rw [mem_ball, dist_eq_norm]; exact hz.2.1)]
      with y hy
    rwa [mem_ball, dist_eq_norm] at hy
  have hGan : ∀ᶠ y in 𝓝 z, AnalyticAt ℂ G (P.complexCoordinate τ B' (N y)) := hZN.eventually hGa.eventually_analyticAt
  have hA := hNc.eventually hGev
  have hH := hNc.eventually hhev
  have hE := hNc.eventually hev
  refine ⟨fun y => G (P.complexCoordinate τ B' (N y)), ?_, ?_, ?_⟩
  · filter_upwards [hGan] with y hy
    exact (hy.contDiffAt.restrict_scalars ℝ).comp y (hZs.comp hNs).contDiffAt
  · filter_upwards [hA, hE, hball] with y hy hye hyb
    refine ⟨hy.2.1, ?_⟩
    have hw : conj (g.twistedBaseCoord (y - g.torusLattice j k)) = P.radialTwistMap 1 (twistCoordOfLog P.baseModulus (N y - rectangularLatticePoint P.baseModulus j k)) := by
      set w := y - g.torusLattice j k with hwd
      have hNw : N w = N y - rectangularLatticePoint P.baseModulus j k := by
        have : N (w + g.torusLattice j k) = N w + rectangularLatticePoint P.baseModulus j k := (hDi.modulusChange_add_lattice j k).2 w
        rw [hwd, sub_add_cancel] at this
        rw [this]; ring
      rw [(hDi.normalizedBaseCoord_eq w).2]
      congr 1
      rcases hDi.twistCoordOfLog_near_zero w hyb with hc | hc
      · exfalso
        have H := (Fact.out : PunctureEstimatesHold) P.baseModulus hl0
        have h2 := H.abs_logNorm_le_two_of_between (N w) (by rw [hNw]; linarith [hye.2.1]) (Or.inr hc.2)
        rw [hNw] at h2
        have h3 := hye.2.2.1
        unfold punctureDepthThreshold at h3
        linarith [abs_nonneg b2, hP.isAdmissible.twenty_le_initialDepth]
      · have hc' : twistCoordOfLog P.baseModulus (N w) = twistCoordOfLog g.depth w := hc
        rw [← hc', hNw]
    rcases hs with rfl | rfl
    · left; rw [hw, ← hy.1]; simp
    · right; rw [hw, ← hy.1]; simp
  · refine ⟨G, h, hGa, hGd, hha, Filter.Eventually.of_forall (fun y => contDiffAt_id), ?_⟩
    filter_upwards [hA, hH] with y hy hyh
    obtain ⟨hβd, hhd, hα⟩ := hyh
    refine ⟨rfl, ?_, ?_⟩
    · show selfInteractionTerm P.constants.lengthOffset (scaleParameter P.constants g.depth) (P.cuspDepthOfData (N y)) + 2 * logNorm (deriv G (P.complexCoordinate τ B' (N y))) = P.density t τ B' (N y)
      exact hy.2.2
    · show (fderiv ℝ (fun y => ((-(P.cuspDepthOfData (N y)) / 2 : ℝ) : ℂ)) (id y)).comp (fderiv ℝ id y) =
        (P.phaseForm τ (N y)).comp (fderiv ℝ N y) + fderiv ℝ (h ∘ (P.complexCoordinate τ B' ∘ N)) y
      rw [fderiv_id, ContinuousLinearMap.comp_id, id]
      have e1 : fderiv ℝ (fun y => ((-(P.cuspDepthOfData (N y)) / 2 : ℝ) : ℂ)) y =
          (fderiv ℝ (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) (N y)).comp (fderiv ℝ N y) :=
        fderiv_comp y hβd (hNd y)
      have e2 : fderiv ℝ (h ∘ (P.complexCoordinate τ B' ∘ N)) y = (fderiv ℝ (h ∘ P.complexCoordinate τ B') (N y)).comp (fderiv ℝ N y) :=
        fderiv_comp y hhd (hNd y)
      rw [e1, e2, hα, ContinuousLinearMap.add_comp]

instance instFactCuspConditions [Fact DepthParameterHypotheses] [Fact GluingDictionary] [Fact PunctureEstimatesHold]
    [Fact TwoArtanhHalfProperties] : Fact CuspConditions := ⟨cuspConditions_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
