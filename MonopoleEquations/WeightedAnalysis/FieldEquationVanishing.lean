import MonopoleEquations.WeightedAnalysis.FieldEquationSmoothness
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace FieldEquationSmoothness

theorem bracket_self (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.bracket ξ ξ = 0 := by
  simp [InfinitesimalGaugeAlgebra.bracket]

theorem exists_hasFDerivAt_div_normSq_divergence_eq_zero {z : ℂ} (hz : z ≠ 0) : ∃ u' v' : ℂ →L[ℝ] ℝ, HasFDerivAt (fun x : ℂ => x.re / ‖x‖ ^ 2) u' z ∧
    HasFDerivAt (fun x : ℂ => x.im / ‖x‖ ^ 2) v' z ∧ u' 1 + v' Complex.I = 0 := by
  have hn : ∀ x : ℂ, ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := fun x => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [hn, div_eq_mul_inv]
  have hre : HasFDerivAt (fun x : ℂ => x.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun x : ℂ => x.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hN := (hre.pow 2).add (him.pow 2)
  have hpos : z.re ^ 2 + z.im ^ 2 ≠ 0 := by rw [← hn]; positivity
  have hI := (hasDerivAt_inv hpos).comp_hasFDerivAt z hN
  refine ⟨_, _, HasFDerivAt.mul hre hI, HasFDerivAt.mul him hI, ?_⟩
  simp
  field_simp
  ring

theorem eq_zero_of_components_eq_zero {y : EquationSpace} (h0 : y.fst 0 = 0) (h1 : y.fst 1 = 0) (h2 : y.fst 2 = 0) (h3 : y.snd = 0) :
    y = 0 := by
  rw [← equationOfComponents_fst_snd y]
  have : ((fun k => y.fst k, y.snd) : (Fin 3 → GaugeAlgebra) × MatterSpace) = 0 := by
    refine Prod.ext (funext fun k => ?_) h3
    fin_cases k
    exacts [h0, h1, h2]
  rw [this, map_zero]

section
variable [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact WeightProperties] [Fact FieldEquationsCoordFormulas] {D : CouplingPath} (hD : D.IsAdmissible)
include hD

theorem fieldEquations_eq_zero_of_one_lt_norm (s : ℝ) {z : ℂ} (hz : 1 < ‖z‖) : fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = 0 := by
  have hloc := (Fact.out : SeedReferenceProperties).2.2.2.2.2.2 (D.warpedMetricAt s) hyperbolicPlaneProductMetric (D.referenceConfigurationAt s) hyperbolicProductSeed z ?_
  · rw [(hloc.1 D.couplings).1]; exact ((Fact.out : SeedReferenceProperties).2.2.2.2.1 D.firstCoupling D.secondCoupling z).1
  · have hO : IsOpen {x : ℂ | 1 < ‖x‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hO.mem_nhds hz] with x hx
    have h6 := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 _ (path_tauAt_mem_Icc hD s)
    have hm := (h6.2.2.2.2 x).1 (le_of_lt hx)
    exact ⟨hm.1, hm.2.1, hm.2.2,
      ((Fact.out : SeedReferenceProperties).2.2.2.2.2.1 _ (path_tauAt_mem_Icc hD s) (D.path.exponentsAt s)).2.1 x (le_of_lt hx)⟩

theorem fieldEquations_eq_zero_of_norm_lt_half (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) (h2 : ‖z‖ < 1 / 2) : fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = 0 := by
  have hN : {x : ℂ | ‖x‖ < 1 / 2} ∩ originComplement ∈ 𝓝 z :=
    ((isOpen_lt continuous_norm continuous_const).inter isOpen_puncturedPlane).mem_nhds ⟨h2, hz⟩
  have hchi : ∀ x ∈ {x : ℂ | ‖x‖ < 1 / 2} ∩ originComplement, diskCutoff x = 1 := fun x hx =>
    ((Fact.out : InterpolatedMetricFamilyProperties).2.1 x).2.2.1 (le_of_lt hx.1)
  have ev_a1 : firstFiberPotential (D.referenceConfigurationAt s) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hN] with x hx; rw [(referenceConfigurationAt_components_eq hD s hx.2).2.2.1, hchi x hx]; simp
  have ev_a3 : secondFiberPotential (D.referenceConfigurationAt s) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hN] with x hx; rw [(referenceConfigurationAt_components_eq hD s hx.2).2.2.2.1, hchi x hx]; simp
  have ev_ph : spinorField (D.referenceConfigurationAt s) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hN] with x hx; rw [(referenceConfigurationAt_components_eq hD s hx.2).2.2.2.2, hchi x hx]; simp
  have ev_At : potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) =ᶠ[𝓝 z] fun x => (x.im / ‖x‖ ^ 2) • torusVector (D.path.exponentsAt s) := by
    filter_upwards [hN] with x hx; rw [(referenceConfigurationAt_components_eq hD s hx.2).1, hchi x hx, one_mul]
  have ev_Ah : potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) =ᶠ[𝓝 z] fun x => -(x.re / ‖x‖ ^ 2) • torusVector (D.path.exponentsAt s) := by
    filter_upwards [hN] with x hx; rw [(referenceConfigurationAt_components_eq hD s hx.2).2.1, hchi x hx, one_mul]
  have d_a1 : ∀ v, fderiv ℝ (firstFiberPotential (D.referenceConfigurationAt s)) z v = 0 := fun v => by rw [ev_a1.fderiv_eq]; simp
  have d_a3 : ∀ v, fderiv ℝ (secondFiberPotential (D.referenceConfigurationAt s)) z v = 0 := fun v => by rw [ev_a3.fderiv_eq]; simp
  have d_ph : ∀ v, fderiv ℝ (spinorField (D.referenceConfigurationAt s)) z v = 0 := fun v => by rw [ev_ph.fderiv_eq]; simp
  have v_a1 : firstFiberPotential (D.referenceConfigurationAt s) z = 0 := ev_a1.eq_of_nhds
  have v_a3 : secondFiberPotential (D.referenceConfigurationAt s) z = 0 := ev_a3.eq_of_nhds
  have v_ph : spinorField (D.referenceConfigurationAt s) z = 0 := ev_ph.eq_of_nhds
  obtain ⟨u', v', hu, hv, huv⟩ := exists_hasFDerivAt_div_normSq_divergence_eq_zero (ne_zero_of_mem_puncturedPlane hz)
  have hF : curvatureReIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = 0 := by
    have hu' : HasFDerivAt (fun x : ℂ => -(x.re / ‖x‖ ^ 2)) (-u') z := hu.neg
    have e1 : derivAlongReal (potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s)) z = (-u' 1) • torusVector (D.path.exponentsAt s) := by
      unfold derivAlongReal; rw [ev_Ah.fderiv_eq, (hu'.smul_const (torusVector (D.path.exponentsAt s))).fderiv]; simp
    have e2 : derivAlongImag (potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s)) z = (v' Complex.I) • torusVector (D.path.exponentsAt s) := by
      unfold derivAlongImag; rw [ev_At.fderiv_eq, (hv.smul_const (torusVector (D.path.exponentsAt s))).fderiv]; simp
    unfold curvatureReIm
    rw [e1, e2, ev_At.eq_of_nhds, ev_Ah.eq_of_nhds]
    simp only [map_smul, ContinuousLinearMap.smul_apply, bracket_self, smul_zero, add_zero]
    rw [← sub_smul, show -u' 1 - v' Complex.I = 0 by linarith, zero_smul]
  have H := fieldEquations_components_eq hD s hz
  apply eq_zero_of_components_eq_zero
  · have h := H.2.1
    simp [curvatureReFirstFiber, curvatureImSecondFiber, adjointCovDerivRe, adjointCovDerivIm, derivAlongReal, derivAlongImag, d_a1, d_a3, v_a1, v_a3, v_ph, scaledPolarizedMomentMap] at h
    exact h
  · have h := H.2.2.1
    rw [hF, v_a1, v_a3, v_ph] at h
    simpa [scaledPolarizedMomentMap, bracket_self] using h
  · have h := H.2.2.2
    simp [curvatureReSecondFiber, curvatureImFirstFiber, adjointCovDerivRe, adjointCovDerivIm, derivAlongReal, derivAlongImag, d_a1, d_a3, v_a1, v_a3, v_ph, scaledPolarizedMomentMap] at h
    exact h
  · have h := H.1
    simp [scaledChiralOperator, matterCovDerivRe, matterCovDerivIm, derivAlongReal, derivAlongImag, d_ph, v_a1, v_a3, v_ph] at h
    exact h

end
end FieldEquationSmoothness
end MonopoleEquations
