import MonopoleEquations.WeightedAnalysis.WarpedLengthScaleBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace GaugeActionFreeness

theorem warpedMetricAt_isSmoothPositiveOn [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) : (D.warpedMetricAt s).IsSmoothPositiveOn originComplement := by
  obtain ⟨-, -, -, -, -, -, hD'⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, hτ, -⟩ := hD' D hD
  exact ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 _ (hτ s).1).1

theorem inner_bracket_right_self (A x : GaugeAlgebra) : ⟪x, InfinitesimalGaugeAlgebra.bracket A x⟫ = 0 := by
  have h := InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket A x x
  rw [real_inner_comm] at h
  linarith

theorem differentiableAt_of_contDiffOn_puncturedPlane {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f originComplement)
    {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ f z :=
  (hf.differentiableOn (by simp) z hz).differentiableAt (isOpen_puncturedPlane.mem_nhds hz)

theorem eq_zero_of_parallel_of_tendsto_zero {f : ℂ → GaugeAlgebra} (hf : ContDiffOn ℝ ∞ f originComplement) (A B : ℂ → GaugeAlgebra)
    (h1 : ∀ z ∈ originComplement, derivAlongReal f z = -InfinitesimalGaugeAlgebra.bracket (A z) (f z)) (h2 : ∀ z ∈ originComplement, derivAlongImag f z = -InfinitesimalGaugeAlgebra.bracket (B z) (f z))
    (hl : Tendsto f (cocompact ℂ) (𝓝 0)) : ∀ z ∈ originComplement, f z = 0 := by
  have hN : ∀ z ∈ originComplement, (fun x => ‖f x‖ ^ 2) z = 0 := by
    refine eq_of_fderiv_eq_zero_of_tendsto_cocompact ((hf.differentiableOn (by simp)).norm_sq ℝ) (fun z hz => ?_) (fun z hz => ?_) ?_
    · rw [((differentiableAt_of_contDiffOn_puncturedPlane hf hz).hasFDerivAt.norm_sq).fderiv]
      have := h1 z hz
      simp only [derivAlongReal] at this
      simp [this, inner_bracket_right_self]
    · rw [((differentiableAt_of_contDiffOn_puncturedPlane hf hz).hasFDerivAt.norm_sq).fderiv]
      have := h2 z hz
      simp only [derivAlongImag] at this
      simp [this, inner_bracket_right_self]
    · simpa using (hl.norm.pow 2)
  intro z hz
  simpa using hN z hz

theorem infinitesimalAction_injective [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact TipParallelSectionProperties] [Fact RealizationFieldEquationFormulas] [Fact LinearizationCoordFormulas]
    (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (hM : D.IsConcreteRealization 𝒮) (s : ℝ) (u : rapidEquivariantSubmodule fieldNegationSymmetry) :
    Function.Injective (𝒮.infinitesimalAction s u) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ξ hξ
  obtain ⟨hc, -, -, hdz⟩ := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 hM s u
  obtain ⟨hT, -, hzero, hlim⟩ := ((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.2.2.1 ξ
  apply hzero
  have key : ∀ z ∈ originComplement, adjointCovDerivRe (D.warpedMetricAt s) (D.configuration s u.1) (gaugeAlgebraFunction ξ) z = 0 ∧ adjointCovDerivIm (D.warpedMetricAt s) (D.configuration s u.1) (gaugeAlgebraFunction ξ) z = 0 := by
    intro z hz
    have h0 : planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.configuration s u.1) (gaugeAlgebraFunction ξ) z = 0 := by
      rw [← (hdz z hz).2.2.2.2.2.2 ξ, hξ]
      simp [CouplingPath.variation]
    have hf := ((Fact.out : LinearizationCoordFormulas) (D.warpedMetricAt s) originComplement (warpedMetricAt_isSmoothPositiveOn D hD s) D.couplings (D.configuration s u.1) (D.configuration s u.1) z hz
      (differentiableAt_of_contDiffOn_puncturedPlane hc hz) (differentiableAt_of_contDiffOn_puncturedPlane hc hz)).2.2.2.2.2.2.2 (gaugeAlgebraFunction ξ) (differentiableAt_of_contDiffOn_puncturedPlane hT.contDiffOn hz)
    rw [hf] at h0
    have e0 := congrArg (fun x : FieldSpace => x.fst 0) h0
    have e2 := congrArg (fun x : FieldSpace => x.fst 2) h0
    simp only at e0 e2
    have e0' : -(Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • adjointCovDerivRe (D.warpedMetricAt s) (D.configuration s u.1) (gaugeAlgebraFunction ξ) z) = 0 := e0
    have e2' : -(Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • adjointCovDerivIm (D.warpedMetricAt s) (D.configuration s u.1) (gaugeAlgebraFunction ξ) z) = 0 := e2
    rw [neg_eq_zero, smul_eq_zero] at e0' e2'
    exact ⟨e0'.resolve_left (Real.exp_ne_zero _), e2'.resolve_left (Real.exp_ne_zero _)⟩
  refine eq_zero_of_parallel_of_tendsto_zero hT.contDiffOn (potentialRe (D.warpedMetricAt s) (D.configuration s u.1)) (potentialIm (D.warpedMetricAt s) (D.configuration s u.1)) (fun z hz => ?_)
    (fun z hz => ?_) hlim
  · have := (key z hz).1
    rw [adjointCovDerivRe, add_eq_zero_iff_eq_neg] at this
    exact this
  · have := (key z hz).2
    rw [adjointCovDerivIm, add_eq_zero_iff_eq_neg] at this
    exact this

end GaugeActionFreeness
end MonopoleEquations
