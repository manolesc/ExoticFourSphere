import MonopoleEquations.WeightedAnalysis.InfinitesimalActionInjective
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace GaugeActionFreeness

def weightedSqNorm (t : GaugeFactor 2 2 → ℝ) (x : FieldSpace) : ℝ := ∑ i, invCouplingInnerCLM t (connectionComponent i x) (connectionComponent i x) + 2 * ⟪spinorComponent x, spinorComponent x⟫

theorem continuous_weightedSqNorm (t : GaugeFactor 2 2 → ℝ) : Continuous (weightedSqNorm t) := by
  unfold weightedSqNorm
  fun_prop

theorem weightedSqNorm_nonneg {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, 0 < t f) (x : FieldSpace) : 0 ≤ weightedSqNorm t x := by
  unfold weightedSqNorm
  have h1 : 0 ≤ ∑ i, invCouplingInnerCLM t (connectionComponent i x) (connectionComponent i x) :=
    Finset.sum_nonneg fun i _ => by rw [couplingWeightedInnerLinear_apply]; exact couplingWeightedInner_self_nonneg ht _
  have h2 : 0 ≤ ⟪spinorComponent x, spinorComponent x⟫ := real_inner_self_nonneg
  linarith

theorem eq_zero_of_weightedSqNorm_eq_zero {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, 0 < t f) {x : FieldSpace} (h : weightedSqNorm t x = 0) : x = 0 := by
  unfold weightedSqNorm at h
  have h1 : 0 ≤ ∑ i, invCouplingInnerCLM t (connectionComponent i x) (connectionComponent i x) :=
    Finset.sum_nonneg fun i _ => by rw [couplingWeightedInnerLinear_apply]; exact couplingWeightedInner_self_nonneg ht _
  have h2 : 0 ≤ ⟪spinorComponent x, spinorComponent x⟫ := real_inner_self_nonneg
  have hs : ∑ i, invCouplingInnerCLM t (connectionComponent i x) (connectionComponent i x) = 0 := by linarith
  have hv : ⟪spinorComponent x, spinorComponent x⟫ = 0 := by linarith
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
    rw [couplingWeightedInnerLinear_apply]; exact couplingWeightedInner_self_nonneg ht (connectionComponent i x)).1 hs
  apply FibreAlgebraLinearMaps.orthogonalSum_ext
  · refine PiLp.ext fun i => ?_
    have := hi i (Finset.mem_univ _)
    rw [couplingWeightedInnerLinear_apply] at this
    exact eq_zero_of_couplingWeightedInner_self_eq_zero ht this
  · exact inner_self_eq_zero.1 hv

theorem eq_zero_of_isInvertible_of_apply_eq_zero {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {L : A →L[ℝ] B} (hL : L.IsInvertible) {x : A} (h : L x = 0) : x = 0 := by
  obtain ⟨e, rfl⟩ := hL
  exact (ContinuousLinearEquiv.map_eq_zero_iff e).1 h

theorem infinitesimalAction_eq_zero_of_gaugeFixing_eq_zero [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact TipParallelSectionProperties] [Fact RealizationFieldEquationFormulas]
    [Fact GaugeFixingIntegrationByParts] [Fact IntegralDerivVanishes] (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (hM : D.IsConcreteRealization 𝒮) (s : ℝ) (u : rapidEquivariantSubmodule fieldNegationSymmetry)
    (ξ : D.GaugeAlgebraSectionSpace) (h : 𝒮.gaugeFixing s u (𝒮.infinitesimalAction s u ξ) = 0) : 𝒮.infinitesimalAction s u ξ = 0 := by
  set w := 𝒮.infinitesimalAction s u ξ with hw
  obtain ⟨hc, -, -, hdz⟩ := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 hM s u
  obtain ⟨-, hv, -, hdw⟩ := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 hM s w
  obtain ⟨hT, -, -, -⟩ := ((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.2.2.1 ξ
  obtain ⟨-, -, -, -, -, -, hD'⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, hDt, -⟩ := hD' D hD
  have ht : ∀ f, 0 < D.couplings f := fun f => (hDt f).1
  have hinf : ∀ z ∈ originComplement, D.variation s w.1 z = planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.configuration s u.1) (gaugeAlgebraFunction ξ) z :=
    fun z hz => (hdz z hz).2.2.2.2.2.2 ξ
  have hgf : ∀ z ∈ originComplement, gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.configuration s u.1) (D.variation s w.1) z = 0 := by
    intro z hz
    obtain ⟨-, -, hνM, -, -, hδ, -⟩ := hdz z hz
    have h1 := (hδ w).2
    rw [h] at h1
    exact eq_zero_of_isInvertible_of_apply_eq_zero hνM (by rw [← h1]; rfl)
  have ha : ∀ i, IsRapidlyDecaying (fun z => InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((w.1 z).fst i)) := fun i p =>
    isScaledDerivBounded_clm_comp (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ∘L connectionComponent i) (w.2.1 p)
  have hF := (Fact.out : IntegralDerivVanishes).1 (fun x => (D.warpedMetricAt s).fiberWarpProduct x * couplingWeightedInner D.couplings (potentialRe (D.warpedMetricAt s) (D.variation s w.1) x) (gaugeAlgebraFunction ξ x)) 1
    (isRapidlyDecaying_lengthScale_mul_couplingWeightedInner D hD s ξ _ (ha 0))
  have hG := (Fact.out : IntegralDerivVanishes).1 (fun x => (D.warpedMetricAt s).fiberWarpProduct x * couplingWeightedInner D.couplings (potentialIm (D.warpedMetricAt s) (D.variation s w.1) x) (gaugeAlgebraFunction ξ x))
    Complex.I (isRapidlyDecaying_lengthScale_mul_couplingWeightedInner D hD s ξ _ (ha 2))
  set F := fun z => weightedSqNorm D.couplings (D.variation s w.1 z) * (D.warpedMetricAt s).volumeDensity z with hFdef
  have hvol : ∀ z, 0 < (D.warpedMetricAt s).volumeDensity z := fun z =>
    mul_pos (Real.exp_pos _) (fiberWarpProduct_bounds D hD s z).1
  have hae : F =ᵐ[volume] fun z => -(derivAlongReal (fun x => (D.warpedMetricAt s).fiberWarpProduct x * couplingWeightedInner D.couplings (potentialRe (D.warpedMetricAt s) (D.variation s w.1) x) (gaugeAlgebraFunction ξ x)) z +
      derivAlongImag (fun x => (D.warpedMetricAt s).fiberWarpProduct x * couplingWeightedInner D.couplings (potentialIm (D.warpedMetricAt s) (D.variation s w.1) x) (gaugeAlgebraFunction ξ x)) z) := by
    refine Filter.eventuallyEq_of_mem (compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))) fun z hz => ?_
    have hG' := (Fact.out : GaugeFixingIntegrationByParts) D hD s (D.configuration s u.1) (D.variation s w.1) (gaugeAlgebraFunction ξ) hc hv hT.contDiffOn z hz
    rw [← hG', hgf z hz, ← hinf z hz]
    simp only [hFdef, weightedSqNorm, ← couplingWeightedInnerLinear_apply, map_zero, ContinuousLinearMap.zero_apply, zero_add]
    rfl
  have hint : Integrable F := by
    refine (Integrable.congr ?_ hae.symm)
    exact (hF.1.add hG.1).neg
  have hI : ∫ z, F z = 0 := by
    rw [integral_congr_ae hae, integral_neg]
    simp only [derivAlongReal, derivAlongImag]
    rw [integral_add hF.1 hG.1, hF.2, hG.2]
    simp
  have hF0 := (integral_eq_zero_iff_of_nonneg (fun z => mul_nonneg (weightedSqNorm_nonneg ht _) (hvol z).le) hint).1 hI
  have hcont : ContinuousOn F originComplement := by
    have hsm := warpedMetricAt_isSmoothPositiveOn D hD s
    refine ((continuous_weightedSqNorm D.couplings).comp_continuousOn hv.continuousOn).mul ?_
    exact (Real.continuous_exp.comp_continuousOn (hsm.contDiffOn_logConformalFactor.continuousOn.const_smul (2 : ℝ))).mul
      (hsm.contDiffOn_firstFiberWarp.continuousOn.mul hsm.contDiffOn_secondFiberWarp.continuousOn)
  have hEq := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hF0) isOpen_puncturedPlane hcont continuousOn_const
  have hw0 : ∀ z ∈ originComplement, w.1 z = 0 := by
    intro z hz
    have h1 : F z = 0 := hEq hz
    have h2 : weightedSqNorm D.couplings (D.variation s w.1 z) = 0 := by
      rcases mul_eq_zero.1 h1 with h3 | h3
      · exact h3
      · exact absurd h3 (hvol z).ne'
    exact eq_zero_of_isInvertible_of_apply_eq_zero (hdw z hz).1 (eq_zero_of_weightedSqNorm_eq_zero ht h2)
  apply Subtype.ext
  funext z
  by_cases hz : z = 0
  · subst hz; exact w.2.2.1
  · exact hw0 z hz

end GaugeActionFreeness
end MonopoleEquations
