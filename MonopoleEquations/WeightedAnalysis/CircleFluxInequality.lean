import MonopoleEquations.WeightedAnalysis.PolarPointRotation
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace PolarRotationInner
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem inner_couplingScale_adjointAction_of_mem_unitary (t : GaugeFactor 2 2 → ℝ) (ht : ∀ f, 0 < t f) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ η : GaugeAlgebra) :
    ⟪InfinitesimalGaugeAlgebra.couplingScale (fun f => (√(t f))⁻¹) (InfinitesimalGaugeAlgebra.adjointAction g ξ), InfinitesimalGaugeAlgebra.couplingScale (fun f => (√(t f))⁻¹) (InfinitesimalGaugeAlgebra.adjointAction g η)⟫ = couplingWeightedInner t ξ η := by
  rw [InfinitesimalGaugeAlgebra.couplingScale_adjointAction, InfinitesimalGaugeAlgebra.couplingScale_adjointAction, InfinitesimalGaugeAlgebra.inner_adjointAction_adjointAction_of_mem_unitary hg, inner_couplingScale_inv_sqrt t ht]

theorem norm_sq_couplingScale_adjointAction_of_mem_unitary (t : GaugeFactor 2 2 → ℝ) (ht : ∀ f, 0 < t f) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : GaugeAlgebra) :
    ‖InfinitesimalGaugeAlgebra.couplingScale (fun f => (√(t f))⁻¹) (InfinitesimalGaugeAlgebra.adjointAction g ξ)‖ ^ 2 = couplingWeightedInner t ξ ξ := by
  rw [← real_inner_self_eq_norm_sq, inner_couplingScale_adjointAction_of_mem_unitary t ht hg]

theorem continuous_couplingWeightedInner (t : GaugeFactor 2 2 → ℝ) (ht : ∀ f, 0 < t f) {f g : ℝ → GaugeAlgebra} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun θ => couplingWeightedInner t (f θ) (g θ) := by
  simp only [← inner_couplingScale_inv_sqrt t ht]
  exact ((InfinitesimalGaugeAlgebra.couplingScale _).continuous.comp hf).inner ((InfinitesimalGaugeAlgebra.couplingScale _).continuous.comp hg)

theorem inner_couplingScale_adjointAction_eq_star (t : GaugeFactor 2 2 → ℝ) (ht : ∀ f, 0 < t f) {g : GaugeAmbientAlgebra 2 2} (p X : GaugeAlgebra) :
    ⟪p, InfinitesimalGaugeAlgebra.couplingScale (fun f => (√(t f))⁻¹) (InfinitesimalGaugeAlgebra.adjointAction g X)⟫ =
      couplingWeightedInner t X (InfinitesimalGaugeAlgebra.adjointAction (star g) (InfinitesimalGaugeAlgebra.couplingScale (fun f => √(t f)) p)) := by
  rw [← inner_couplingScale_inv_sqrt t ht, ← InfinitesimalGaugeAlgebra.inner_couplingScale, real_inner_comm, InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star, InfinitesimalGaugeAlgebra.inner_couplingScale,
    InfinitesimalGaugeAlgebra.couplingScale_adjointAction, InfinitesimalGaugeAlgebra.couplingScale_adjointAction, InfinitesimalGaugeAlgebra.couplingScale_couplingScale, InfinitesimalGaugeAlgebra.couplingScale_couplingScale]
  congr 3
  congr 1
  funext f
  have h0 : √(t f) ≠ 0 := (Real.sqrt_pos.2 (ht f)).ne'
  simp only [Pi.mul_apply]
  field_simp

end PolarRotationInner

open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath PolarRotationInner

theorem circleFluxInequality_of_halfCircleBound [Fact WeightProperties] [Fact HolonomyCentraliserProperties] [Fact HalfCircleInnerProductBound] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact FrameChangeActionProperties] :
    CircleFluxInequality := by
  intro D hD s ζ hζ hσ hNF r hr
  have hA : FrameChangeActionProperties := Fact.out
  have hM := (Fact.out : WeightProperties).2.2.2.2.2.2 D hD
  have hC := (Fact.out : HolonomyCentraliserProperties) D hD s
  have hP : HalfCircleInnerProductBound := Fact.out
  have hS : SeedReferenceProperties := Fact.out
  have hZ : InterpolatedMetricFamilyProperties := Fact.out
  have ht : ∀ f, 0 < D.couplings f := fun f => (hM.2.2.2.2.1 f).1
  have hτ : D.path.tauAt s ∈ Icc (0 : ℝ) 1 := (hM.2.2.2.1 s).1
  have hZτ := hZ.2.2.2.2.2.1 _ hτ
  have hSτ := (hS.2.2.2.2.2.1 _ hτ (D.path.exponentsAt s)).2.2
  have hr0 : 0 < r := hr.1
  have hmem : ∀ θ, polarPoint r θ ∈ originComplement := fun θ => polarPoint_ne_zero hr0 θ
  have hnorm : ∀ θ, ‖polarPoint r θ‖ = r := norm_polarPoint hr0.le
  have hpolc : Continuous (polarPoint r) :=
    continuous_iff_continuousAt.2 fun θ => (hasDerivAt_polarPoint r θ).continuousAt
  have hdiff : ∀ θ, DifferentiableAt ℝ ζ (polarPoint r θ) := fun θ =>
    (hζ.differentiableOn (by simp)).differentiableAt (isOpen_puncturedPlane.mem_nhds (hmem θ))
  have hζc : Continuous fun θ => ζ (polarPoint r θ) := hζ.continuousOn.comp_continuous hpolc hmem
  have hFc : Continuous fun θ => fderiv ℝ ζ (polarPoint r θ) :=
    (hζ.continuousOn_fderiv_of_isOpen isOpen_puncturedPlane (by simp)).comp_continuous hpolc hmem
  have hgu : ∀ θ, torusExp (D.path.exponentsAt s) (-θ) ∈ unitary (GaugeAmbientAlgebra 2 2) := fun θ => hA.2.2.2.2.2.2.2.2.2.1 _ _
  have hgc : Continuous fun θ => torusExp (D.path.exponentsAt s) (-θ) := continuous_iff_continuousAt.2 fun θ =>
    (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 (D.path.exponentsAt s) (-θ)).continuousAt.comp continuous_neg.continuousAt
  have hAdc : Continuous fun θ => InfinitesimalGaugeAlgebra.adjointAction (torusExp (D.path.exponentsAt s) (-θ)) :=
    (InfinitesimalGaugeAlgebra.contDiff_adjointAction (r := 2) (s := 2)).continuous.comp hgc
  have hWc : Continuous fun θ => (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) :=
    (hZτ.2.1.continuous.comp hpolc).mul (hZτ.2.2.1.continuous.comp hpolc)
  have hW1 : ∀ θ, 1 ≤ (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) := fun θ => by
    have h := hZτ.2.2.2.2 (polarPoint r θ)
    exact one_le_mul_of_one_le_of_one_le h.2.2.2.2.1 h.2.2.2.2.2.1
  have hWK : ∀ θ, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) ≤ 8 / 7 := fun θ =>
    ((hZτ.2.2.2.2 (polarPoint r θ)).2.2.2.2.2.2.1).trans (coshWeight_le_of_norm_lt (by rw [hnorm]; linarith [hr.2]))
  obtain ⟨X, hX⟩ : ∃ X : ℝ → GaugeAlgebra, X = fun θ => fderiv ℝ ζ (polarPoint r θ) (polarPoint r θ) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ → GaugeAlgebra, V = fun θ =>
      fderiv ℝ ζ (polarPoint r θ) (Complex.I * polarPoint r θ) - InfinitesimalGaugeAlgebra.bracket (torusVector (D.path.exponentsAt s)) (ζ (polarPoint r θ)) := ⟨_, rfl⟩
  have hXc : Continuous X := hX ▸ hFc.clm_apply hpolc
  have hVc : Continuous V := hV ▸
    (hFc.clm_apply (continuous_const.mul hpolc)).sub ((InfinitesimalGaugeAlgebra.bracket (torusVector (D.path.exponentsAt s))).continuous.comp hζc)
  obtain ⟨v, hv⟩ : ∃ v : ℝ → GaugeAlgebra, v = fun θ =>
      InfinitesimalGaugeAlgebra.couplingScale (fun f => (√(D.couplings f))⁻¹) (InfinitesimalGaugeAlgebra.adjointAction (torusExp (D.path.exponentsAt s) (-θ)) (ζ (polarPoint r θ))) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → GaugeAlgebra, w = fun θ =>
      (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) • InfinitesimalGaugeAlgebra.couplingScale (fun f => (√(D.couplings f))⁻¹) (InfinitesimalGaugeAlgebra.adjointAction (torusExp (D.path.exponentsAt s) (-θ)) (X θ)) := ⟨_, rfl⟩
  have hvd : ∀ θ, HasDerivAt v
      (InfinitesimalGaugeAlgebra.couplingScale (fun f => (√(D.couplings f))⁻¹) (InfinitesimalGaugeAlgebra.adjointAction (torusExp (D.path.exponentsAt s) (-θ)) (V θ))) θ := fun θ => by
    rw [hv, hV]; exact hasDerivAt_couplingScale_adjointAction_polarPoint hA _ _ ζ r θ (hdiff θ)
  have hdv : deriv v = fun θ => InfinitesimalGaugeAlgebra.couplingScale (fun f => (√(D.couplings f))⁻¹) (InfinitesimalGaugeAlgebra.adjointAction (torusExp (D.path.exponentsAt s) (-θ)) (V θ)) :=
    funext fun θ => (hvd θ).deriv
  have hv1 : ContDiff ℝ 1 v := contDiff_one_iff_deriv.2 ⟨fun θ => (hvd θ).differentiableAt, by
    rw [hdv]; exact (InfinitesimalGaugeAlgebra.couplingScale _).continuous.comp (hAdc.clm_apply hVc)⟩
  have hwc : Continuous w := by
    rw [hw]; exact hWc.smul ((InfinitesimalGaugeAlgebra.couplingScale _).continuous.comp (hAdc.clm_apply hXc))
  have hRu : imaginaryUnitGauge * torusExp (D.path.exponentsAt s) Real.pi ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    Submonoid.mul_mem _ hA.2.2.2.2.2.2.2.2.1 (hA.2.2.2.2.2.2.2.2.2.1 _ _)
  have hv0 : v 0 = InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp (D.path.exponentsAt s) Real.pi) (v Real.pi) := by
    have e1 : torusExp (D.path.exponentsAt s) Real.pi * torusExp (D.path.exponentsAt s) (-Real.pi) = 1 := by
      rw [← hA.2.2.2.2.2.2.2.2.2.2.1, add_neg_cancel, torusExp_zero]
    have e2 : ζ (r : ℂ) = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (ζ (-(r : ℂ))) :=
      hσ (r : ℂ) (show (r : ℂ) ≠ 0 from by exact_mod_cast hr0.ne')
    simp only [hv, neg_zero, torusExp_zero, polarPoint_zero, polarPoint_pi, InfinitesimalGaugeAlgebra.adjointAction_one, ContinuousLinearMap.one_apply]
    rw [← InfinitesimalGaugeAlgebra.couplingScale_adjointAction, ← GaugeAlgebraBracketFormulas.continuousLinearMap_mul_apply (InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp (D.path.exponentsAt s) Real.pi))
      (InfinitesimalGaugeAlgebra.adjointAction (torusExp (D.path.exponentsAt s) (-Real.pi))), ← InfinitesimalGaugeAlgebra.adjointAction_mul, mul_assoc, e1, mul_one, ← e2]
  have hfix : ∀ p, InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp (D.path.exponentsAt s) Real.pi) p = p →
      ∫ θ in (0 : ℝ)..Real.pi, ⟪p, w θ⟫ = 0 := by
    intro p hp
    have hpZ : p ∈ D.gaugeAlgebraLimitSubspace := (hC.1 p).2 hp
    have hqZ := hC.2.2.2.1 p hpZ (fun f => √(D.couplings f))
    refine (intervalIntegral.integral_congr fun θ hθ => ?_).trans (hNF r hr _ hqZ)
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    simp only [hw, hX, real_inner_smul_right, inner_couplingScale_adjointAction_eq_star _ ht, star_torusExp_neg hA]
    rw [CouplingPath.gaugeAlgebraAngularTransport, arg_polarPoint hr0 hθ, hC.2.2.2.2.1 _ hqZ]
  have key := hP GaugeAlgebra (InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp (D.path.exponentsAt s) Real.pi)) (InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hRu) hC.2.1 v w hv1 hwc hv0 hfix
  have hvw : ∀ θ, ⟪v θ, w θ⟫ =
      (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (fderiv ℝ ζ (polarPoint r θ) (polarPoint r θ)) (ζ (polarPoint r θ)) := fun θ => by
    simp only [hv, hw, hX]
    rw [real_inner_smul_right, inner_couplingScale_adjointAction_of_mem_unitary _ ht (hgu θ), couplingWeightedInner_comm]
  have hdn : ∀ θ, ‖deriv v θ‖ ^ 2 = couplingWeightedInner D.couplings (V θ) (V θ) := fun θ => by
    rw [hdv]; exact norm_sq_couplingScale_adjointAction_of_mem_unitary _ ht (hgu θ) _
  have hwn : ∀ θ, ‖w θ‖ ^ 2 = (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) ^ 2 * couplingWeightedInner D.couplings (X θ) (X θ) := fun θ => by
    simp only [hw]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sq_couplingScale_adjointAction_of_mem_unitary _ ht (hgu θ)]
  have hrhs : ∀ θ, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * r ^ 2 *
        (couplingWeightedInner D.couplings (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) +
          couplingWeightedInner D.couplings (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ))) =
      (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (X θ) (X θ) + (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (V θ) (V θ) := fun θ => by
    have hch : PlanarFieldEquations.radialCutoff (polarPoint r θ) = 1 := (hZ.2.1 (polarPoint r θ)).2.2.1 (by rw [hnorm]; linarith [hr.2])
    have hSz := hSτ (polarPoint r θ) (polarPoint_ne_zero hr0 θ)
    have hAt : potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) (polarPoint r θ) =
        (PlanarFieldEquations.radialCutoff (polarPoint r θ) * (polarPoint r θ).im / ‖polarPoint r θ‖ ^ 2) • torusVector (D.path.exponentsAt s) := hSz.2.2.1
    have hAh : potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) (polarPoint r θ) =
        -(PlanarFieldEquations.radialCutoff (polarPoint r θ) * (polarPoint r θ).re / ‖polarPoint r θ‖ ^ 2) • torusVector (D.path.exponentsAt s) := hSz.2.2.2.1
    have hrot := sq_norm_mul_add_couplingWeightedInner_eq D.couplings (fderiv ℝ ζ (polarPoint r θ)) (torusVector (D.path.exponentsAt s)) (ζ (polarPoint r θ)) (polarPoint r θ) (polarPoint_ne_zero hr0 θ)
    rw [hnorm θ] at hrot
    simp only [adjointCovDerivRe, adjointCovDerivIm, derivAlongReal, derivAlongImag, hAt, hAh, hch, one_mul, hnorm θ, hX, hV]
    rw [mul_assoc, hrot, mul_add]
  have hQX : Continuous fun θ => couplingWeightedInner D.couplings (X θ) (X θ) := continuous_couplingWeightedInner _ ht hXc hXc
  have hQV : Continuous fun θ => couplingWeightedInner D.couplings (V θ) (V θ) := continuous_couplingWeightedInner _ ht hVc hVc
  have hLHS : ∫ θ in (0 : ℝ)..Real.pi, ⟪v θ, w θ⟫ = ∫ θ in (0 : ℝ)..Real.pi,
      (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (fderiv ℝ ζ (polarPoint r θ) (polarPoint r θ)) (ζ (polarPoint r θ)) :=
    intervalIntegral.integral_congr fun θ _ => hvw θ
  have hA1 : ∫ θ in (0 : ℝ)..Real.pi, ‖deriv v θ‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (V θ) (V θ) := by
    rw [intervalIntegral.integral_congr fun θ _ => hdn θ]
    exact intervalIntegral.integral_mono_on Real.pi_pos.le (hQV.intervalIntegrable _ _)
      ((hWc.mul hQV).intervalIntegrable _ _) fun θ _ => le_mul_of_one_le_left (couplingWeightedInner_self_nonneg _ ht _) (hW1 θ)
  have hB1 : ∫ θ in (0 : ℝ)..Real.pi, ‖w θ‖ ^ 2 ≤
      8 / 7 * ∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (X θ) (X θ) := by
    rw [intervalIntegral.integral_congr fun θ _ => hwn θ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le (((hWc.pow 2).mul hQX).intervalIntegrable _ _)
      ((continuous_const.mul (hWc.mul hQX)).intervalIntegrable _ _) fun θ _ => ?_
    have h1 := hW1 θ
    have h2 := hWK θ
    have h3 := couplingWeightedInner_self_nonneg D.couplings ht (X θ)
    have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (by linarith : (0 : ℝ) ≤ (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ)) h3)
    nlinarith
  have hA0 : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, ‖deriv v θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ => sq_nonneg _
  have hB0 : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, ‖w θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ => sq_nonneg _
  have hB'0 : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (X θ) (X θ) :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ =>
      mul_nonneg (by linarith [hW1 θ]) (couplingWeightedInner_self_nonneg _ ht _)
  have hR : ∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * r ^ 2 *
        (couplingWeightedInner D.couplings (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) +
          couplingWeightedInner D.couplings (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ))) =
      (∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (X θ) (X θ)) +
        ∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (V θ) (V θ) := by
    rw [intervalIntegral.integral_congr fun θ _ => hrhs θ]
    exact intervalIntegral.integral_add ((hWc.mul hQX).intervalIntegrable _ _)
      ((hWc.mul hQV).intervalIntegrable _ _)
  rw [hR, ← hLHS]
  generalize hL : ∫ θ in (0 : ℝ)..Real.pi, ⟪v θ, w θ⟫ = L at key
  generalize ∫ θ in (0 : ℝ)..Real.pi, ‖deriv v θ‖ ^ 2 = a at key hA1 hA0
  generalize ∫ θ in (0 : ℝ)..Real.pi, ‖w θ‖ ^ 2 = b at key hB1 hB0
  generalize ∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (X θ) (X θ) = B at hB1 hB'0 ⊢
  generalize ∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (V θ) (V θ) = A at hA1 ⊢
  have hA'0 : 0 ≤ A := hA0.trans hA1
  have h1 : L ^ 2 ≤ 40 * A * (8 / 7 * B) :=
    key.trans (mul_le_mul (mul_le_mul_of_nonneg_left hA1 (by norm_num)) hB1 hB0 (by positivity))
  have h2 : L ^ 2 ≤ (37 / 10 * (B + A)) ^ 2 := by nlinarith [sq_nonneg (A - B), mul_nonneg hA'0 hB'0]
  have h3 := sq_le_sq.1 h2
  rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 37 / 10 * (B + A))] at h3

instance instFactCircleFluxInequality
    [Fact WeightProperties] [Fact HolonomyCentraliserProperties] [Fact HalfCircleInnerProductBound] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact FrameChangeActionProperties] : Fact CircleFluxInequality :=
  ⟨circleFluxInequality_of_halfCircleBound⟩

end MonopoleEquations
