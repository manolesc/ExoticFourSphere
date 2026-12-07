import MonopoleEquations.CuspNeckDensities.CompactRegionDensitySmoothNear
open scoped ContDiff Topology Real ComplexConjugate Interval
open Metric Set Filter Complex FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CompactRegionDiscCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
attribute [local irreducible] LengthIndependentData.complexCoordinate LengthIndependentData.density LengthIndependentData.phaseForm LengthIndependentData.cuspDepthOfData

variable (P : LengthIndependentData)

theorem comp_base_add_sliceEmbedding_eq {A : Type} (F : ParameterPoint → A) (q : ℝ × ℝ × ℂ) :
    (fun z => F (((q, (0:ℝ)), (0:ℂ)) + sliceEmbedding z)) = fun p => F ((q, p.1), p.2) :=
  funext fun p => by rw [base_add_sliceEmbedding_apply]

theorem comp_pair_zero_add_inr_eq {A : Type} (F : ParameterPoint → A) (y : (ℝ × ℝ × ℂ) × ℝ) :
    (fun z => F ((y, (0:ℂ)) + ContinuousLinearMap.inr ℝ ((ℝ × ℝ × ℂ) × ℝ) ℂ z)) = fun ξ => F (y, ξ) :=
  funext fun p => by rw [pair_zero_add_inr_apply]

theorem hasCompactCharts (hS : P.StandardHypotheses) (hD : SmoothDiffeoFamilyClosure) (hPun : PunctureEstimatesHold) (hL : TraceSecondDerivRules) (hCa : CarriesHolomorphicallySpec) : P.HasCompactCharts := by
  intro b
  have h := isSmoothCoordinateInverse P hS hD
  have hSf := isOpen_offPunctures P hS hPun
  obtain ⟨r, hr0, hr⟩ := exists_pos_isGoodDiscRadius P hS hD hPun b
  have hrne : r ≠ 0 := hr0.ne'
  obtain ⟨V, hV, hKV, hphs, hphd⟩ := exists_isOpen_hasFDerivAt_radialPrimitive P hS h hSf hr
  obtain ⟨m, hm, hmK⟩ := exists_pos_le_densitySecondDerivSum P hS h hL hr
  have hK := isCompact_compactParameterSet P hS b
  have hKob : compactParameterSet P b ⊆ chartInDomainSet P r := fun x hx => (hr x.1.1 hx.1.1.1 x.2 hx.1.2).1
  have hKou : compactParameterSet P b ⊆ discChartMemDomain P r := fun x hx => mem_potentialDomain_of_mem_compactParameterSet P hS h hr x hx
  have hKol : compactParameterSet P b ⊆ discChartOffPunctures P r := fun x hx => ⟨hKob hx, hx.1.1.1.2.2.1⟩
  have hK6 : IsCompact ((fun x : ParameterPoint => (x.1, rescaledCoordinateDifference P r x)) '' compactParameterSet P b) :=
    hK.image (continuous_fst.prodMk (contDiff_rescaledCoordinateDifference P h r).continuous)
  obtain ⟨C1, hC1, J1⟩ := exists_jetBoundedOn_comp_affine (Z := ℝ × ℂ) isOpen_univ hK (subset_univ _) (contDiff_rescaledCoordinateDifference P h r).contDiffOn
  obtain ⟨C2, hC2, J2⟩ := exists_jetBoundedOn_comp_affine (Z := ℝ × ℂ) hV hK hKV hphs
  obtain ⟨C3, hC3, J3⟩ := exists_jetBoundedOn_comp_affine (Z := ℝ × ℂ) (isOpen_discChartMemDomain P hS h r) hK hKou (contDiffOn_rescaledPotential P hS h r)
  obtain ⟨C4, hC4, J4⟩ := exists_jetBoundedOn_comp_affine (Z := ℝ × ℂ) (isOpen_chartInDomainSet P h hSf r) hK hKob (contDiffOn_chartCuspDepth P hS h r)
  obtain ⟨C5, hC5, J5⟩ := exists_jetBoundedOn_comp_affine (Z := ℂ) (isOpen_discChartOffPunctures P h hSf r) hK hKol (contDiffOn_logCuspDepthRatio P hS h r)
  obtain ⟨C6, hC6, J6⟩ := exists_jetBoundedOn_comp_affine (Z := ℂ) isOpen_univ hK6 (subset_univ _) (contDiff_rescaledTransition P h r).contDiffOn
  have hrm : 0 < r ^ 2 * m := by positivity
  have hri := (inv_pos.2 hrm).le
  set C := 1 + C1 + C2 + C3 + C4 + C5 + C6 + (r ^ 2 * m)⁻¹ with hCdef
  have hC1' : C1 ≤ C := by linarith
  have hC2' : C2 ≤ C := by linarith
  have hC3' : C3 ≤ C := by linarith
  have hC4' : C4 ≤ C := by linarith
  have hC5' : C5 ≤ C := by linarith
  have hC6' : C6 ≤ C := by linarith
  have hCi : (r ^ 2 * m)⁻¹ ≤ C := by linarith
  have hCone : 1 ≤ C := by linarith
  refine ⟨C, hCone, fun t ht htb τ₀ hτ₀ x₀ hx₀ hre him hbe => ?_⟩
  set q : ℝ × ℝ × ℂ := (t, τ₀, x₀) with hqd
  have hq : q ∈ admissibleParameters P b := ⟨⟨⟨ht.1, ht.2⟩, htb⟩, hτ₀, hx₀, hre, him, hbe⟩
  have hmem : ∀ σ ∈ Icc (τ₀ - 1) (τ₀ + 1), ∀ ξ ∈ closedBall (0:ℂ) 1, ((q, σ), ξ) ∈ compactParameterSet P b := by
    intro σ hσ ξ hξ
    exact ⟨⟨⟨hq, by constructor <;> linarith [hσ.1, hσ.2, hτ₀.1, hτ₀.2]⟩, hξ⟩, hσ.1, hσ.2⟩
  have hS2 : ∀ z ∈ Icc (τ₀ - 1) (τ₀ + 1) ×ˢ ball (0:ℂ) 1, ((q, (0:ℝ)), (0:ℂ)) + sliceEmbedding z ∈ compactParameterSet P b := by
    intro z hz; rw [base_add_sliceEmbedding_apply]; exact hmem z.1 hz.1 z.2 (ball_subset_closedBall hz.2)
  refine ⟨discChart P r q, fun p => rescaledCoordinateDifference P r ((q, p.1), p.2), fun p => radialPrimitive P r ((q, p.1), p.2),
    fun p => rescaledPotential P r ((q, p.1), p.2), fun p => chartCuspDepth P r ((q, p.1), p.2), fun _ => 0, ?_⟩
  refine ⟨discChart_apply_zero P h r q, fun ξ hξ => (hr q hq ξ (ball_subset_closedBall hξ)).1, contDiffOn_const,
    fun ξ _ => rescaledCoordinateDifference_base_eq P h hrne q ξ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have := J1 _ sliceEmbedding norm_sliceEmbedding_le_one _ hS2; rw [comp_base_add_sliceEmbedding_eq] at this; exact jetBoundedOn_mono this hC1'
    · have := J2 _ sliceEmbedding norm_sliceEmbedding_le_one _ hS2; rw [comp_base_add_sliceEmbedding_eq] at this; exact jetBoundedOn_mono this hC2'
    · have := J3 _ sliceEmbedding norm_sliceEmbedding_le_one _ hS2; rw [comp_base_add_sliceEmbedding_eq] at this; exact jetBoundedOn_mono this hC3'
    · have := J4 _ sliceEmbedding norm_sliceEmbedding_le_one _ hS2; rw [comp_base_add_sliceEmbedding_eq] at this; exact jetBoundedOn_mono this hC4'
  · intro σ hσ ξ hξ v
    have hx : ((q, σ), ξ) ∈ compactParameterSet P b := hmem σ hσ ξ (ball_subset_closedBall hξ)
    set Z' : ℂ → ℂ := fun y => rescaledCoordinateDifference P r ((q, σ), y) with hZ'
    set Φ' : ℂ → ℂ := fun ζ => rescaledTransition P r ((q, σ), ζ) with hΦ'
    have hZd : ContDiff ℝ ∞ Z' := (contDiff_rescaledCoordinateDifference P h r).comp (by fun_prop)
    have hΦd : ContDiff ℝ ∞ Φ' := (contDiff_rescaledTransition P h r).comp (by fun_prop)
    have hid : Φ' ∘ Z' = id := funext fun y => rescaledTransition_rescaledCoordinateDifference P h hrne q σ y
    have hc := ((hΦd.differentiable (by simp) (Z' ξ)).hasFDerivAt).comp ξ
      ((hZd.differentiable (by simp) ξ).hasFDerivAt)
    rw [hid] at hc
    have hu := hc.unique (hasFDerivAt_id ξ)
    have hv : fderiv ℝ Φ' (Z' ξ) (fderiv ℝ Z' ξ v) = v := by
      have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hu; simpa using this
    have hJ := J6 ((q, σ), 0) (ContinuousLinearMap.inr ℝ ((ℝ × ℝ × ℂ) × ℝ) ℂ)
      (ContinuousLinearMap.norm_inr_le_one ℝ _ _) {Z' ξ} (fun z hz => by
        rw [mem_singleton_iff.1 hz, pair_zero_add_inr_apply]; exact ⟨((q, σ), ξ), hx, rfl⟩)
    rw [comp_pair_zero_add_inr_eq] at hJ
    have hb6 : ‖fderiv ℝ Φ' (Z' ξ)‖ ≤ C6 := by
      have := (hJ (Z' ξ) rfl).2 1 (by norm_num)
      rwa [norm_iteratedFDeriv_one] at this
    calc ‖v‖ = ‖fderiv ℝ Φ' (Z' ξ) (fderiv ℝ Z' ξ v)‖ := by rw [hv]
      _ ≤ ‖fderiv ℝ Φ' (Z' ξ)‖ * ‖fderiv ℝ Z' ξ v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖fderiv ℝ Z' ξ v‖ := by gcongr; linarith
  · intro σ hσ ξ hξ
    have hx : ((q, σ), ξ) ∈ compactParameterSet P b := hmem σ hσ ξ (ball_subset_closedBall hξ)
    have hG : ∀ z, HasDerivAt (fun w : ℂ => P.complexCoordinate σ P.baseBound x₀ + (r:ℂ) * w) (r:ℂ) z := fun z => by
      simpa using ((hasDerivAt_id z).const_mul (r:ℂ)).const_add (P.complexCoordinate σ P.baseBound x₀)
    refine ⟨fun w => P.complexCoordinate σ P.baseBound x₀ + (r:ℂ) * w, fun _ => 0, by fun_prop,
      by rw [(hG _).deriv]; exact_mod_cast hrne, analyticAt_const, ?_, ?_⟩
    · exact Eventually.of_forall fun y =>
        ((contDiff_discChart_fixed_radius P h r).comp (by fun_prop : ContDiff ℝ ∞ fun ξ : ℂ => (q, ξ))).contDiffAt
    · have hnb : ∀ᶠ y in 𝓝 ξ, ((q, σ), y) ∈ V :=
        (by fun_prop : Continuous fun y : ℂ => ((q, σ), y)).continuousAt.preimage_mem_nhds
          (hV.mem_nhds (hKV hx))
      filter_upwards [hnb] with y hy
      refine ⟨?_, ?_, ?_⟩
      · show P.complexCoordinate σ P.baseBound (discChart P r q y) = P.complexCoordinate σ P.baseBound x₀ + r * rescaledCoordinateDifference P r ((q, σ), y)
        exact (complexCoordinate_add_rescaledCoordinateDifference P h hrne q σ y).symm
      · show P.density t σ P.baseBound (discChart P r q y) +
          2 * logNorm (deriv (fun w : ℂ => P.complexCoordinate σ P.baseBound x₀ + (r:ℂ) * w) (rescaledCoordinateDifference P r ((q, σ), y))) = rescaledPotential P r ((q, σ), y)
        rw [(hG _).deriv]
        simp only [rescaledPotential, logNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
        rfl
      · show (P.phaseForm σ (discChart P r q y)).comp (fderiv ℝ (discChart P r q) y) =
          fderiv ℝ (fun y => radialPrimitive P r ((q, σ), y) + (((fun _ : ℂ => (0:ℝ)) y : ℝ) : ℂ) * I) y +
            fderiv ℝ ((fun _ : ℂ => (0:ℂ)) ∘ fun y => rescaledCoordinateDifference P r ((q, σ), y)) y
        have e1 : (fun y => radialPrimitive P r ((q, σ), y) + (((fun _ : ℂ => (0:ℝ)) y : ℝ) : ℂ) * I) =
            fun y => radialPrimitive P r ((q, σ), y) := by funext y; simp
        have e2 : ((fun _ : ℂ => (0:ℂ)) ∘ fun y => rescaledCoordinateDifference P r ((q, σ), y)) = fun _ => 0 := rfl
        have e3 := (hphd _ hy).fderiv
        dsimp only at e3
        rw [e1, e2, e3]
        simp only [fderiv_const_apply, add_zero]
        rfl
  · intro σ hσ ξ hξ
    have hx : ((q, σ), ξ) ∈ compactParameterSet P b := hmem σ hσ ξ (ball_subset_closedBall hξ)
    have hsm := isSmoothNear_densityOfParameters_of_mem_compactParameterSet P hS h hr _ hx
    have hzG := complexCoordinate_add_rescaledCoordinateDifference P h hrne q σ ξ
    have hsm' : IsSmoothNear (densityOfParameters P) ((t, σ), P.complexCoordinate σ P.baseBound x₀ + (r:ℂ) * rescaledCoordinateDifference P r ((q, σ), ξ)) := by
      rw [hzG]; exact hsm
    refine ⟨fun w => densityOfParameters P ((t, σ), P.complexCoordinate σ P.baseBound x₀ + (r:ℂ) * w) + 2 * Real.log r, ?_, ?_, ?_⟩
    · filter_upwards [isSmoothNear_comp_complexAffine_snd (t, σ) _ _ hsm'] with w hw
      exact hw.add contDiffAt_const
    · refine Eventually.of_forall fun y => ?_
      show rescaledPotential P r ((q, σ), y) = densityOfParameters P ((t, σ), P.complexCoordinate σ P.baseBound x₀ + (r:ℂ) * rescaledCoordinateDifference P r ((q, σ), y)) + 2 * Real.log r
      rw [complexCoordinate_add_rescaledCoordinateDifference P h hrne q σ y]
      simp only [rescaledPotential, densityOfParameters, h.complexCoordinateInv_complexCoordinate]
      rfl
    · rw [hCa.traceIteratedFDeriv_eq_traceSecondDeriv]
      have hV' : IsSmoothNear (fun y => densityOfParameters P ((t, σ), y)) (P.complexCoordinate σ P.baseBound x₀ + (r:ℂ) * rescaledCoordinateDifference P r ((q, σ), ξ)) := by
        have hc : Continuous fun y : ℂ => ((t, σ), y) := by fun_prop
        filter_upwards [hc.continuousAt.tendsto.eventually hsm'] with w hw
        exact hw.comp w (by fun_prop)
      have hA : AnalyticAt ℂ (fun w : ℂ => P.complexCoordinate σ P.baseBound x₀ + (r:ℂ) * w) (rescaledCoordinateDifference P r ((q, σ), ξ)) := by fun_prop
      have e1 := (hL.traceSecondDeriv_add_sub (isSmoothNear_comp_complexAffine_snd (t, σ) _ _ hsm')
        (Eventually.of_forall fun _ => contDiffAt_const : IsSmoothNear (fun _ : ℂ => 2 * Real.log r) _)).1
      rw [e1, hL.traceSecondDeriv_const, add_zero, (hL.traceSecondDeriv_comp_analyticAt hA hV').1]
      have hG : HasDerivAt (fun w : ℂ => P.complexCoordinate σ P.baseBound x₀ + (r:ℂ) * w) (r:ℂ) (rescaledCoordinateDifference P r ((q, σ), ξ)) := by
        simpa using ((hasDerivAt_id (rescaledCoordinateDifference P r ((q, σ), ξ))).const_mul (r:ℂ)).const_add (P.complexCoordinate σ P.baseBound x₀)
      rw [hG.deriv, hzG]
      have hLam : m ≤ densitySecondDerivSum P r ((q, σ), ξ) := hmK _ hx
      have e2 : traceSecondDeriv (fun y => densityOfParameters P ((t, σ), y)) (P.complexCoordinate σ P.baseBound (discChart P r q ξ)) = densitySecondDerivSum P r ((q, σ), ξ) := rfl
      rw [e2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      have h1 : C⁻¹ ≤ r ^ 2 * m := inv_le_of_inv_le₀ hrm hCi
      have h2 : r ^ 2 * m ≤ r ^ 2 * densitySecondDerivSum P r ((q, σ), ξ) := mul_le_mul_of_nonneg_left hLam (sq_nonneg r)
      linarith
  · intro σ _ ξ _
    refine ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun y => ?_⟩
    simp [chartCuspDepth]
  · refine ⟨?_, fun ξ hξ => (hr q hq ξ (ball_subset_closedBall hξ)).2.2.2.le⟩
    have := J5 ((q, τ₀), 0) (ContinuousLinearMap.inr ℝ ((ℝ × ℝ × ℂ) × ℝ) ℂ)
      (ContinuousLinearMap.norm_inr_le_one ℝ _ _) (ball 0 1) (fun z hz => by
        rw [pair_zero_add_inr_apply]; exact hmem τ₀ ⟨by linarith, by linarith⟩ z (ball_subset_closedBall hz))
    rw [comp_pair_zero_add_inr_eq] at this
    exact jetBoundedOn_mono this hC5'
  · intro ξ
    classical
    have hl : 1 ≤ P.baseModulus := by have := ten_lt_baseModulus P hS; linarith
    by_cases hex : ∃ ξ' ∈ ball (0:ℂ) 1, ∃ j k, discChart P r q ξ' = ξ + rectangularLatticePoint P.baseModulus j k
    · obtain ⟨ξ₁, hξ₁, j₁, k₁, e₁⟩ := hex
      refine ⟨{ξ₁}, by simp; linarith, fun ξ' hξ' ⟨j, k, e⟩ => ?_⟩
      rw [Finset.mem_singleton]
      have d1 := (hr q hq ξ' (ball_subset_closedBall hξ')).2.2.1
      have d2 := (hr q hq ξ₁ (ball_subset_closedBall hξ₁)).2.2.1
      have hdiff : discChart P r q ξ' - discChart P r q ξ₁ = rectangularLatticePoint P.baseModulus (j - j₁) (k - k₁) := by
        rw [e, e₁, ← latticePoint_sub]; ring
      have hn : ‖rectangularLatticePoint P.baseModulus (j - j₁) (k - k₁)‖ < 1 := by
        rw [← hdiff]
        calc ‖discChart P r q ξ' - discChart P r q ξ₁‖ = ‖(discChart P r q ξ' - q.2.2) - (discChart P r q ξ₁ - q.2.2)‖ := by ring_nf
          _ ≤ ‖discChart P r q ξ' - q.2.2‖ + ‖discChart P r q ξ₁ - q.2.2‖ := norm_sub_le _ _
          _ < 1 := by linarith
      obtain ⟨hj, hk⟩ := eq_zero_of_norm_latticePoint_lt_one hl hn
      have hj' : j = j₁ := by omega
      have hk' : k = k₁ := by omega
      subst hj' hk'
      exact discChart_injective P h hrne q (e.trans e₁.symm)
    · exact ⟨∅, by simp; linarith, fun ξ' hξ' hj => absurd ⟨ξ', hξ', hj⟩ hex⟩

end CompactRegionDiscCharts
end MonopoleEquations
