import MonopoleEquations.CuspNeckDensities.RescaledDiscBounds
import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ThickCothRegionCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

theorem hasUniformChart_of_rescaledDiscBounds [Fact TraceSecondDerivRules] [Fact SurfaceDegenerationHypotheses.CarriesHolomorphicallySpec] [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] (hS : P.StandardHypotheses) {r C : ℝ} (hF : RescaledDiscBounds P r C)
    {x₀ : ℂ} (hx : x₀ ∈ closedCothBoundRegion P.thickRadius) (t : ℝ) {τ₀ : ℝ} (hτ : τ₀ ≤ -3) :
    HasUniformChart P.constants.lengthOffset (offPunctures P.baseModulus) (rectangularLatticePoint P.baseModulus) P.cuspDepthOfData (boundaryDataAtScale P t) (C + 2 * |Real.log r|) (expDecayReciprocal P.baseModulus P.constants.lengthOffset τ₀)
      (expDecayReciprocal P.baseModulus P.constants.lengthOffset '' Icc (τ₀ - 1) (τ₀ + 1)) x₀ 1 := by
  obtain ⟨-, n2, -, -, -, n6, n7, n8⟩ := constants_bounds_of_standardHypotheses hS
  have hF' := hF
  obtain ⟨r0, r1, C1, h⟩ := hF
  have hC : C ≤ C + 2 * |Real.log r| := by have := abs_nonneg (Real.log r); linarith
  have hSs : expDecayReciprocal P.baseModulus P.constants.lengthOffset '' Icc (τ₀ - 1) (τ₀ + 1) ⊆ Icc 0 (scaleOfModulus P.constants P.baseModulus) := by
    rintro _ ⟨τ, hτ', rfl⟩
    exact expDecayReciprocal_mem_Icc hS (by linarith [hτ'.2])
  have hT1 : scaleOfModulus P.constants P.baseModulus ≤ 1 := by
    unfold scaleOfModulus; exact inv_le_one_of_one_le₀ (by linarith)
  have hRg : ∀ ξ ∈ ball (0 : ℂ) 1, x₀ + r * ξ ∈ openCothBoundRegion P.thickRadius := fun ξ hξ =>
    ((h 0 ⟨le_rfl, (scaleOfModulus_pos_and_abs_mul_lt_half hS).1.le⟩ x₀ hx).1 ξ (ball_subset_closedBall hξ)).1
  have hbe : ∀ ξ ∈ ball (0 : ℂ) 1, ∀ᶠ y in 𝓝 ξ, P.cuspDepthOfData (x₀ + r * y) = 0 := fun ξ hξ => by
    filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
    exact cuspDepth_eq_zero_of_mem_openCothBoundRegion hS (hRg y hy)
  have hbe0 : P.cuspDepthOfData x₀ = 0 := cuspDepth_eq_zero_of_mem_openCothBoundRegion hS (closedCothBoundRegion_subset _ hx)
  have mono : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {C₁ : ℝ} {S : Set (ℝ × ℂ)} {f : ℝ × ℂ → A},
      C₁ ≤ C + 2 * |Real.log r| → JetBoundedOn 15 C₁ S f → JetBoundedOn 15 (C + 2 * |Real.log r|) S f :=
    fun hc hj p hp => ⟨(hj p hp).1, fun j hj' => ((hj p hp).2 j hj').trans hc⟩
  refine ⟨fun ξ => x₀ + r * ξ, fun p => p.2, rescaledLogRatio P r x₀, rescaledPotential P r x₀, fun _ => 0, fun _ => 0, ?_⟩
  refine ⟨by simp, fun ξ hξ => mem_offPunctures_of_mem_openCothBoundRegion hS (hRg ξ hξ) le_rfl, contDiffOn_const, fun _ _ => rfl,
    ⟨mono (by linarith) (jetBoundedOn_snd hT1 hSs), mono hC (jetBoundedOn_rescaledLogRatio hF' hx hSs), jetBoundedOn_rescaledPotential hF' hx hSs, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _
    have := isSmoothNear_and_norm_iteratedFDeriv_le_of_eventuallyEq_const (f := fun _ : ℝ × ℂ => (0 : ℝ)) (x := p) (c := 0) EventuallyEq.rfl
    exact ⟨this.1, fun j _ => (this.2 j).trans (by rw [norm_zero]; linarith)⟩
  · intro σ _ ξ _ v
    have : fderiv ℝ (fun y : ℂ => y) ξ = ContinuousLinearMap.id ℝ ℂ := fderiv_fun_id
    rw [this]
    simp only [ContinuousLinearMap.id_apply]
    nlinarith [norm_nonneg v]
  · rintro _ ⟨τ, hτ', rfl⟩ ξ hξ
    have e : boundaryDataAtScale P t (expDecayReciprocal P.baseModulus P.constants.lengthOffset τ) = P.fibreData t τ P.baseBound := by
      unfold boundaryDataAtScale; rw [expDecayReciprocalInv_expDecayReciprocal (by linarith)]
    rw [e]
    exact carriesHolomorphicallyAt_rescaledDisc hS hF' hx t (by linarith [hτ'.2]) hξ
  · intro σ hσ ξ hξ
    have s1 : IsSmoothNear (rescaledPotential P r x₀) (σ, ξ) := (jetBoundedOn_rescaledPotential hF' hx hSs (σ, ξ) ⟨hσ, hξ⟩).1
    have s2 : IsSmoothNear (fun y : ℂ => rescaledPotential P r x₀ (σ, y)) ξ :=
      isSmoothNear_comp (g := rescaledPotential P r x₀) (f := fun y : ℂ => (σ, y)) s1 (isSmoothNear_of_contDiff (by fun_prop) ξ)
    have s3 : IsSmoothNear (fun y : ℂ => logBasePotential P.constants σ (x₀ + r * y)) ξ := by
      refine isSmoothNear_congr (isSmoothNear_sub s2 (isSmoothNear_of_contDiff (contDiff_const (c := 2 * Real.log r)) ξ))
        (Eventually.of_forall fun y => ?_)
      simp [rescaledPotential]
    refine ⟨fun y => rescaledPotential P r x₀ (σ, y), s2, Eventually.of_forall fun _ => rfl, ?_⟩
    rw [(Fact.out : SurfaceDegenerationHypotheses.CarriesHolomorphicallySpec).traceIteratedFDeriv_eq_traceSecondDeriv]
    have hL := (Fact.out : TraceSecondDerivRules)
    have e := (hL.traceSecondDeriv_add_sub s3 (isSmoothNear_of_contDiff (contDiff_const (c := 2 * Real.log r)) ξ)).1
    rw [hL.traceSecondDeriv_const, add_zero] at e
    show _ ≤ traceSecondDeriv (fun y => logBasePotential P.constants σ (x₀ + r * y) + 2 * Real.log r) ξ
    rw [e]
    refine le_trans ?_ ((h σ (hSs hσ) x₀ hx).1 ξ (ball_subset_closedBall hξ)).2.2
    exact inv_anti₀ (by linarith) hC
  · intro σ _ ξ hξ
    refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [hbe ξ hξ] with y hy
    rw [hy]; simp
  · constructor
    · intro ξ hξ
      have := isSmoothNear_and_norm_iteratedFDeriv_le_of_eventuallyEq_const (f := fun ξ : ℂ => Real.log (P.constants.lengthOffset + P.cuspDepthOfData (x₀ + r * ξ)) - Real.log (P.constants.lengthOffset + P.cuspDepthOfData x₀))
        (x := ξ) (c := 0) (by
          filter_upwards [hbe ξ hξ] with y hy
          rw [hy, hbe0]; simp)
      exact ⟨this.1, fun j _ => (this.2 j).trans (by rw [norm_zero]; linarith)⟩
    · intro ξ hξ
      have e : (fun ξ : ℂ => Real.log (P.constants.lengthOffset + P.cuspDepthOfData (x₀ + r * ξ))) =ᶠ[𝓝 ξ] fun _ => Real.log (P.constants.lengthOffset + 0) := by
        filter_upwards [hbe ξ hξ] with y hy
        rw [hy]
      rw [e.fderiv_eq]
      simp
  · intro ξ
    simpa using exists_finset_card_le_one_latticeTranslate (l := P.baseModulus) (by linarith) r0 r1 x₀ ξ

theorem hasInnerThickCharts_of_basePotential_strictSubharmonic [Fact UniformRescaledDiscBounds] [Fact HasUniformChartSpec] [Fact TraceSecondDerivRules] [Fact SurfaceDegenerationHypotheses.CarriesHolomorphicallySpec] [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] [Fact ProfileFunctionProperties]
    (hS : P.StandardHypotheses) (hB : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → 0 < Laplacian.laplacian (fun w : ℂ => P.constants.basePotential 0 .horizontalDeck w) w) :
    P.HasInnerThickCharts := by
  obtain ⟨-, n2, -, -, -, n6, n7, n8⟩ := constants_bounds_of_standardHypotheses hS
  have ha : 0 < P.baseModulus := by linarith
  have hA : 0 < P.constants.lengthOffset := by linarith
  obtain ⟨r, C, hF⟩ := exists_radius_jetBoundedOn_logRatioChart hS hB
  have hF : RescaledDiscBounds P r C := hF
  obtain ⟨K, hK⟩ := exists_norm_iteratedFDeriv_expDecayReciprocal_le ha hA 15
  have hC0 : 1 ≤ C + 2 * |Real.log r| := by have := abs_nonneg (Real.log r); linarith [hF.2.2.1]
  obtain ⟨C', hC', hrep⟩ := (Fact.out : HasUniformChartSpec).exists_const_comp_reparam (C + 2 * |Real.log r|) K (by linarith)
  refine ⟨C', by linarith, fun t _ τ₀ hτ x₀ h1 h2 h0 h3 => ?_⟩
  have hx := mem_closedCothBoundRegion h1 h2 h0 h3
  have hc := hrep (expDecayReciprocal P.baseModulus P.constants.lengthOffset) (contDiff_expDecayReciprocal ha hA) (fun j _ hj σ => hK j hj σ) (σ₁ := τ₀) rfl
    (mapsTo_image _ (Icc (τ₀ - 1) (τ₀ + 1))) (hasUniformChart_of_rescaledDiscBounds hS hF hx t hτ)
  exact (Fact.out : HasUniformChartSpec).mono hc (by linarith) le_rfl (by linarith) subset_rfl subset_rfl
    (fun σ _ => by simp [boundaryDataAtScale, expDecayReciprocalInv_expDecayReciprocal ha])

end MonopoleEquations.ThickCothRegionCharts

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing MonopoleEquations.ThickCothRegionCharts

theorem thickTwoThirdsConditionEventually_holds [Fact UniformRescaledDiscBounds] [Fact HasUniformChartSpec] [Fact TraceSecondDerivRules] [Fact SurfaceDegenerationHypotheses.CarriesHolomorphicallySpec] [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties]
    [Fact ProfileFunctionProperties] [Fact EventuallyStandard] [Fact BasePotentialStrictlySubharmonic] : ThickTwoThirdsConditionEventually := by
  have h1 : EventuallyStandard := Fact.out
  have h2 : BasePotentialStrictlySubharmonic := Fact.out
  unfold ThickTwoThirdsConditionEventually EventuallyInChoiceOrder
  unfold EventuallyStandard EventuallyInChoiceOrder at h1
  unfold BasePotentialStrictlySubharmonic at h2
  filter_upwards [h1, h2] with c hc hb tw G Gi ρ ψ sm a b d e
  have hcc : ∀ᶠ P in sequentialChoiceFilter c tw G Gi ρ ψ sm, P.constants = c := by
    rw [eventually_sequentialChoiceFilter_iff]
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => rfl
  filter_upwards [hc tw G Gi ρ ψ sm a b d e, hcc] with P hP hPc
  exact hasInnerThickCharts_of_basePotential_strictSubharmonic hP (by rw [hPc]; exact hb .horizontalDeck)

instance instFactThickTwoThirdsConditionEventually
    [Fact UniformRescaledDiscBounds] [Fact HasUniformChartSpec] [Fact TraceSecondDerivRules] [Fact SurfaceDegenerationHypotheses.CarriesHolomorphicallySpec] [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties]
    [Fact ProfileFunctionProperties] [Fact EventuallyStandard] [Fact BasePotentialStrictlySubharmonic] : Fact ThickTwoThirdsConditionEventually := ⟨thickTwoThirdsConditionEventually_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
