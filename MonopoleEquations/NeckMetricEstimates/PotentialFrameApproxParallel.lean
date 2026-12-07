import MonopoleEquations.NeckMetricEstimates.CoframeComplexSecondDerivCoordChange
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CoframeComplexSecondDeriv
open ContinuousLinearMap

theorem log_volumeDensity_potentialFrame_sub_eq_halfLogDetSub (u : RealFourSpace → ℝ) (x : RealFourSpace) (h : complexSecondDeriv u x ∈ posDefOperators) :
    Real.log ((potentialFrame u).volumeDensity x) - u x = halfLogDetSub (complexSecondDeriv u) u x := by
  have hp := MetricFrameConstruction.det_inverseSqrt_pos h
  have hs := MetricFrameConstruction.sqrt_det_eq_inv_det_inverseSqrt h
  have hd : 0 < (complexSecondDeriv u x).det := by
    have : 0 < √(complexSecondDeriv u x).det := by rw [hs]; exact inv_pos.2 hp
    exact Real.sqrt_pos.1 this
  have hv : (potentialFrame u).volumeDensity x = √(complexSecondDeriv u x).det := by
    rw [hs]; simp only [Frame.volumeDensity, potentialFrame, abs_of_pos hp]
  rw [hv, Real.log_sqrt hd.le, halfLogDetSub]

theorem isInvertible_one : (1 : RealFourSpace →L[ℝ] RealFourSpace).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩

theorem isApproxParallelComplexStructureAt_frameOfMetric {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} {u : RealFourSpace → ℝ} (c : ℝ) (h : IsCoordinatePrimitive θ Φ x)
    (hu : IsSmoothNear u x) (hpos : coframeComplexSecondDeriv θ u x ∈ posDefOperators) :
    (frameOfMetric θ (coframeComplexSecondDeriv θ u)).IsApproxParallelComplexStructureAt (fun y => halfLogDetSub (coframeComplexSecondDeriv θ u) u y + c) 0 x := by
  obtain ⟨ut, h1, h2⟩ := exists_smooth_comp_eq_of_isCoordinatePrimitive h hu
  have hco := (eventually_coframeComplexSecondDeriv_eq_and_isCoordinatePrimitive h h1 h2).1
  have h0 : complexSecondDeriv ut (Φ x) ∈ posDefOperators := hco.self_of_nhds.1 ▸ hpos
  have hP : ∀ᶠ z in 𝓝 (Φ x), ContDiffAt ℝ ∞ ut z ∧ complexSecondDeriv ut z ∈ posDefOperators := by
    have hc : ContinuousAt (complexSecondDeriv ut) (Φ x) := (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear (complexSecondDerivCalculus_holds.isSmoothNear_complexSecondDeriv h1)).continuousAt
    filter_upwards [h1, h1.eventually_nhds, hc.preimage_mem_nhds (inverseSqrtProperties_holds.isOpen_posSymmPart.mem_nhds h0.2)] with z a b d
    exact ⟨a, (complexSecondDerivCalculus_holds.complexSecondDeriv_selfAdjoint_complexLinear b).1, d⟩
  let U' : Set RealFourSpace := {z | ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ ut y ∧ complexSecondDeriv ut y ∈ posDefOperators}
  have hU'o : IsOpen U' := isOpen_setOfPred_eventually_nhds
  have hxU' : Φ x ∈ U' := hP
  have hU'sm : ∀ z ∈ U', IsSmoothNear ut z ∧ complexSecondDeriv ut z ∈ posDefOperators := fun z hz =>
    ⟨Filter.Eventually.mono hz fun y hy => hy.1, (Filter.Eventually.self_of_nhds hz).2⟩
  have hΦc : ContinuousAt Φ x := (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear h.1).continuousAt
  let U : Set RealFourSpace := {y | ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ Φ y' ∧ (fderiv ℝ Φ y').IsInvertible ∧ Φ y' ∈ U'}
  have hUo : IsOpen U := isOpen_setOfPred_eventually_nhds
  have hxU : x ∈ U := by
    show ∀ᶠ y' in 𝓝 x, _
    filter_upwards [eventually_contDiffAt_and_eq_fderiv_of_isCoordinatePrimitive h, hΦc.preimage_mem_nhds (hU'o.mem_nhds hxU')] with y a b
    exact ⟨a.1, a.2.1 ▸ a.2.2, b⟩
  have hUpt : ∀ y ∈ U, ContDiffAt ℝ ∞ Φ y ∧ (fderiv ℝ Φ y).IsInvertible ∧ Φ y ∈ U' :=
    fun y hy => (show ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ Φ y' ∧ (fderiv ℝ Φ y').IsInvertible ∧ Φ y' ∈ U'
      from hy).self_of_nhds
  have hee : frameOfMetric θ (coframeComplexSecondDeriv θ u) =ᶠ[𝓝 x] frameOfMetric (fderiv ℝ Φ) (fun y => complexSecondDeriv ut (Φ y)) := by
    filter_upwards [eventually_contDiffAt_and_eq_fderiv_of_isCoordinatePrimitive h, hco] with y a b
    simp only [frameOfMetric, a.2.1, b.1]
  have hff : (fun y => halfLogDetSub (coframeComplexSecondDeriv θ u) u y + c) =ᶠ[𝓝 x]
      (fun z => Real.log ((potentialFrame ut).volumeDensity z) - ut z + c) ∘ Φ := by
    filter_upwards [hco, h2, hΦc.preimage_mem_nhds (hU'o.mem_nhds hxU')] with y a b d
    have := log_volumeDensity_potentialFrame_sub_eq_halfLogDetSub ut (Φ y) (hU'sm _ d).2
    simp only [Function.comp_apply, halfLogDetSub] at this b ⊢
    rw [a.1, b]
    linarith
  rw [curvatureConditionIsLocal_holds 0 hee hff]
  have hsmU : (frameOfMetric (fderiv ℝ Φ) (fun y => complexSecondDeriv ut (Φ y))).IsSmoothOn U :=
    frameOfMetricCalculus_holds.frameOfMetric_isSmoothOn hUo (fun y hy => (SecondDerivComplexStructure.contDiffAt_fderiv (hUpt y hy).1).contDiffWithinAt)
      (fun y hy => ((SecondDerivComplexStructure.contDiffAt_of_isSmoothNear (complexSecondDerivCalculus_holds.isSmoothNear_complexSecondDeriv (hU'sm _ (hUpt y hy).2.2).1)).comp y
        (hUpt y hy).1).contDiffWithinAt)
      (fun y hy => ⟨(hUpt y hy).2.1, (hU'sm _ (hUpt y hy).2.2).2⟩)
  have hsmU' : (potentialFrame ut).IsSmoothOn U' := by
    rw [frameOfMetricCalculus_holds.potentialFrame_eq_frameOfMetric]
    exact frameOfMetricCalculus_holds.frameOfMetric_isSmoothOn hU'o contDiffOn_const
      (fun z hz => (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear (complexSecondDerivCalculus_holds.isSmoothNear_complexSecondDeriv (hU'sm z hz).1)).contDiffWithinAt)
      (fun z hz => ⟨isInvertible_one, (hU'sm z hz).2⟩)
  have hIso : (frameOfMetric (fderiv ℝ Φ) (fun y => complexSecondDeriv ut (Φ y))).IsLocalIsometry U (potentialFrame ut) U' Φ (fun _ => 1) :=
    { source_smoothOn := hsmU
      target_smoothOn := hsmU'
      contDiffOn := fun y hy => (hUpt y hy).1.contDiffWithinAt
      mapsTo := fun y hy => (hUpt y hy).2.2
      norm_frameChange_apply := fun _ _ v => by simp
      fderiv_comp_frame_eq := fun y hy => by
        refine ContinuousLinearMap.ext fun v => ?_
        simp only [frameOfMetric, potentialFrame, comp_apply, IsInvertible.self_apply_inverse (hUpt y hy).2.1]
        rfl }
  have hf0 : ContDiffOn ℝ ∞ (fun z => Real.log ((potentialFrame ut).volumeDensity z) - ut z + c) U' := by
    intro z hz
    have hS := hU'sm z hz
    have hA : ContDiffAt ℝ ∞ (complexSecondDeriv ut) z := SecondDerivComplexStructure.contDiffAt_of_isSmoothNear (complexSecondDerivCalculus_holds.isSmoothNear_complexSecondDeriv hS.1)
    have hB : ContDiffAt ℝ ∞ inverseSqrt (complexSecondDeriv ut z) := SecondDerivComplexStructure.contDiffAt_of_isSmoothNear (InvertibleOperatorSmoothness.isSmoothNear_inverseSqrt hS.2.2)
    have hdet : (inverseSqrt (complexSecondDeriv ut z)).det ≠ 0 := (inverseSqrtProperties_holds.isInvertible_invSqrt_of_mem _ hS.2).2.1.ne'
    have hC := SecondDerivComplexStructure.contDiffAt_of_isSmoothNear (InvertibleOperatorSmoothness.isSmoothNear_log_inv_abs_det hdet)
    have h3 : ContDiffAt ℝ ∞ ((fun A : RealFourSpace →L[ℝ] RealFourSpace => Real.log (|A.det|⁻¹)) ∘ inverseSqrt ∘ complexSecondDeriv ut) z :=
      hC.comp z (hB.comp z hA)
    have : ContDiffAt ℝ ∞ (fun z => Real.log ((potentialFrame ut).volumeDensity z)) z := h3
    exact ((this.sub (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hS.1)).add contDiffAt_const).contDiffWithinAt
  obtain ⟨-, -, hL⟩ := curvatureQuantitiesIsometryInvariant_holds hIso hf0 x hxU
  obtain ⟨k1, k2, k3⟩ := hL (Filter.Eventually.of_forall fun _ => orthogonalComplexStructureFacts_holds.isOrientedOrthogonalNormalizingIf_one True)
  have hKV := potentialFrameParallelComplexStructure_holds ut (Φ x) c h1 h0
  unfold Frame.IsApproxParallelComplexStructureAt at hKV ⊢
  rw [k1, k2, k3]; exact hKV

end CoframeComplexSecondDeriv
end MonopoleEquations
