import MonopoleEquations.QuasiCharts.FarRegionHolomorphicCoordinate
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
namespace LogCosPotential

theorem volumeDensity_evenCoordsToComplex_of_one_lt_norm (hZ : IsRadialChange) (hM : IsModelMetric) {x : RealFourSpace} (hx : 1 < ‖evenCoordsToComplex x‖) :
    volumeDensity (evenCoordsToComplex x) = Real.cosh (x 0) * Real.cosh (x 2) := by
  have h4 : (1 : ℝ) / 4 < ‖evenCoordsToComplex x‖ := by linarith
  have hz : modelCoordinate (evenCoordsToComplex x) = evenCoordsToComplex x := hZ.eq_self_of_le_norm _ h4.le
  have hd : fderiv ℝ modelCoordinate (evenCoordsToComplex x) = ContinuousLinearMap.id ℝ ℂ := by
    rw [(modelCoordinate_eventuallyEq_id hZ h4).fderiv_eq, fderiv_id]
  obtain ⟨h1, h2, h3⟩ := hM.eq_of_one_le_norm (evenCoordsToComplex x) hx.le
  have hdet : (ContinuousLinearMap.id ℝ ℂ).det = 1 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
  simp only [volumeDensity, hz, hd, h1, h2, h3, hdet]
  simp [evenCoordsToComplex]

theorem potentialFrame_logCosPotential_isInvertible (hL : OrthogonalComplexStructureFacts) (hLev : ComplexSecondDerivCalculus) (hI : InverseSqrtProperties) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε)
    {w : RealFourSpace} (hw : w ∈ potentialDomain l ε) : (potentialFrame (logCosPotential l ε) w).IsInvertible :=
  (hI.isInvertible_invSqrt_of_mem _ (complexSecondDeriv_logCosPotential_mem_posDef hL hLev hI hl hε hw).1).1

theorem complexStructureSign_id (hL : OrthogonalComplexStructureFacts) : complexStructureSign (ContinuousLinearMap.id ℝ RealFourSpace) = 1 := by
  simp only [complexStructureSign, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hL.norm_complexStructure]
  simp

theorem frameChange_holomorphicCoord_eq_id (hZ : IsRadialChange) (hM : IsModelMetric) (hFA : AdaptedChartFrameProperties) (hL : OrthogonalComplexStructureFacts) (hLev : ComplexSecondDerivCalculus) (hI : InverseSqrtProperties)
    (k : ℤ) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {c : RealFourSpace → ℝ} {y : RealFourSpace} (hy : 1 < ‖evenCoordsToComplex y‖)
    (hc : HasFDerivAt c ((2 * k / 3 : ℝ) • argOneForm y) y) :
    TubeModelGeometry.frameChange (adaptedFrame k l ε) (potentialFrame (logCosPotential l ε)) (holomorphicCoord l ε c) y = ContinuousLinearMap.id ℝ RealFourSpace := by
  simp only [TubeModelGeometry.frameChange, Frame.coframe]
  rw [fderiv_holomorphicCoord_comp_adaptedFrame hZ hM hFA hL hLev hI k hl hε hy hc]
  exact (potentialFrame_logCosPotential_isInvertible hL hLev hI hl hε (holomorphicCoord_mem_potentialDomain hl hε c y)).inverse_comp_self

theorem carriesFrameFunctionAt_holomorphicCoord_of_fderiv_eq (hZ : IsRadialChange) (hM : IsModelMetric) (hFA : AdaptedChartFrameProperties) (hL : OrthogonalComplexStructureFacts) (hLev : ComplexSecondDerivCalculus) (hI : InverseSqrtProperties)
    (k : ℤ) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {c : RealFourSpace → ℝ} {x : RealFourSpace} (hx : 1 < ‖evenCoordsToComplex x‖)
    (hc : IsSmoothNear c x) (hd : ∀ᶠ y in 𝓝 x, fderiv ℝ c y = (2 * k / 3 : ℝ) • argOneForm y) :
    CarriesFrameFunctionAt (adaptedFrame k l ε) (potentialFrame (logCosPotential l ε)) 0 (potentialLogVolume (logCosPotential l ε)) (holomorphicCoord l ε c) 1 x := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hc] with y hy
    exact contDiffAt_holomorphicCoord hy
  · filter_upwards [hc.eventually_nhds, hd, eventually_lt_norm_evenCoordsToComplex hM hx] with y hcy hdy hfy
    have hdiff : DifferentiableAt ℝ c y := hcy.self_of_nhds.differentiableAt (by simp)
    have hf : HasFDerivAt c ((2 * k / 3 : ℝ) • argOneForm y) y := hdy ▸ hdiff.hasFDerivAt
    have h1 := frameChange_holomorphicCoord_eq_id hZ hM hFA hL hLev hI k hl hε hfy hf
    refine ⟨?_, ?_, ?_⟩
    · show IsOrientedOrthogonalNormalizingIf (TubeModelGeometry.frameChange (adaptedFrame k l ε) (potentialFrame (logCosPotential l ε)) (holomorphicCoord l ε c) y) True
      rw [h1]; exact hL.isOrientedOrthogonalNormalizingIf_one True
    · show complexStructureSign (TubeModelGeometry.frameChange (adaptedFrame k l ε) (potentialFrame (logCosPotential l ε)) (holomorphicCoord l ε c) y) = 1
      rw [h1]; exact complexStructureSign_id hL
    · exact (potentialLogVolume_logCosPotential hL hLev hI hl hε (holomorphicCoord_mem_potentialDomain hl hε c y)).symm

theorem potentialFrame_logCosPotential_isSmoothOn (hL : OrthogonalComplexStructureFacts) (hLev : ComplexSecondDerivCalculus) (hI : InverseSqrtProperties) (hF : FrameOfMetricCalculus) {l ε : ℝ}
    (hl : 0 < l) (hε : 0 < ε) : (potentialFrame (logCosPotential l ε)).IsSmoothOn (potentialDomain l ε) := by
  rw [hF.potentialFrame_eq_frameOfMetric]
  refine hF.frameOfMetric_isSmoothOn (isOpen_potentialDomain l ε) contDiffOn_const ?_ ?_
  · intro w hw
    exact (hLev.isSmoothNear_complexSecondDeriv (isSmoothNear_logCosPotential hl hε hw)).self_of_nhds.contDiffWithinAt
  · intro w hw
    exact ⟨⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩, (complexSecondDeriv_logCosPotential_mem_posDef hL hLev hI hl hε hw).1⟩

theorem adaptedFrame_isApproxParallelComplexStructureAt (hZ : IsRadialChange) (hM : IsModelMetric) (hA : ArgumentFormProperties) (hFA : AdaptedChartFrameProperties) (hL : OrthogonalComplexStructureFacts) (hLev : ComplexSecondDerivCalculus)
    (hI : InverseSqrtProperties) (hF : FrameOfMetricCalculus) (hKP : PotentialFrameParallelComplexStructure) (hKI : CurvatureQuantitiesIsometryInvariant) (hKL : CurvatureConditionIsLocal)
    (k : ℤ) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {x : RealFourSpace} (hx : 1 < ‖evenCoordsToComplex x‖) : (adaptedFrame k l ε).IsApproxParallelComplexStructureAt 0 0 x := by
  set z₀ := evenCoordsToComplex x with hz₀
  set g : RealFourSpace → ℝ := fun y => Complex.arg (evenCoordsToComplex y / z₀) - cutoffArgSubStep (evenCoordsToComplex y) with hg
  set c : RealFourSpace → ℝ := fun y => (2 * k / 3 : ℝ) * g y with hcdef
  set U : Set RealFourSpace := {y | evenCoordsToComplex y / z₀ ∈ Complex.slitPlane ∧ 1 < ‖evenCoordsToComplex y‖} with hU
  have hpc := continuous_evenCoordsToComplex hM
  have hUo : IsOpen U := (Complex.isOpen_slitPlane.preimage (hpc.div_const _)).inter
    (isOpen_lt continuous_const (continuous_norm.comp hpc))
  have hz0 : z₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; linarith
  have hxU : x ∈ U := ⟨by rw [← hz₀, div_self hz0]; exact Complex.one_mem_slitPlane, hx⟩
  have hcU : ∀ y ∈ U, ContDiffAt ℝ ∞ c y ∧ HasFDerivAt c ((2 * k / 3 : ℝ) • argOneForm y) y := by
    intro y hy
    obtain ⟨h1, h2⟩ := hA.fderiv_arg_sub_correction_eq_form z₀ y hy.1
    have hgc : ContDiffAt ℝ ∞ g y := h1.self_of_nhds
    have hgd : DifferentiableAt ℝ g y := hgc.differentiableAt (by simp)
    refine ⟨contDiffAt_const.mul hgc, ?_⟩
    have := hgd.hasFDerivAt.const_mul (2 * k / 3 : ℝ)
    rw [show fderiv ℝ g y = argOneForm y from h2] at this
    exact this
  have hUA : U ⊆ adaptedDomain := fun y hy h0 => by
    have : ‖evenCoordsToComplex y‖ = 0 := by rw [show evenCoordsToComplex y = 0 from h0, norm_zero]
    linarith [hy.2]
  have hsA := ((hFA k).2.2.2.2.2 l ε hl hε).1
  have hIso : (adaptedFrame k l ε).IsLocalIsometry U (potentialFrame (logCosPotential l ε)) (potentialDomain l ε) (holomorphicCoord l ε c) (fun _ => ContinuousLinearMap.id ℝ RealFourSpace) :=
    { source_smoothOn := ⟨hUo, hsA.contDiffOn.mono hUA, fun y hy => hsA.isInvertible y (hUA hy)⟩
      target_smoothOn := potentialFrame_logCosPotential_isSmoothOn hL hLev hI hF hl hε
      contDiffOn := fun y hy => (contDiffAt_holomorphicCoord (hcU y hy).1).contDiffWithinAt
      mapsTo := fun y _ => holomorphicCoord_mem_potentialDomain hl hε c y
      norm_frameChange_apply := fun _ _ _ => rfl
      fderiv_comp_frame_eq := fun y hy => by
        rw [ContinuousLinearMap.comp_id]
        exact fderiv_holomorphicCoord_comp_adaptedFrame hZ hM hFA hL hLev hI k hl hε hy.2 (hcU y hy).2 }
  obtain ⟨-, -, hK⟩ := hKI hIso (contDiffOn_const (c := (0 : ℝ))) x hxU
  obtain ⟨h1, h2, h3⟩ := hK (Eventually.of_forall fun _ => hL.isOrientedOrthogonalNormalizingIf_one True)
  have hw := holomorphicCoord_mem_potentialDomain hl hε c x
  have hP := hKP (logCosPotential l ε) (holomorphicCoord l ε c x) 0 (isSmoothNear_logCosPotential hl hε hw) (complexSecondDeriv_logCosPotential_mem_posDef hL hLev hI hl hε hw).1
  have hloc : (fun y => Real.log ((potentialFrame (logCosPotential l ε)).volumeDensity y) - logCosPotential l ε y + 0) =ᶠ[𝓝 (holomorphicCoord l ε c x)] 0 := by
    filter_upwards [(isOpen_potentialDomain l ε).mem_nhds hw] with y hy
    have := potentialLogVolume_logCosPotential hL hLev hI hl hε hy
    simp only [potentialLogVolume] at this
    simp [this]
  have hP' := (hKL 0 (EventuallyEq.refl _ _) hloc).1 hP
  have e0 : ((fun _ => (0 : ℝ)) ∘ holomorphicCoord l ε c) = 0 := rfl
  simp only [Frame.IsApproxParallelComplexStructureAt] at hP' ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; exact hP'.1
  · have := h2; rw [e0] at this; rw [this]; exact hP'.2.1
  · have := h3; rw [e0] at this; rw [this]; exact hP'.2.2

theorem carriesFrameFunctionAt_of_three_lt_norm (hZ : IsRadialChange) (hM : IsModelMetric) (hA : ArgumentFormProperties) (hFA : AdaptedChartFrameProperties) (hL : OrthogonalComplexStructureFacts) (hLev : ComplexSecondDerivCalculus)
    (hI : InverseSqrtProperties) (k : ℤ) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {x : RealFourSpace} (hx : 3 < ‖evenCoordsToComplex x‖) :
    (0 < x 2 → CarriesFrameFunctionAt (adaptedFrame k l ε) (potentialFrame (logCosPotential l ε)) 0 (potentialLogVolume (logCosPotential l ε))
        (holomorphicCoord l ε fun y => 2 * k / 3 * argStep (y 0)) 1 x) ∧
      (x 2 < 0 → CarriesFrameFunctionAt (adaptedFrame k l ε) (potentialFrame (logCosPotential l ε)) 0 (potentialLogVolume (logCosPotential l ε))
        (holomorphicCoord l ε fun y => -(2 * k / 3 * argStep (y 0))) 1 x) ∧
      (1 < |x 0| → CarriesFrameFunctionAt (adaptedFrame k l ε) (potentialFrame (logCosPotential l ε)) 0 (potentialLogVolume (logCosPotential l ε)) (holomorphicCoord l ε 0) 1 x) := by
  have hx1 : 1 < ‖evenCoordsToComplex x‖ := by linarith
  have hS : ContDiff ℝ ∞ (fun y : RealFourSpace => argStep (y 0)) :=
    hA.contDiff.2.comp (contDiff_piLp_apply (p := 2) (i := 0))
  have hSd : ∀ y : RealFourSpace, DifferentiableAt ℝ (fun y : RealFourSpace => argStep (y 0)) y :=
    fun y => hS.differentiable (by simp) y
  have ev3 := eventually_lt_norm_evenCoordsToComplex hM hx
  refine ⟨fun h2 => ?_, fun h2 => ?_, fun h0 => ?_⟩
  · refine carriesFrameFunctionAt_holomorphicCoord_of_fderiv_eq hZ hM hFA hL hLev hI k hl hε hx1
      (Eventually.of_forall fun y => contDiffAt_const.mul (hS.contDiffAt)) ?_
    have ev2 : ∀ᶠ y in 𝓝 x, 0 < y 2 :=
      ((piLpProj ℝ (2 : Fin 4)).continuous.tendsto x).eventually (lt_mem_nhds h2)
    filter_upwards [ev3, ev2] with y hy3 hy2
    rw [fderiv_const_mul (hSd y), (hA.form_eq_fderiv_step_of_three_lt_norm y hy3).1 hy2]
  · refine carriesFrameFunctionAt_holomorphicCoord_of_fderiv_eq hZ hM hFA hL hLev hI k hl hε hx1
      (Eventually.of_forall fun y => (contDiffAt_const.mul (hS.contDiffAt)).neg) ?_
    have ev2 : ∀ᶠ y in 𝓝 x, y 2 < 0 :=
      ((piLpProj ℝ (2 : Fin 4)).continuous.tendsto x).eventually (gt_mem_nhds h2)
    filter_upwards [ev3, ev2] with y hy3 hy2
    rw [show (fun y : RealFourSpace => -(2 * k / 3 * argStep (y 0))) = -(fun y : RealFourSpace => 2 * k / 3 * argStep (y 0)) from rfl,
      fderiv_neg, fderiv_const_mul (hSd y), (hA.form_eq_fderiv_step_of_three_lt_norm y hy3).2.1 hy2, smul_neg]
  · refine carriesFrameFunctionAt_holomorphicCoord_of_fderiv_eq hZ hM hFA hL hLev hI k hl hε hx1 (Eventually.of_forall fun y => contDiffAt_const) ?_
    have ev0 : ∀ᶠ y in 𝓝 x, 1 < |y 0| :=
      (((piLpProj ℝ (0 : Fin 4)).continuous.abs).tendsto x).eventually (lt_mem_nhds h0)
    filter_upwards [ev3, ev0] with y hy3 hy0
    rw [(hA.form_eq_fderiv_step_of_three_lt_norm y hy3).2.2 hy0, smul_zero]
    exact fderiv_const_apply 0

end LogCosPotential

open LogCosPotential in
theorem farZonePotentialFrame_holds [Fact IsRadialChange] [Fact IsModelMetric] [Fact ArgumentFormProperties] [Fact AdaptedChartFrameProperties] [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus]
    [Fact InverseSqrtProperties] [Fact FrameOfMetricCalculus] [Fact PotentialFrameParallelComplexStructure] [Fact CurvatureQuantitiesIsometryInvariant] [Fact CurvatureConditionIsLocal] : FarZonePotentialFrame := by
  have hZ : IsRadialChange := Fact.out
  have hM : IsModelMetric := Fact.out
  have hA : ArgumentFormProperties := Fact.out
  have hFA : AdaptedChartFrameProperties := Fact.out
  have hL : OrthogonalComplexStructureFacts := Fact.out
  have hLev : ComplexSecondDerivCalculus := Fact.out
  have hI : InverseSqrtProperties := Fact.out
  intro k l ε hl hε
  refine ⟨⟨isOpen_potentialDomain l ε, contDiffOn_logCosPotential hl hε, fun w hw => ⟨complexSecondDeriv_logCosPotential_mem_posDef hL hLev hI hl hε hw,
    potentialLogVolume_logCosPotential hL hLev hI hl hε hw, potentialFrame_logCosPotential_apply hL hLev hI hl hε hw⟩⟩, fun c x => holomorphicCoord_mem_potentialDomain hl hε c x, ?_⟩
  intro x hx
  refine ⟨volumeDensity_evenCoordsToComplex_of_one_lt_norm hZ hM hx, ?_, fun c hc hd => carriesFrameFunctionAt_holomorphicCoord_of_fderiv_eq hZ hM hFA hL hLev hI k hl hε hx hc hd, ?_⟩
  · exact adaptedFrame_isApproxParallelComplexStructureAt hZ hM hA hFA hL hLev hI Fact.out Fact.out (@Fact.out CurvatureQuantitiesIsometryInvariant _) (@Fact.out CurvatureConditionIsLocal _) k hl hε hx
  · exact carriesFrameFunctionAt_of_three_lt_norm hZ hM hA hFA hL hLev hI k hl hε

instance instFactFarRegionBounds
    [Fact IsRadialChange] [Fact IsModelMetric] [Fact ArgumentFormProperties] [Fact AdaptedChartFrameProperties] [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus]
    [Fact InverseSqrtProperties] [Fact FrameOfMetricCalculus] [Fact PotentialFrameParallelComplexStructure] [Fact CurvatureQuantitiesIsometryInvariant] [Fact CurvatureConditionIsLocal] : Fact FarZonePotentialFrame := ⟨farZonePotentialFrame_holds⟩

end TubeModelGeometry
end MonopoleEquations
