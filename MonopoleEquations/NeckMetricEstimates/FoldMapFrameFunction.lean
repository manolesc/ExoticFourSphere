import MonopoleEquations.NeckMetricEstimates.FoldMapInvariance
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldReflection
open MonopoleEquations.BubbleGluing

variable {K : BubblingData}

theorem complexSecondDeriv_zero (x : RealFourSpace) : complexSecondDeriv (fun _ : RealFourSpace => (0 : ℝ)) x = 0 := by
  have h := complexSecondDerivCalculus_holds.complexSecondDeriv_const_add_linear 0 0 x
  have e : (fun y : RealFourSpace => (0 : ℝ) + (0 : RealFourSpace →L[ℝ] ℝ) y) = fun _ => 0 := by funext y; simp
  rwa [e] at h

theorem complexSecondDerivMatrix_foldMap_inner_and_det_eq [Fact StandingHypothesesConsequences] [Fact ProfileJetBounds] [Fact CoframeSpec] [Fact CoframeComplexSecondDerivCalculus] {D : ℝ × ℝ → ℂ} {CB p σ : ℝ}
    {r : ℂ → ℂ} {a : ℂ} (hH : K.StandingHypotheses D CB) (hd : K.baseData.deformationTime ≤ σ) {y : RealFourSpace}
    (hev : ∀ᶠ w in 𝓝 y, IsFoldZonePoint K p σ r a w) (hz : K.interpolationWeight p y ≠ 0) (hfo : IsSmoothNear (K.foldMap p r) y) :
    (∀ v w, ⟪K.complexSecondDerivMatrix p σ (K.foldMap p r y) (negConjProdCLM v), negConjProdCLM w⟫ = ⟪K.complexSecondDerivMatrix p σ y v, w⟫) ∧
      (K.complexSecondDerivMatrix p σ y).det = (K.complexSecondDerivMatrix p σ (K.foldMap p r y)).det := by
  have hN := hH.1
  have hB : BaseGeometry K.constants K.gluing D K.baseData CB := hH.2.2.2.2.2.2.2
  have hg := hev.self_of_nhds
  have F := foldZonePointProperties_of_isFoldZonePoint hH hd hg
  have hP := isCoordinatePrimitive_foldPrimitive hN hB hd F.isRegularPoint hg.mem_gluingRegion.1
  have hP' := isCoordinatePrimitive_foldPrimitive hN hB hd F.isRegularPoint_foldMap hg.foldMap_mem_gluingRegion.1
  have huf : IsSmoothNear (K.potential p σ) (K.foldMap p r y) := ((Fact.out : CoframeSpec) K p σ _ hN F.isRegularPoint_foldMap).2.2.2.1
  set T : RealFourSpace → RealFourSpace := fun v => negConjProdCLM v + complexPairToRealFourSpace (-(K.widthAt p y : ℂ), a) with hT
  have hTd : ∀ v, HasFDerivAt T negConjProdCLM v := fun v => negConjProdCLM.hasFDerivAt.add_const _
  have hTs : IsSmoothNear T (foldPrimitive K σ y) :=
    Filter.Eventually.of_forall fun v => (negConjProdCLM.contDiff.add contDiff_const).contDiffAt
  have hcomm : ∀ᶠ w in 𝓝 y, foldPrimitive K σ (K.foldMap p r w) = T (foldPrimitive K σ w) := by
    filter_upwards [hev, eventually_widthAt_eq_of_interpolationWeight_ne_zero hH hd hev hz] with w hw hM
    have F' := foldZonePointProperties_of_isFoldZonePoint hH hd hw
    simp only [foldPrimitive, hT, foldPrimitiveFirstCoord_foldMap F'.depth_reflection_eq, foldPrimitiveSecondCoord_foldMap hw.coord_reflection_eq, negConjProdCLM_complexPairToRealFourSpace, ← complexPairToRealFourSpace_add, hM, Prod.mk_add_mk, sub_eq_add_neg]
  have h := (Fact.out : CoframeComplexSecondDerivCalculus).holomorphic_coord_change (θ := K.coframe σ) (θ' := K.coframe σ) (u := K.potential p σ) (u' := K.potential p σ)
    (r := fun _ => 0) hP hP' hfo huf hTs
    (Filter.Eventually.of_forall fun v => by rw [(hTd v).fderiv]; exact normalizesComplexStructure_negConjProdCLM)
    (by rw [(hTd _).fderiv]; exact isInvertible_negConjProdCLM) hcomm (Filter.Eventually.of_forall fun _ => contDiffAt_const)
    (complexSecondDeriv_zero _) (eventually_potential_foldMap_eq hH hd hev)
  rw [(hTd _).fderiv, det_negConjProdCLM_sq, mul_one] at h
  exact ⟨h.2.2.1, h.2.2.2⟩

theorem carriesFrameFunctionAtPoint_foldMap [Fact StandingHypothesesConsequences] [Fact ProfileJetBounds] [Fact CoframeSpec] [Fact CoframeComplexSecondDerivCalculus] {D : ℝ × ℝ → ℂ} {CB c p σ : ℝ}
    {r : ℂ → ℂ} {a : ℂ} (hH : K.StandingHypotheses D CB) (hL : K.UniformlyPositive c) (hd : K.baseData.deformationTime ≤ σ) {y : RealFourSpace}
    (hev : ∀ᶠ w in 𝓝 y, IsFoldZonePoint K p σ r a w) :
    IsSmoothNear (K.foldMap p r) y ∧ CarriesFrameFunctionAtPoint (K.frame p σ) (K.frame p σ) (K.logVolumeRatio p σ) (K.logVolumeRatio p σ) (K.foldMap p r) (-1) y := by
  have hN := hH.1
  have hB : BaseGeometry K.constants K.gluing D K.baseData CB := hH.2.2.2.2.2.2.2
  have hg := hev.self_of_nhds
  have F := foldZonePointProperties_of_isFoldZonePoint hH hd hg
  have hbz : IsSmoothNear K.baseData.depth (secondComplexCoord y) := by rw [secondComplexCoord_apply]; exact F.isRegularPoint.2.1
  have hbz' : IsSmoothNear K.baseData.depth (secondComplexCoord (K.foldMap p r y)) := by rw [secondComplexCoord_apply]; exact F.isRegularPoint_foldMap.2.1
  have hZz : IsSmoothNear (K.baseData.baseData σ).coord (secondComplexCoord y) := by rw [secondComplexCoord_apply]; exact F.isRegularPoint.1.1
  have hZz' : IsSmoothNear (K.baseData.baseData σ).coord (secondComplexCoord (K.foldMap p r y)) := by rw [secondComplexCoord_apply]; exact F.isRegularPoint_foldMap.1.1
  have hMy := isSmoothNear_widthAt_of_isRegularPoint hN F.isRegularPoint
  have hMf := isSmoothNear_widthAt_of_isRegularPoint hN F.isRegularPoint_foldMap
  have hby := isSmoothNear_baseDepth hbz
  have hbf := isSmoothNear_baseDepth hbz'
  have hfo : IsSmoothNear (K.foldMap p r) y := isSmoothNear_foldMap hMy hby (by rw [secondComplexCoord_apply]; exact hg.isSmoothNear_reflection)
  have hE := widthShiftedCoframe_eq_ofComplexCoords_fderiv hB hd p hg.mem_gluingRegion.1 hbz (differentiableAt_of_isSmoothNear hZz)
  have hE' := widthShiftedCoframe_eq_ofComplexCoords_fderiv hB hd p hg.foldMap_mem_gluingRegion.1 hbz' (differentiableAt_of_isSmoothNear hZz')
  have hmu := widthCutoff_foldMap F.depth_reflection_eq F.widthAt_pos.ne'
  have hEE := coframe_comp_fderiv_fold_eq_negConjProdCLM_comp (differentiableAt_of_isSmoothNear (isSmoothNear_foldPrimitiveFirstCoord hbz')) (differentiableAt_of_isSmoothNear hMf) (differentiableAt_of_isSmoothNear (isSmoothNear_foldPrimitiveSecondCoord hZz')) (differentiableAt_of_isSmoothNear hfo)
    (differentiableAt_of_isSmoothNear (isSmoothNear_foldPrimitiveFirstCoord hbz)) (differentiableAt_of_isSmoothNear hMy) (differentiableAt_of_isSmoothNear (isSmoothNear_foldPrimitiveSecondCoord hZz)) (foldPrimitiveFirstCoord_comp_foldMap_eventuallyEq hH hd hev) (widthAt_comp_foldMap_eventuallyEq hH hd hev)
    (foldPrimitiveSecondCoord_comp_foldMap_eventuallyEq hH hd hev) hmu hE hE'
  have hEi := ((Fact.out : CoframeSpec) K p σ y hN F.isRegularPoint).2.1
  have hEi' := ((Fact.out : CoframeSpec) K p σ _ hN F.isRegularPoint_foldMap).2.1
  have hHN : ∀ v w, ⟪K.neckMetricMatrix p σ (K.foldMap p r y) (negConjProdCLM v), negConjProdCLM w⟫ = ⟪K.neckMetricMatrix p σ y v, w⟫ := by
    intro v w
    simp only [BubblingData.neckMetricMatrix]
    rw [widthAt_foldMap F.depth_reflection_eq, baseDepth_foldMap, F.depth_reflection_eq]
    exact inner_complexSymmProduct_fold_invariant (differentiableAt_of_isSmoothNear hMf) (differentiableAt_of_isSmoothNear (isSmoothNear_shiftedHeight hbf)) (differentiableAt_of_isSmoothNear hbf) (differentiableAt_of_isSmoothNear hfo) (differentiableAt_of_isSmoothNear hMy)
      (differentiableAt_of_isSmoothNear (isSmoothNear_shiftedHeight hby)) (widthAt_comp_foldMap_eventuallyEq hH hd hev) (shiftedHeight_comp_foldMap_eventuallyEq hH hd hev) (baseDepth_comp_foldMap_eventuallyEq hH hd hev) hmu hEi hEi' hEE _ _ v w
  have hze : K.interpolationWeight p (K.foldMap p r y) = K.interpolationWeight p y := interpolationWeight_foldMap F.depth_reflection_eq
  have hHm : ∀ v w, ⟪K.blendedMetricMatrix p σ (K.foldMap p r y) (negConjProdCLM v), negConjProdCLM w⟫ = ⟪K.blendedMetricMatrix p σ y v, w⟫ := by
    intro v w
    simp only [BubblingData.blendedMetricMatrix, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left,
      real_inner_smul_left, hze, hHN]
    by_cases h0 : K.interpolationWeight p y = 0
    · simp [h0]
    · rw [(complexSecondDerivMatrix_foldMap_inner_and_det_eq hH hd hev h0 hfo).1]
  have hLy := (hL.2 p σ y hg.mem_gluingRegion).2
  have hLf := (hL.2 p σ _ hg.foldMap_mem_gluingRegion).2
  have hlink := frameOfMetricCalculus_holds.isOrientedOrthogonal_frameChangeDerivative (θ := K.widthShiftedCoframe p σ) (H := K.blendedMetricMatrix p σ) (θ' := K.widthShiftedCoframe p σ) (H' := K.blendedMetricMatrix p σ)
    negConjProdCLM True hEi hEi' hLy.1.1 hLf.1.1 hEE hHm det_negConjProdCLM_pos (fun _ => ⟨normalizesComplexStructure_negConjProdCLM, hLy.1, hLf.1⟩)
  have hsg := (frameChangeSignEqCoframeSign_holds negConjProdCLM hEi hEi' hLy.1 hLf.1 hEE hHm).2 negConjProdCLM_complexStructure
  refine ⟨hfo, hlink, hsg, ?_⟩
  simp only [BubblingData.logVolumeRatio, halfLogDetSub, hze]
  by_cases h0 : K.interpolationWeight p y = 0
  · simp [h0]
  · rw [(complexSecondDerivMatrix_foldMap_inner_and_det_eq hH hd hev h0 hfo).2, potential_foldMap F.depth_reflection_eq hN σ F.logDensity_reflection_eq F.two_mul_kappa_mul_depth_le_height F.two_mul_kappa_mul_depth_le_oppositeHeight F.widthAt_pos F.baseDepth_nonneg]

end MonopoleEquations.FoldReflection
