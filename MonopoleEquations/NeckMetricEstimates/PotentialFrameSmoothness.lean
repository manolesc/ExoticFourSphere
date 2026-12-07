import MonopoleEquations.NeckMetricEstimates.SheetRegionOpen
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.PotentialFrameSmoothness
open BubbleGluing

theorem isSmoothNear_and_carries_potentialFrame [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] (K : BubblingData) (p c : ℝ) (x : RealFourSpace) (hN : K.NumericalHypotheses) (hPt : K.IsRegularPoint p 0 x)
    (hLow : K.IsUniformlyPositive p 0 x c) (hze : K.interpolationWeight p x = 1) {Φ₀ T φ : RealFourSpace → RealFourSpace} {u' r : RealFourSpace → ℝ}
    (hP : IsCoordinatePrimitive (K.coframe 0) Φ₀ x) (hT : IsSmoothNear T (Φ₀ x)) (hJ : ∀ᶠ y in 𝓝 (Φ₀ x), NormalizesComplexStructure (fderiv ℝ T y))
    (hTi : (fderiv ℝ T (Φ₀ x)).IsInvertible) (hφ : φ =ᶠ[𝓝 x] T ∘ Φ₀) (hu' : IsSmoothNear u' (φ x))
    (hr : IsSmoothNear r (Φ₀ x)) (hr0 : complexSecondDeriv r (Φ₀ x) = 0)
    (hu : ∀ᶠ y in 𝓝 x, K.potential p 0 y = u' (φ y) + r (Φ₀ y))
    (hdet : Real.log (fderiv ℝ T (Φ₀ x)).det = r (Φ₀ x)) (sg : ℝ)
    (hsg : (sg = 1 ∧ ∀ v, fderiv ℝ T (Φ₀ x) (complexStructure v) = complexStructure (fderiv ℝ T (Φ₀ x) v)) ∨
      (sg = -1 ∧ ∀ v, fderiv ℝ T (Φ₀ x) (complexStructure v) = -complexStructure (fderiv ℝ T (Φ₀ x) v))) :
    IsSmoothNear φ x ∧ CarriesFrameFunctionAtPoint (K.frame p 0) (potentialFrame u') (K.logVolumeRatio p 0) (potentialLogVolume u') φ sg x := by
  have LC : CoframeComplexSecondDerivCalculus := Fact.out
  have TA := (Fact.out : CoframeSpec) K p 0 x hN hPt
  have hsφ : IsSmoothNear φ x := isSmoothNear_of_eventuallyEq (isSmoothNear_comp hT hP.1) hφ.symm
  have hP' : IsCoordinatePrimitive (fun _ => (1 : RealFourSpace →L[ℝ] RealFourSpace)) id (φ x) :=
    ⟨isSmoothNear_of_contDiff contDiff_id _, Eventually.of_forall fun _ => fderiv_id.symm,
      ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩
  have hφ' : ∀ᶠ y in 𝓝 x, id (φ y) = T (Φ₀ y) := hφ.mono fun y hy => hy
  obtain ⟨hA1, hA2, hA3, hA4⟩ := LC.holomorphic_coord_change (θ := K.coframe 0) (θ' := fun _ => 1) (u := K.potential p 0) hP hP' hsφ hu' hT hJ
    hTi hφ' hr hr0 hu
  rw [LC.coframeComplexSecondDeriv_one] at hA3 hA4
  set A := fderiv ℝ T (Φ₀ x) with hAdef
  obtain ⟨hHm, -, hor⟩ := hLow
  have hfirst : K.complexSecondDerivMatrix p 0 x ∈ posDefComplexLinearOperators ∧ K.widthShiftedCoframe p 0 x = K.coframe 0 x := by
    rcases hor with h | h
    · exact ⟨h.1, h.2.1⟩
    · exfalso
      have h0 : K.interpolationWeight p x = 0 := h.self_of_nhds
      rw [hze] at h0; norm_num at h0
  have hHl : K.blendedMetricMatrix p 0 x = K.complexSecondDerivMatrix p 0 x := by simp [BubblingData.blendedMetricMatrix, hze]
  have hherm := complexSecondDerivCalculus_holds.complexSecondDeriv_selfAdjoint_complexLinear hu'
  have hH' : complexSecondDeriv u' (φ x) ∈ posDefComplexLinearOperators := by
    refine ⟨⟨hherm.1, ?_⟩, hherm.2⟩
    intro v hv
    obtain ⟨Ae, hAe⟩ := hTi
    have hv' : v = A (Ae.symm v) := by rw [← hAe]; simp
    have hw : Ae.symm v ≠ 0 := by
      intro h; apply hv; rw [hv', h, map_zero]
    rw [hv', hA3]
    exact hfirst.1.1.2 _ hw
  have heta : (K.widthShiftedCoframe p 0 x).IsInvertible := TA.2.1
  have hone : ((fun _ : RealFourSpace => (1 : RealFourSpace →L[ℝ] RealFourSpace)) (φ x)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩
  have hcomp : (fun _ : RealFourSpace => (1 : RealFourSpace →L[ℝ] RealFourSpace)) (φ x) ∘L fderiv ℝ φ x = A ∘L K.widthShiftedCoframe p 0 x := by
    rw [hfirst.2]; exact hA1
  have hinner : ∀ v w, ⟪complexSecondDeriv u' (φ x) (A v), A w⟫ = ⟪K.blendedMetricMatrix p 0 x v, w⟫ := by
    rw [hHl]; exact hA3
  have hNJ : NormalizesComplexStructure A := by
    rcases hsg with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  have hlink := frameOfMetricCalculus_holds.isOrientedOrthogonal_frameChangeDerivative (θ := K.widthShiftedCoframe p 0) (H := K.blendedMetricMatrix p 0) (θ' := fun _ => 1) (H' := complexSecondDeriv u')
    (φ := φ) (x := x) A True heta hone hHm.1 hH'.1 hcomp hinner hA2 (fun _ => ⟨hNJ, hHm, hH'⟩)
  have hS : FrameChangeSignEqCoframeSign := frameChangeSignEqCoframeSign_holds
  unfold FrameChangeSignEqCoframeSign at hS
  have hsgn := hS (θ := K.widthShiftedCoframe p 0) (H := K.blendedMetricMatrix p 0) (θ' := fun _ => 1) (H' := complexSecondDeriv u') (φ := φ) (x := x)
    A heta hone hHm hH' hcomp hinner
  have hpot : potentialFrame u' = frameOfMetric (fun _ => 1) (complexSecondDeriv u') := frameOfMetricCalculus_holds.potentialFrame_eq_frameOfMetric u'
  refine ⟨hsφ, ?_, ?_, ?_⟩
  · rw [hpot]; exact hlink
  · rw [hpot]
    rcases hsg with h | h
    · rw [h.1]; exact hsgn.1 h.2
    · rw [h.1]; exact hsgn.2 h.2
  · have hdA : A.det ≠ 0 := hA2.ne'
    have hdH : (complexSecondDeriv u' (φ x)).det ≠ 0 := det_ne_zero_of_mem_posDefOperators hH'.1
    have hu0 : K.potential p 0 x = u' (φ x) + r (Φ₀ x) := hu.self_of_nhds
    show K.interpolationWeight p x * halfLogDetSub (K.complexSecondDerivMatrix p 0) (K.potential p 0) x = potentialLogVolume u' (φ x)
    rw [hze, one_mul, potentialLogVolume, LC.log_volumeDensity_potentialFrame_sub u' (φ x) hH'.1]
    simp only [halfLogDetSub]
    show Real.log (coframeComplexSecondDeriv (K.coframe 0) (K.potential p 0) x).det / 2 - K.potential p 0 x = _
    rw [hA4, Real.log_mul hdH (pow_ne_zero 2 hdA), Real.log_pow, hdet, hu0]
    push_cast; ring

end MonopoleEquations.PotentialFrameSmoothness
