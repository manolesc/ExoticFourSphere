import MonopoleEquations.NeckMetricEstimates.CoframePrimitiveAffineRescaling
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledCoframeBounds
open HolomorphicMapRealForm BubbleGluing

variable {I : ScaledChart} {CB r : ℝ}

theorem surjective_of_isInvertible {T : RealFourSpace →L[ℝ] RealFourSpace} (h : T.IsInvertible) : Function.Surjective T := by
  obtain ⟨e, rfl⟩ := h
  exact e.surjective

theorem injective_of_isInvertible {T : RealFourSpace →L[ℝ] RealFourSpace} (h : T.IsInvertible) : Function.Injective T := by
  obtain ⟨e, rfl⟩ := h
  exact e.injective

theorem secondComplexCoord_localChart (ξ : RealFourSpace) : secondComplexCoord (I.localChart ξ) = scaledSecondCoord I ξ := by rw [secondComplexCoord_eq, snd_realFourSpaceToComplexPair_localChart]

theorem isCoordinatePrimitive_coframe_localChart (h : ChartHypotheses I CB r) (hp : LocalChartRegularOnBall I) {σ : ℝ} {ξ : RealFourSpace} (hw : (σ, ξ) ∈ smoothSet I)
    (hinv : (I.scaledCoframe (σ, ξ)).IsInvertible) : IsCoordinatePrimitive ((I.baseChartData σ).coframe 0) (coframePrimitive I σ) (I.localChart ξ) := by
  have hmem : secondComplexCoord (I.localChart ξ) ∈ smoothnessDomain I σ := by
    rw [secondComplexCoord_localChart]
    exact ⟨scaledSecondCoord_mem_ball h hw.1, hw.2.1, hw.2.2.1⟩
  have ev : ∀ᶠ y in 𝓝 (I.localChart ξ), secondComplexCoord y ∈ smoothnessDomain I σ :=
    secondComplexCoord.continuous.continuousAt.preimage_mem_nhds ((isOpen_smoothnessDomain σ).mem_nhds hmem)
  refine ⟨ev.mono fun y hy => contDiffAt_coframePrimitive h hy, ev.mono fun y hy => (hasFDerivAt_coframePrimitive h hy).fderiv.symm, ?_⟩
  refine InvertibleOperatorSmoothness.isInvertible_of_injective ((injective_iff_map_eq_zero _).2 fun u hu => ?_)
  obtain ⟨v, rfl⟩ := surjective_of_isInvertible (hp.fderiv_isInvertible ξ hw.1) u
  have hth : I.scaledCoframe (σ, ξ) v = 0 := by
    show I.scalingInv ((I.baseChartData σ).coframe 0 (I.localChart ξ) (fderiv ℝ I.localChart ξ v)) = 0
    rw [hu, map_zero]
  have := injective_of_isInvertible hinv (hth.trans (map_zero _).symm)
  rw [this, map_zero]

theorem isSmoothNear_potential_localChart (h : ChartHypotheses I CB r) (hz : ScaledCoframeHypotheses I) {σ : ℝ} {ξ : RealFourSpace} (hw : (σ, ξ) ∈ smoothSet I) :
    IsSmoothNear ((I.baseChartData σ).potential I.exponent 0) (I.localChart ξ) := by
  have e : (I.baseChartData σ).potential I.exponent 0 = fun x => I.heightFunction (σ, secondComplexCoord x) + I.bubblingData.potentialPerturbation I.exponent (BubblingData.height x, I.bubblingData.baseData.depth (I.complexChart (secondComplexCoord x))) := by
    funext x
    rw [secondComplexCoord_eq]
    rfl
  rw [e]
  obtain ⟨_, hbe, _, hRg⟩ := hz.pt_baseChartData_localChart ξ hw.1
  have h1 : IsSmoothNear (fun x => I.heightFunction (σ, secondComplexCoord x)) (I.localChart ξ) := by
    refine UniformDerivBoundsComposition.isSmoothNear_comp (F := I.heightFunction) (h := fun x => (σ, secondComplexCoord x)) ?_ ?_
    · show IsSmoothNear I.heightFunction (σ, secondComplexCoord (I.localChart ξ))
      rw [secondComplexCoord_localChart]
      exact hw.2.2.2
    · exact isSmoothNear_prodMk (isSmoothNear_const _ _) (isSmoothNear_continuousLinearMap secondComplexCoord _)
  have hah : (BubblingData.height : RealFourSpace → ℝ) = ⇑(-(EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ)) := by
    funext x
    simp [BubblingData.height]
  have hb : IsSmoothNear (fun x => I.bubblingData.baseData.depth (I.complexChart (secondComplexCoord x))) (I.localChart ξ) := by
    refine UniformDerivBoundsComposition.isSmoothNear_comp (F := fun t => I.bubblingData.baseData.depth (I.complexChart t)) (h := secondComplexCoord) ?_ (isSmoothNear_continuousLinearMap secondComplexCoord _)
    rw [secondComplexCoord_eq]
    exact hbe
  have h2 : IsSmoothNear (fun x => I.bubblingData.potentialPerturbation I.exponent (BubblingData.height x, I.bubblingData.baseData.depth (I.complexChart (secondComplexCoord x)))) (I.localChart ξ) := by
    refine UniformDerivBoundsComposition.isSmoothNear_comp (F := fun z : ℝ × ℝ × ℝ => I.bubblingData.potentialPerturbation z.1 z.2)
      (h := fun x => (I.exponent, BubblingData.height x, I.bubblingData.baseData.depth (I.complexChart (secondComplexCoord x)))) ?_ ?_
    · have hRg' : I.bubblingData.IsAdmissibleHeightDepth I.exponent (BubblingData.height (I.localChart ξ)) (I.bubblingData.baseData.depth (I.complexChart (secondComplexCoord (I.localChart ξ)))) := by
        rw [secondComplexCoord_eq]
        exact hRg
      exact (hz.profileBounds.1 I.bubblingData hz.numericalHypotheses I.exponent _ _ hRg').1
    · refine isSmoothNear_prodMk (isSmoothNear_const _ _) (isSmoothNear_prodMk ?_ hb)
      rw [hah]
      exact isSmoothNear_continuousLinearMap _ _
  exact IsSmoothNearCalculus.isSmoothNear_add h1 h2

end ScaledCoframeBounds
end MonopoleEquations
