import MonopoleEquations.RoundFourSphere.ClutchingMapGaugeTransform
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SimilarityTransformedPotential
variable {r s : ℕ} {c : ℝ → RealFourSpace} {q : ℝ → ℍ} {v : TwoChartConnection r s}

theorem contDiff_uncurry_transformedPotentialAtInfinity [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] [Fact CurvatureGaugeCovariant]
    [Fact FieldStrengthPullbackNaturality] [Fact SimilarityPullbackLaws] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) :
    ContDiff ℝ ∞ (fun z : ℝ × RealFourSpace => transformedPotentialAtInfinity v c q z.1 z.2) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 = 0
  · have hB : timesUnitBall ∈ 𝓝 z := isOpen_timesUnitBall.mem_nhds ⟨mem_univ _, by simp [hz]⟩
    refine ((contDiffOn_transformedPotentialAtInfinityOrigin_uncurry hv H).contDiffAt hB).congr_of_eventuallyEq ?_
    filter_upwards [hB] with z' hz'
    show transformedPotentialAtInfinity v c q z'.1 z'.2 = transformedPotentialAtInfinityOrigin v c q z'.1 z'.2
    by_cases h0 : z'.2 = 0
    · simp [transformedPotentialAtInfinity, h0]
    · rw [transformedPotentialAtInfinity, if_neg h0]; exact inversionPulledPotential_eq_transformedPotentialAtInfinityOrigin hv H z'.1 ⟨h0, mem_ball_zero_iff.1 hz'.2⟩
  · have hP : univProdPuncturedSpace ∈ 𝓝 z := isOpen_univProdPuncturedSpace.mem_nhds ⟨mem_univ _, hz⟩
    refine ((contDiffOn_inversionPulledPotential_uncurry hv H).contDiffAt hP).congr_of_eventuallyEq ?_
    filter_upwards [hP] with z' hz'
    show transformedPotentialAtInfinity v c q z'.1 z'.2 = inversionPulledPotential v c q z'.1 z'.2
    rw [transformedPotentialAtInfinity, if_neg (show z'.2 ≠ 0 from hz'.2)]

theorem contDiff_transformedPotential [Fact SegmentTransportProperties] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) (t : ℝ) : ContDiff ℝ ∞ (transformedPotential v c q t) := by
  have e : transformedPotential v c q t = (fun z : ℝ × RealFourSpace => transformedPotential v c q z.1 z.2) ∘ (fun y => (t, y)) := rfl
  rw [e]; exact (contDiff_transformedPotential_uncurry hv H).comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_transformedPotentialAtInfinity [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] [Fact CurvatureGaugeCovariant]
    [Fact FieldStrengthPullbackNaturality] [Fact SimilarityPullbackLaws] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) (t : ℝ) : ContDiff ℝ ∞ (transformedPotentialAtInfinity v c q t) := by
  have e : transformedPotentialAtInfinity v c q t = (fun z : ℝ × RealFourSpace => transformedPotentialAtInfinity v c q z.1 z.2) ∘ (fun y => (t, y)) := rfl
  rw [e]; exact (contDiff_uncurry_transformedPotentialAtInfinity hv H).comp (contDiff_const.prodMk contDiff_id)

theorem isSmoothUnitaryOn_star_clutchingMap (hv : v.IsSmoothAntiSelfDual) : IsSmoothUnitaryOn (fun y => star (v.clutchingMap y)) {0}ᶜ :=
  ⟨contDiff_star_gaugeAmbientAlgebra.comp_contDiffOn hv.isClutchingMap.1, fun x hx => Unitary.star_mem (hv.isClutchingMap.2 x hx)⟩

theorem selfDualPart_apply_of_map_apply {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (F F' : CotangentTensor (CotangentTensor W))
    (L : W →L[ℝ] W) (h : ∀ i j, F' i j = L (F i j)) (a : Fin 3) : selfDualComponents W F' a = L (selfDualComponents W F a) := by
  fin_cases a <;> simp [selfDualComponents, cotangentTensorEntry, h, map_add]

theorem transformedConnection_isSmoothAntiSelfDual [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] [Fact CurvatureGaugeCovariant]
    [Fact FieldStrengthPullbackNaturality] [Fact SimilarityPullbackLaws] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) (t : ℝ) : (transformedConnection v c q t).IsSmoothAntiSelfDual where
  isClutchingMap := hv.isClutchingMap
  contDiff_potential := contDiff_transformedPotential hv H t
  contDiff_potentialAtInfinity := contDiff_transformedPotentialAtInfinity hv H t
  potential_eq_gaugeTransform_pullback_of_ne_zero := by
    intro y hy
    have GC := (Fact.out : CurvatureGaugeCovariant)
    have fs := flat_isSmoothOn (isOpen_compl_singleton (x := (0 : RealFourSpace)))
    have hBt : ContDiffOn ℝ ∞ (clutchedTransformedPotential v c q t) {0}ᶜ :=
      (GC r s Frame.flat {0}ᶜ (transformedPotential v c q t) (fun y => star (v.clutchingMap y)) fs
        (contDiff_transformedPotential hv H t).contDiffOn (isSmoothUnitaryOn_star_clutchingMap hv)).1
    have e1 : pullbackPotential (transformedPotentialAtInfinity v c q t) quaternionNegInv (fderiv ℝ quaternionNegInv) y = pullbackPotential (inversionPulledPotential v c q t) quaternionNegInv (fderiv ℝ quaternionNegInv) y :=
      pullbackPotential_congr_potential (by simp [transformedPotentialAtInfinity, quaternionNegInv_ne_zero hy])
    have e2 : pullbackPotential (inversionPulledPotential v c q t) quaternionNegInv (fderiv ℝ quaternionNegInv) y = clutchedTransformedPotential v c q t y :=
      ((Fact.out : NegInvPullbackIsConformal) r s (clutchedTransformedPotential v c q t) {0}ᶜ isOpen_compl_singleton hBt).2.2.2.1 y ⟨hy, hy⟩
    have s := (GC r s Frame.flat {0}ᶜ (transformedPotential v c q t) (fun y => star (v.clutchingMap y)) fs
      (contDiff_transformedPotential hv H t).contDiffOn (isSmoothUnitaryOn_star_clutchingMap hv)).2.2.2.2.1 hy
    simp only [star_star] at s
    show transformedPotential v c q t y = gaugeTransform Frame.flat v.clutchingMap (pullbackPotential (transformedPotentialAtInfinity v c q t) quaternionNegInv (fderiv ℝ quaternionNegInv)) y
    rw [gaugeTransform_congr_potential (e1.trans e2)]
    exact s.symm
  selfDualFieldStrength_eq_zero := by
    intro y
    have GC := (Fact.out : CurvatureGaugeCovariant)
    have hP : ContDiffOn ℝ ∞ (pullbackSimilarity v.potential (c t) (q t)) univ := by
      have e : pullbackSimilarity v.potential (c t) (q t) = (fun z : ℝ × RealFourSpace => pullbackSimilarity v.potential (c z.1) (q z.1) z.2) ∘
        (fun y => (t, y)) := rfl
      rw [e]; exact ((contDiff_pullbackSimilarity_uncurry hv H).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    have h1 := (GC r s Frame.flat univ (pullbackSimilarity v.potential (c t) (q t)) (fun y => segmentTransport v c q (t, y))
      (flat_isSmoothOn isOpen_univ) hP (isSmoothUnitaryOn_segmentTransport hv H t univ)).2.1 y (mem_univ _)
    have h2 := ((((Fact.out : SimilarityPullbackLaws) r s v.potential (c t) (q t)).2.2.2.1 univ isOpen_univ
      hv.contDiff_potential.contDiffOn).2.1 y (mem_univ _)).2
    rw [hv.selfDualFieldStrength_eq_zero, map_zero] at h2
    show selfDualFieldStrength Frame.flat (transformedPotential v c q t) y = 0
    refine PiLp.ext fun a => ?_
    have := selfDualPart_apply_of_map_apply _ _ _ h1 a
    simp only [selfDualFieldStrength] at h2 ⊢
    rw [transformedPotential, this, h2]
    simp

theorem transformedPotential_zero [Fact SegmentTransportProperties] (hv : v.IsSmoothAntiSelfDual) (h0 : c 0 = 0) (h1 : q 0 = 1) : transformedPotential v c q 0 = v.potential := by
  have hm : ∀ y, quaternionAffineMap (c 0) (q 0) y = y := by
    intro y; rw [h0, h1, quaternionAffineMap, leftRightMulCLM_one_one]; simp
  have hU : (fun y => segmentTransport v c q (0, y)) = fun _ => 1 := by
    funext y
    show segmentParallelTransport v.potential (quaternionAffineMap (c 0) (q 0) y) y = 1
    rw [hm]
    exact (((Fact.out : SegmentTransportProperties) r s univ v.potential isOpen_univ convex_univ hv.contDiff_potential.contDiffOn).1 y
      (mem_univ _) y (mem_univ _)).2.2.1
  have hP : pullbackSimilarity v.potential (c 0) (q 0) = v.potential := by
    funext y
    show pullbackTensorMap (leftRightMulCLM (q 0) 1) (ContinuousLinearMap.id ℝ _) (v.potential (quaternionAffineMap (c 0) (q 0) y)) = v.potential y
    rw [hm, h1, leftRightMulCLM_one_one, cotangentTensorMap_id_id]
  rw [transformedPotential, hU, hP, gaugeTransform_one]

theorem transformedPotentialAtInfinity_zero [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] [Fact CurvatureGaugeCovariant]
    [Fact FieldStrengthPullbackNaturality] [Fact SimilarityPullbackLaws] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) (h0 : c 0 = 0) (h1 : q 0 = 1) :
    transformedPotentialAtInfinity v c q 0 = v.potentialAtInfinity := by
  refine Continuous.ext_on (dense_compl_singleton (0 : RealFourSpace)) (contDiff_transformedPotentialAtInfinity hv H 0).continuous
    hv.contDiff_potentialAtInfinity.continuous ?_
  intro w hw
  have GC := (Fact.out : CurvatureGaugeCovariant)
  have hq0 : quaternionNegInv w ≠ 0 := quaternionNegInv_ne_zero hw
  have hst := (GC r s Frame.flat {0}ᶜ (inversionPullbackPotential v) v.clutchingMap (flat_isSmoothOn isOpen_compl_singleton)
    (contDiffOn_inversionPullbackPotential hv) ⟨hv.isClutchingMap.1, hv.isClutchingMap.2⟩).2.2.2.2.1 hq0
  have e1 : clutchedTransformedPotential v c q 0 (quaternionNegInv w) = inversionPullbackPotential v (quaternionNegInv w) := by
    show gaugeTransform Frame.flat (fun y => star (v.clutchingMap y)) (transformedPotential v c q 0) (quaternionNegInv w) = _
    rw [transformedPotential_zero hv h0 h1, gaugeTransform_congr_potential (hv.potential_eq_gaugeTransform_pullback_of_ne_zero _ hq0)]
    exact hst
  show transformedPotentialAtInfinity v c q 0 w = v.potentialAtInfinity w
  rw [transformedPotentialAtInfinity, if_neg (show w ≠ 0 from hw), inversionPulledPotential, pullbackPotential_congr_potential e1]
  exact ((Fact.out : NegInvPullbackIsConformal) r s v.potentialAtInfinity univ isOpen_univ hv.contDiff_potentialAtInfinity.contDiffOn).2.2.2.1 w ⟨mem_univ _, hw⟩

theorem transformedConnection_zero [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] [Fact CurvatureGaugeCovariant]
    [Fact FieldStrengthPullbackNaturality] [Fact SimilarityPullbackLaws] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) (h0 : c 0 = 0) (h1 : q 0 = 1) :
    transformedConnection v c q 0 = v := by
  show (⟨v.clutchingMap, transformedPotential v c q 0, transformedPotentialAtInfinity v c q 0⟩ : TwoChartConnection r s) = v
  rw [transformedPotential_zero hv h0 h1, transformedPotentialAtInfinity_zero hv H h0 h1]

end SimilarityTransformedPotential
end MonopoleEquations
