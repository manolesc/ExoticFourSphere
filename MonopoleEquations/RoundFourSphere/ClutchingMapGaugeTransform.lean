import MonopoleEquations.RoundFourSphere.InversionPullbackPotential
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SimilarityTransformedPotential
variable {r s : ℕ} {c : ℝ → RealFourSpace} {q : ℝ → ℍ} {v : TwoChartConnection r s}

theorem hasFDerivAt_quaternionAffineMap (C : RealFourSpace) (Q : ℍ) (y : RealFourSpace) : HasFDerivAt (quaternionAffineMap C Q) (leftRightMulCLM Q 1) y := by
  have : quaternionAffineMap C Q = fun y => C + leftRightMulCLM Q 1 y := rfl
  rw [this]; exact (leftRightMulCLM Q 1).hasFDerivAt.const_add C

theorem contDiff_quaternionAffineMap (C : RealFourSpace) (Q : ℍ) : ContDiff ℝ ∞ (quaternionAffineMap C Q) :=
  contDiff_const.add (leftRightMulCLM Q 1).contDiff

theorem contDiffOn_quaternionNegInv_comp_quaternionAffineMap (H : IsSmallSmoothPath c q) (t : ℝ) : ContDiffOn ℝ ∞ (quaternionNegInv ∘ quaternionAffineMap (c t) (q t)) outsideUnitBall :=
  contDiffOn_quaternionNegInv.comp (contDiff_quaternionAffineMap _ _).contDiffOn (fun _ hy => quaternionAffineMap_ne_zero H t hy)

theorem contDiffOn_movingInversionPullbackPotential [Fact FieldStrengthPullbackNaturality] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) (t : ℝ) :
    ContDiffOn ℝ ∞ (movingInversionPullbackPotential v c q t) outsideUnitBall :=
  ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat outsideUnitBall univ (quaternionNegInv ∘ quaternionAffineMap (c t) (q t))
    (fderiv ℝ (quaternionNegInv ∘ quaternionAffineMap (c t) (q t))) v.potentialAtInfinity (flat_isSmoothOn isOpen_outsideUnitBall) (flat_isSmoothOn isOpen_univ)
    (contDiffOn_quaternionNegInv_comp_quaternionAffineMap H t) (mapsTo_univ _ _) (fun _ _ => by simp [Frame.flat]) hv.contDiff_potentialAtInfinity.contDiffOn).1

theorem isSmoothUnitaryOn_inversionChartTransportInverted [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) (t : ℝ) :
    IsSmoothUnitaryOn (inversionChartTransportInverted v c q t) outsideUnitBall :=
  ⟨(contDiffOn_inversionChartTransport hv H).comp (contDiffOn_const.prodMk (contDiffOn_quaternionNegInv.mono fun _ hy => ne_zero_of_mem_outsideUnitBall hy))
    (fun _ hy => mk_quaternionNegInv_mem_timesUnitBall t hy), fun _ hy => inversionChartTransport_mem_unitary hv H (mk_quaternionNegInv_mem_timesUnitBall t hy)⟩

theorem isSmoothUnitaryOn_segmentTransport [Fact SegmentTransportProperties] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) (t : ℝ) (O : Set RealFourSpace) :
    IsSmoothUnitaryOn (fun x => segmentTransport v c q (t, x)) O :=
  ⟨((contDiff_segmentTransport hv H).comp (contDiff_const.prodMk contDiff_id)).contDiffOn, fun _ _ => segmentParallelTransport_mem_unitary hv _ _⟩

theorem isSmoothUnitaryOn_clutchingMap_comp_quaternionAffineMap (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) (t : ℝ) : IsSmoothUnitaryOn (v.clutchingMap ∘ quaternionAffineMap (c t) (q t)) outsideUnitBall :=
  ⟨hv.isClutchingMap.1.comp (contDiff_quaternionAffineMap _ _).contDiffOn (fun _ hy => quaternionAffineMap_ne_zero H t hy),
    fun _ hy => hv.isClutchingMap.2 _ (quaternionAffineMap_ne_zero H t hy)⟩

theorem isSmoothUnitaryOn_clutchingMap (hv : v.IsSmoothAntiSelfDual) {O : Set RealFourSpace} (hO : O ⊆ {0}ᶜ) : IsSmoothUnitaryOn v.clutchingMap O :=
  ⟨hv.isClutchingMap.1.mono hO, fun x hx => hv.isClutchingMap.2 x (hO hx)⟩

theorem clutchedTransformedPotential_eq_gaugeTransform [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] [Fact CurvatureGaugeCovariant]
    [Fact FieldStrengthPullbackNaturality] [Fact SimilarityPullbackLaws] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) (t : ℝ) {y : RealFourSpace} (hy : y ∈ outsideUnitBall) :
    clutchedTransformedPotential v c q t y = gaugeTransform Frame.flat (inversionChartTransportInverted v c q t) (movingInversionPullbackPotential v c q t) y := by
  have GC := (Fact.out : CurvatureGaugeCovariant)
  have hOb : outsideUnitBall ∈ 𝓝 y := isOpen_outsideUnitBall.mem_nhds hy
  have hpq : pullbackSimilarity v.potential (c t) (q t) y = gaugeTransform Frame.flat (v.clutchingMap ∘ quaternionAffineMap (c t) (q t)) (movingInversionPullbackPotential v c q t) y := by
    have hmx := quaternionAffineMap_ne_zero H t hy
    have e1 : pullbackSimilarity v.potential (c t) (q t) y = pullbackSimilarity (gaugeTransform Frame.flat v.clutchingMap (inversionPullbackPotential v)) (c t) (q t) y :=
      pullbackPotential_congr_potential (hv.potential_eq_gaugeTransform_pullback_of_ne_zero _ hmx)
    have e2 := (((Fact.out : SimilarityPullbackLaws) r s (inversionPullbackPotential v) (c t) (q t)).2.2.2.1 {0}ᶜ isOpen_compl_singleton
      (contDiffOn_inversionPullbackPotential hv)).2.2 v.clutchingMap hv.isClutchingMap.1 y hmx
    have e3 : pullbackSimilarity (inversionPullbackPotential v) (c t) (q t) y = movingInversionPullbackPotential v c q t y := by
      have : pullbackSimilarity (inversionPullbackPotential v) (c t) (q t) y = pullbackPotential (inversionPullbackPotential v) (quaternionAffineMap (c t) (q t)) (fderiv ℝ (quaternionAffineMap (c t) (q t))) y := by
        simp only [pullbackSimilarity, pullbackPotential, (hasFDerivAt_quaternionAffineMap _ _ y).fderiv]
      rw [this, inversionPullbackPotential, pullbackPotential_pullbackPotential ((contDiffAt_quaternionNegInv hmx).differentiableAt (by simp))
        (hasFDerivAt_quaternionAffineMap _ _ y).differentiableAt]
      rfl
    rw [e1, e2]; exact gaugeTransform_congr_potential e3
  have hA0 : transformedPotential v c q t y = gaugeTransform Frame.flat (fun x => segmentTransport v c q (t, x))
      (gaugeTransform Frame.flat (v.clutchingMap ∘ quaternionAffineMap (c t) (q t)) (movingInversionPullbackPotential v c q t)) y := gaugeTransform_congr_potential hpq
  have hU1 := isSmoothUnitaryOn_inversionChartTransportInverted hv H t
  have hgO := isSmoothUnitaryOn_clutchingMap hv (O := outsideUnitBall) (fun _ hx => ne_zero_of_mem_outsideUnitBall hx)
  have hPm := contDiffOn_movingInversionPullbackPotential hv H t
  have fs := flat_isSmoothOn isOpen_outsideUnitBall
  have s1 := (GC r s Frame.flat outsideUnitBall (movingInversionPullbackPotential v c q t) (v.clutchingMap ∘ quaternionAffineMap (c t) (q t)) fs hPm (isSmoothUnitaryOn_clutchingMap_comp_quaternionAffineMap hv H t)).2.2.2.1
    _ (isSmoothUnitaryOn_segmentTransport hv H t outsideUnitBall) hy
  have s2 : gaugeTransform Frame.flat (fun x => segmentTransport v c q (t, x) * (v.clutchingMap ∘ quaternionAffineMap (c t) (q t)) x) (movingInversionPullbackPotential v c q t) y =
      gaugeTransform Frame.flat (fun x => v.clutchingMap x * inversionChartTransportInverted v c q t x) (movingInversionPullbackPotential v c q t) y :=
    gaugeTransform_congr (Filter.eventually_of_mem hOb fun x hx => segmentTransport_mul_clutchingMap hv H t hx) rfl
  have s3 := (GC r s Frame.flat outsideUnitBall (movingInversionPullbackPotential v c q t) (inversionChartTransportInverted v c q t) fs hPm hU1).2.2.2.1 v.clutchingMap hgO hy
  have hcd := (GC r s Frame.flat outsideUnitBall (movingInversionPullbackPotential v c q t) (inversionChartTransportInverted v c q t) fs hPm hU1).1
  have s4 := (GC r s Frame.flat outsideUnitBall (gaugeTransform Frame.flat (inversionChartTransportInverted v c q t) (movingInversionPullbackPotential v c q t)) v.clutchingMap fs hcd hgO).2.2.2.2.1 hy
  have hA0' : transformedPotential v c q t y = gaugeTransform Frame.flat v.clutchingMap (gaugeTransform Frame.flat (inversionChartTransportInverted v c q t) (movingInversionPullbackPotential v c q t)) y := by
    rw [hA0, s1, s2, ← s3]
  show gaugeTransform Frame.flat (fun y => star (v.clutchingMap y)) (transformedPotential v c q t) y = _
  rw [gaugeTransform_congr_potential hA0', s4]

theorem inversionPulledPotential_eq_transformedPotentialAtInfinityOrigin [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] [Fact CurvatureGaugeCovariant]
    [Fact FieldStrengthPullbackNaturality] [Fact SimilarityPullbackLaws] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) (t : ℝ) {w : RealFourSpace} (hw : w ∈ puncturedUnitBall) :
    inversionPulledPotential v c q t w = transformedPotentialAtInfinityOrigin v c q t w := by
  have e1 : inversionPulledPotential v c q t w = pullbackPotential (gaugeTransform Frame.flat (inversionChartTransportInverted v c q t) (movingInversionPullbackPotential v c q t)) quaternionNegInv
      (fderiv ℝ quaternionNegInv) w := pullbackPotential_congr_potential (clutchedTransformedPotential_eq_gaugeTransform hv H t (quaternionNegInv_mem_outsideUnitBall hw))
  have hU1 := isSmoothUnitaryOn_inversionChartTransportInverted hv H t
  have e2 := ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat puncturedUnitBall outsideUnitBall quaternionNegInv (fderiv ℝ quaternionNegInv) (movingInversionPullbackPotential v c q t)
    (flat_isSmoothOn isOpen_puncturedUnitBall) (flat_isSmoothOn isOpen_outsideUnitBall) (contDiffOn_quaternionNegInv.mono fun _ hx => hx.1)
    (fun _ hx => quaternionNegInv_mem_outsideUnitBall hx) (fun _ _ => by simp [Frame.flat]) (contDiffOn_movingInversionPullbackPotential hv H t)).2.2.2
    (inversionChartTransportInverted v c q t) hU1.contDiffOn hw
  have e3 : inversionChartTransportInverted v c q t ∘ quaternionNegInv = fun w => inversionChartTransport v c q (t, w) := by
    funext x; simp [inversionChartTransportInverted, quaternionNegInv_quaternionNegInv]
  have e4 : pullbackPotential (movingInversionPullbackPotential v c q t) quaternionNegInv (fderiv ℝ quaternionNegInv) w =
      pullbackPotential v.potentialAtInfinity (fun w => inversionChartEndpoint c q (t, w)) (fderiv ℝ (fun w => inversionChartEndpoint c q (t, w))) w := by
    have hq0 := hw.1
    have hm0 := quaternionAffineMap_ne_zero H t (quaternionNegInv_mem_outsideUnitBall hw)
    rw [movingInversionPullbackPotential, pullbackPotential_pullbackPotential (((contDiffAt_quaternionNegInv hm0).differentiableAt (by simp)).comp _
      (hasFDerivAt_quaternionAffineMap _ _ _).differentiableAt) ((contDiffAt_quaternionNegInv hq0).differentiableAt (by simp))]
    apply pullbackPotential_congr_map
    filter_upwards [isOpen_compl_singleton.mem_nhds hq0] with x hx
    exact (inversionChartEndpoint_eq t hx).symm
  rw [e1, e2, e3]
  exact gaugeTransform_congr_potential e4

end SimilarityTransformedPotential
end MonopoleEquations
