import MonopoleEquations.RoundFourSphere.SimilarityTransformedPotentialDefs
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SimilarityTransformedPotential
variable {r s : ℕ} {c : ℝ → RealFourSpace} {q : ℝ → ℍ} {v : TwoChartConnection r s}

theorem contDiff_segmentParallelTransport [Fact SegmentTransportProperties] (hv : v.IsSmoothAntiSelfDual) :
    ContDiff ℝ ∞ (fun w : RealFourSpace × RealFourSpace => segmentParallelTransport v.potential w.1 w.2) := by
  have h := ((Fact.out : SegmentTransportProperties) r s univ v.potential isOpen_univ convex_univ hv.contDiff_potential.contDiffOn).2.1
  rw [univ_prod_univ, contDiffOn_univ] at h
  exact h

theorem segmentParallelTransport_mem_unitary [Fact SegmentTransportProperties] (hv : v.IsSmoothAntiSelfDual) (x y : RealFourSpace) : segmentParallelTransport v.potential x y ∈ unitary (GaugeAmbientAlgebra r s) :=
  (((Fact.out : SegmentTransportProperties) r s univ v.potential isOpen_univ convex_univ hv.contDiff_potential.contDiffOn).1 x
    (mem_univ _) y (mem_univ _)).1

theorem contDiff_segmentTransport [Fact SegmentTransportProperties] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) : ContDiff ℝ ∞ (segmentTransport v c q) := by
  have e : segmentTransport v c q = (fun w : RealFourSpace × RealFourSpace => segmentParallelTransport v.potential w.1 w.2) ∘ (fun z => (pathAffineMap c q z, z.2)) := rfl
  rw [e]
  exact (contDiff_segmentParallelTransport hv).comp ((contDiff_pathAffineMap H).prodMk contDiff_snd)

theorem contDiff_pullbackSimilarity_uncurry (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) :
    ContDiff ℝ ∞ (fun z : ℝ × RealFourSpace => pullbackSimilarity v.potential (c z.1) (q z.1) z.2) := by
  have h := contDiffOn_pullbackPotential_param (S := univ) (S' := univ) (Ψ := pathAffineMap c q) (Om := fun z => leftRightMulCLM (q z.1) 1)
    (P := fun z => v.potential z.2) (contDiff_pathAffineMap H).contDiffOn
    (fun i => (contDiff_leftRightMulCLM_one.comp ((H.contDiff_quaternion.comp contDiff_fst).prodMk
      (contDiff_const (c := EuclideanSpace.single i (1 : ℝ))))).contDiffOn)
    (hv.contDiff_potential.comp contDiff_snd).contDiffOn (mapsTo_univ _ _)
  exact contDiffOn_univ.1 h

theorem contDiff_transformedPotential_uncurry [Fact SegmentTransportProperties] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) :
    ContDiff ℝ ∞ (fun z : ℝ × RealFourSpace => transformedPotential v c q z.1 z.2) := by
  have h := contDiffOn_gaugeTransform_param isOpen_univ (contDiff_segmentTransport hv H).contDiffOn (contDiff_pullbackSimilarity_uncurry hv H).contDiffOn
  exact contDiffOn_univ.1 h

def univProdPuncturedSpace : Set (ℝ × RealFourSpace) := univ ×ˢ {0}ᶜ
theorem isOpen_univProdPuncturedSpace : IsOpen univProdPuncturedSpace := isOpen_univ.prod isOpen_compl_singleton

theorem contDiffOn_star_clutchingMap (hv : v.IsSmoothAntiSelfDual) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => star (v.clutchingMap z.2)) univProdPuncturedSpace :=
  contDiff_star_gaugeAmbientAlgebra.comp_contDiffOn (hv.isClutchingMap.1.comp contDiffOn_snd (fun _ hz => hz.2))

theorem contDiffOn_clutchedTransformedPotential_uncurry [Fact SegmentTransportProperties] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => clutchedTransformedPotential v c q z.1 z.2) univProdPuncturedSpace := by
  have h := contDiffOn_gaugeTransform_param isOpen_univProdPuncturedSpace (contDiffOn_star_clutchingMap hv) (contDiff_transformedPotential_uncurry hv H).contDiffOn
  have e : (fun z : ℝ × RealFourSpace => gaugeTransform Frame.flat (fun y => (fun z : ℝ × RealFourSpace => star (v.clutchingMap z.2)) (z.1, y))
      (fun y => (fun z : ℝ × RealFourSpace => transformedPotential v c q z.1 z.2) (z.1, y)) z.2) =
      fun z : ℝ × RealFourSpace => clutchedTransformedPotential v c q z.1 z.2 := by funext z; rfl
  rw [e] at h; exact h

theorem contDiffOn_inversionPulledPotential_uncurry [Fact SegmentTransportProperties] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => inversionPulledPotential v c q z.1 z.2) univProdPuncturedSpace := by
  have hq' : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => quaternionNegInv z.2) univProdPuncturedSpace :=
    contDiffOn_quaternionNegInv.comp contDiffOn_snd (fun _ hz => hz.2)
  exact contDiffOn_pullbackPotential_param (S := univProdPuncturedSpace) (S' := univProdPuncturedSpace) (Ψ := fun z => quaternionNegInv z.2)
    (Om := fun z => fderiv ℝ quaternionNegInv z.2) (P := fun z => clutchedTransformedPotential v c q z.1 z.2) hq'
    (fun i => (contDiffOn_fderiv_snd isOpen_univProdPuncturedSpace hq').clm_apply contDiffOn_const) (contDiffOn_clutchedTransformedPotential_uncurry hv H)
    (fun z hz => ⟨mem_univ _, quaternionNegInv_ne_zero hz.2⟩)

theorem contDiffOn_segmentPotentialIntegrand (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) : ContDiffOn ℝ ∞ (segmentPotentialIntegrand v c q) inversionChartSmoothRegion := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hn : ContDiffAt ℝ ∞ (inversionChartSegment c q) p := (contDiffOn_inversionChartSegment H).contDiffAt (isOpen_inversionChartSmoothRegion.mem_nhds hp)
  have hd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × RealFourSpace => deriv (fun τ => inversionChartSegment c q (τ, p.2)) p.1) p := by
    have h1 : ContDiffAt ℝ ∞ (Function.uncurry fun (p : ℝ × ℝ × RealFourSpace) (τ : ℝ) => inversionChartSegment c q (τ, p.2))
        (p, p.1) := by
      have : (Function.uncurry fun (p : ℝ × ℝ × RealFourSpace) (τ : ℝ) => inversionChartSegment c q (τ, p.2)) =
          inversionChartSegment c q ∘ fun x : (ℝ × ℝ × RealFourSpace) × ℝ => (x.2, x.1.2) := rfl
      rw [this]; exact hn.comp _ (by fun_prop)
    exact (ContDiffAt.fderiv h1 contDiffAt_fst (by simp)).clm_apply contDiffAt_const
  have hA : ContDiffAt ℝ ∞ (fun p => v.potentialAtInfinity (inversionChartSegment c q p)) p := hv.contDiff_potentialAtInfinity.contDiffAt.comp p hn
  show ContDiffAt ℝ ∞ (fun p => ∑ m, (deriv (fun τ => inversionChartSegment c q (τ, p.2)) p.1) m • v.potentialAtInfinity (inversionChartSegment c q p) m) p
  exact ContDiffAt.sum fun m _ => ((contDiffAt_piLp _).1 hd m).smul ((contDiffAt_piLp _).1 hA m)

theorem contDiffOn_inversionChartTransport [Fact ParallelTransportContDiff] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) : ContDiffOn ℝ ∞ (inversionChartTransport v c q) timesUnitBall :=
  ((Fact.out : ParallelTransportContDiff) r s).2 (ℝ × RealFourSpace) timesUnitBall inversionChartSmoothRegion (segmentPotentialIntegrand v c q) isOpen_timesUnitBall isOpen_inversionChartSmoothRegion
    (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩) (contDiffOn_segmentPotentialIntegrand hv H)

theorem parallelTransport_mem_unitary [Fact OrderedExponentialProperties] {b : ℝ → InfinitesimalGaugeAlgebra r s} (hb : ContinuousOn b (Icc 0 1)) :
    parallelTransport b ∈ unitary (GaugeAmbientAlgebra r s) := by
  obtain ⟨T, hT⟩ := ((Fact.out : OrderedExponentialProperties) r s b hb).1
  obtain ⟨h1, h2, -⟩ := ((Fact.out : OrderedExponentialProperties) r s b hb).2.1 T hT
  rw [h1]; exact h2 1 ⟨zero_le_one, le_rfl⟩

theorem continuousOn_segmentPotentialIntegrand (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) {x : ℝ × RealFourSpace} (hx : x ∈ timesUnitBall) :
    ContinuousOn (fun τ => segmentPotentialIntegrand v c q (τ, x)) (Icc 0 1) :=
  (contDiffOn_segmentPotentialIntegrand hv H).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
    (fun τ hτ => ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hx⟩)

theorem inversionChartTransport_mem_unitary [Fact OrderedExponentialProperties] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) {x : ℝ × RealFourSpace} (hx : x ∈ timesUnitBall) :
    inversionChartTransport v c q x ∈ unitary (GaugeAmbientAlgebra r s) := parallelTransport_mem_unitary (continuousOn_segmentPotentialIntegrand hv H hx)

theorem ofQuaternion_zero : ofQuaternion 0 = 0 := map_zero ofQuaternionCLM
theorem inversionChartSegment_zero (τ t : ℝ) : inversionChartSegment c q (τ, t, 0) = 0 := by simp [inversionChartSegment, toQuaternion_zero, ofQuaternion_zero]

theorem inversionChartTransport_zero [Fact OrderedExponentialProperties] (t : ℝ) : inversionChartTransport v c q (t, 0) = 1 := by
  have : (fun τ => segmentPotentialIntegrand v c q (τ, (t, (0 : RealFourSpace)))) = 0 := by
    funext τ; simp [segmentPotentialIntegrand, inversionChartSegment_zero, contract_zero]
  rw [inversionChartTransport, this]
  exact ((Fact.out : OrderedExponentialProperties) r s 0 continuous_zero.continuousOn).2.2.2.2.1

theorem contDiffOn_inversionChartEndpoint (H : IsSmallSmoothPath c q) : ContDiffOn ℝ ∞ (inversionChartEndpoint c q) timesUnitBall :=
  (contDiffOn_inversionChartSegment H).comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hz => ⟨⟨by norm_num, by norm_num⟩, hz⟩)

theorem contDiffOn_transformedPotentialAtInfinityOrigin_uncurry [Fact ParallelTransportContDiff] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => transformedPotentialAtInfinityOrigin v c q z.1 z.2) timesUnitBall := by
  have hP := contDiffOn_pullbackPotential_param (S := timesUnitBall) (S' := univ) (Ψ := inversionChartEndpoint c q)
    (Om := fun z => fderiv ℝ (fun y => inversionChartEndpoint c q (z.1, y)) z.2) (P := fun z => v.potentialAtInfinity z.2) (contDiffOn_inversionChartEndpoint H)
    (fun i => (contDiffOn_fderiv_snd isOpen_timesUnitBall (contDiffOn_inversionChartEndpoint H)).clm_apply contDiffOn_const)
    (hv.contDiff_potentialAtInfinity.comp contDiff_snd).contDiffOn (mapsTo_univ _ _)
  have h := contDiffOn_gaugeTransform_param isOpen_timesUnitBall (contDiffOn_inversionChartTransport hv H) hP
  have e : (fun z : ℝ × RealFourSpace => gaugeTransform Frame.flat (fun y => inversionChartTransport v c q (z.1, y))
      (fun y => (fun z : ℝ × RealFourSpace => pullbackPotential (fun y => (fun z : ℝ × RealFourSpace => v.potentialAtInfinity z.2) (z.1, y))
        (fun y => inversionChartEndpoint c q (z.1, y)) (fun y => (fun z : ℝ × RealFourSpace => fderiv ℝ (fun y => inversionChartEndpoint c q (z.1, y)) z.2) (z.1, y)) z.2)
        (z.1, y)) z.2) = fun z : ℝ × RealFourSpace => transformedPotentialAtInfinityOrigin v c q z.1 z.2 := by funext z; rfl
  rw [e] at h; exact h

end SimilarityTransformedPotential
end MonopoleEquations
