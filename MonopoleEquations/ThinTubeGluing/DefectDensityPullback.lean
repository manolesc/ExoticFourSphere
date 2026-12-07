import MonopoleEquations.ThinTubeGluing.ComplexCoordinateCouplings
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace ComplexCoordPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem fieldEquations_pullback [Fact InvariantUnderFiberTranslations] (c : ℂ → FieldSpace) (x : RealFourSpace) : periodicFieldEquations branchedCoverMetric.orthonormalFrame (pullback c) x = fieldEquations firstRepCouplings branchedCoverMetric c (planeComplexCoord x) := by
  have h := (Fact.out : InvariantUnderFiberTranslations) branchedCoverMetric firstRepCouplings c c (fun z => (c z).snd) x
  unfold periodicFieldEquations
  rw [show potentialPart (pullback c) = liftedPotential c from rfl, show spinorPart (pullback c) = liftedSpinor c from rfl, h.1, h.2.1]
  rfl

theorem defectDensity_pullback_eq [Fact InvariantUnderFiberTranslations] (c : ℂ → FieldSpace) (x : RealFourSpace) : frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback c) x =
    ‖covariantDeriv branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection branchedCoverMetric.orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding (planeComplexCoord x))‖ ^ 2 +
      ‖antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (liftedPotential c) (complexEmbedding (planeComplexCoord x))‖ ^ 2 + doubletFirstDefect 1 3 (c (planeComplexCoord x)).snd + (‖(c (planeComplexCoord x)).snd‖ ^ 2 - 3) ^ 2 := by
  have h := (Fact.out : InvariantUnderFiberTranslations) branchedCoverMetric firstRepCouplings c c (fun z => (c z).snd) x
  have h1 : covariantDeriv branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection branchedCoverMetric.orthonormalFrame (liftedPotential c)) (liftedSpinor c) x =
      covariantDeriv branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection branchedCoverMetric.orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding (planeComplexCoord x)) := h.2.2.2.1
  have h2 : antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (liftedPotential c) x = antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (liftedPotential c) (complexEmbedding (planeComplexCoord x)) := by
    unfold antiSelfDualFieldStrength; rw [h.2.2.1]
  change ‖covariantDeriv branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection branchedCoverMetric.orthonormalFrame (liftedPotential c)) (liftedSpinor c) x‖ ^ 2 + ‖antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (liftedPotential c) x‖ ^ 2 +
    doubletFirstDefect 1 3 (c (planeComplexCoord x)).snd + (‖(c (planeComplexCoord x)).snd‖ ^ 2 - 3) ^ 2 = _
  rw [h1, h2]

theorem deformationOperator_pullback [Fact InvariantUnderFiberTranslations] (c v : ℂ → FieldSpace) (x : RealFourSpace) :
    bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings branchedCoverMetric.orthonormalFrame (potentialPart (pullback c)) (spinorPart (pullback c)) (pullback v) x =
      bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings branchedCoverMetric.orthonormalFrame (liftedPotential c) (liftedSpinor c) (fun y => v (planeComplexCoord y)) (complexEmbedding (planeComplexCoord x)) := by
  have h := (Fact.out : InvariantUnderFiberTranslations) branchedCoverMetric firstRepCouplings c v (fun z => (v z).snd) x
  have hD : bifundamentalDoubletFirstRep.chiralOperator branchedCoverMetric.orthonormalFrame (liftedPotential c) (fun y => (v (planeComplexCoord y)).snd) x =
      bifundamentalDoubletFirstRep.chiralOperator branchedCoverMetric.orthonormalFrame (liftedPotential c) (fun y => (v (planeComplexCoord y)).snd) (complexEmbedding (planeComplexCoord x)) := h.2.2.2.2.1
  have hd : codiffSelfDualOperator branchedCoverMetric.orthonormalFrame (adjointConnection (liftedPotential c)) (fun y => (v (planeComplexCoord y)).fst) x =
      codiffSelfDualOperator branchedCoverMetric.orthonormalFrame (adjointConnection (liftedPotential c)) (fun y => (v (planeComplexCoord y)).fst) (complexEmbedding (planeComplexCoord x)) := h.2.2.2.2.2.1
  show WithLp.toLp 2 (codiffSelfDualOperator branchedCoverMetric.orthonormalFrame (adjointConnection (liftedPotential c)) (fun y => (v (planeComplexCoord y)).fst) x,
      bifundamentalDoubletFirstRep.chiralOperator branchedCoverMetric.orthonormalFrame (liftedPotential c) (fun y => (v (planeComplexCoord y)).snd) x) + bifundamentalDoubletFirstRep.zerothOrderDeformation firstRepCouplings (c (planeComplexCoord x)).snd (v (planeComplexCoord x)) =
    WithLp.toLp 2 (codiffSelfDualOperator branchedCoverMetric.orthonormalFrame (adjointConnection (liftedPotential c)) (fun y => (v (planeComplexCoord y)).fst) (complexEmbedding (planeComplexCoord x)),
      bifundamentalDoubletFirstRep.chiralOperator branchedCoverMetric.orthonormalFrame (liftedPotential c) (fun y => (v (planeComplexCoord y)).snd) (complexEmbedding (planeComplexCoord x))) +
      bifundamentalDoubletFirstRep.zerothOrderDeformation firstRepCouplings (c (planeComplexCoord (complexEmbedding (planeComplexCoord x)))).snd (v (planeComplexCoord (complexEmbedding (planeComplexCoord x))))
  rw [hD, hd, complexCoord_complexEmbedding]

theorem defectDensity_complexCoord_le_two_mul [Fact InvariantUnderFiberTranslations] [Fact ConformalCoordChangeCovariance] [Fact BranchedCoverMetricProperties] [Fact InterpolatedMetricFamilyProperties] (c : ℂ → FieldSpace) (x : RealFourSpace)
    (hx : 1 < threeHalvesRadius x) : planarDefectDensity 1 3 branchedCoverMetric c (planeComplexCoord x) ≤ 2 * frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback c) x := by
  rw [defectDensity_pullback_eq]
  unfold planarDefectDensity
  rw [scalarCurvature_branchedCoverMetric_eq_neg_four (planeComplexCoord x) hx]
  have h1 := couplingWeightedNormSq_le (antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (liftedPotential c) (complexEmbedding (planeComplexCoord x)))
  have h2 := doubletFirstDefect_nonneg (c (planeComplexCoord x)).snd
  have h3 : (‖(c (planeComplexCoord x)).snd‖ ^ 2 + 3 / 4 * (-4 : ℝ)) ^ 2 / 3 ≤ 2 * (‖(c (planeComplexCoord x)).snd‖ ^ 2 - 3) ^ 2 := by
    nlinarith [sq_nonneg (‖(c (planeComplexCoord x)).snd‖ ^ 2 - 3)]
  have h4 : 0 ≤ ‖covariantDeriv branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection branchedCoverMetric.orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding (planeComplexCoord x))‖ ^ 2 := sq_nonneg _
  linarith

theorem continuous_defectDensity [Fact InvariantUnderFiberTranslations] [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorCalculus] (c : ℂ → FieldSpace) (hc : ContDiff ℝ ∞ c) :
    Continuous (planarDefectDensity 1 3 branchedCoverMetric c) := by
  have hwf : branchedCoverMetric.orthonormalFrame.IsSmoothOn univ := (Fact.out : CoverCoordinateDeckProperties).1
  have hA : ContDiff ℝ ∞ (liftedPotential c) := by
    have := (WithLp.fstL 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp (hc.comp contDiff_complexCoord)
    exact this
  have hΦ : ContDiff ℝ ∞ (liftedSpinor c) := by
    have := (WithLp.sndL 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp (hc.comp contDiff_complexCoord)
    exact this
  have hP : ContDiffOn ℝ ∞ (bifundamentalDoubletFirstRep.positiveSpinorConnection branchedCoverMetric.orthonormalFrame (liftedPotential c)) univ :=
    contDiffOn_pi' fun i => (bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp_contDiffOn (contDiffOn_pi.1 hwf.contDiffOn_selfDualConnectionForm i)).add
      (bifundamentalDoubletFirstRep.infinitesimalAction.contDiff.comp_contDiffOn ((piLpProj GaugeAlgebra i).contDiff.comp_contDiffOn hA.contDiffOn))
  have hcov : Continuous (covariantDeriv branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection branchedCoverMetric.orthonormalFrame (liftedPotential c)) (liftedSpinor c)) :=
    continuousOn_univ.1 (contDiffOn_covariantDeriv hwf hP hΦ.contDiffOn).continuousOn
  have hfM : Continuous (antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (liftedPotential c)) :=
    (antiSelfDualComponents GaugeAlgebra).continuous.comp (continuousOn_univ.1 (SelfDualFieldStrengthDivergence.contDiffOn_fieldStrength hwf hA.contDiffOn).continuousOn)
  have hscal : Continuous branchedCoverMetric.orthonormalFrame.scalarCurvature := continuousOn_univ.1 hwf.contDiffOn_scalarCurvature.continuousOn
  have hOp := ((Fact.out : DeformationOperatorCalculus).2 branchedCoverMetric.orthonormalFrame univ (fun _ _ => 0) (pullback c) hwf contDiffOn_const
    (hc.comp contDiff_complexCoord).contDiffOn (fun _ _ _ _ _ => (map_zero _).symm)).2.2.1
  have hdf : Continuous (frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback c)) := continuousOn_univ.1 hOp.continuousOn
  have hcs : Continuous fun z => (c z).snd := (WithLp.sndL 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).continuous.comp hc.continuous
  have hN := continuous_couplingWeightedNormSq
  have hl := continuous_complexEmbedding
  have heq : planarDefectDensity 1 3 branchedCoverMetric c = fun z => frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback c) (complexEmbedding z) +
      ‖covariantDeriv branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection branchedCoverMetric.orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding z)‖ ^ 2 +
      (couplingWeightedNormSq (doubletCouplings 1 3) (antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (liftedPotential c) (complexEmbedding z)) - ‖antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (liftedPotential c) (complexEmbedding z)‖ ^ 2) +
      ((‖(c z).snd‖ ^ 2 + 3 / 4 * branchedCoverMetric.orthonormalFrame.scalarCurvature (complexEmbedding z)) ^ 2 / 3 - (‖(c z).snd‖ ^ 2 - 3) ^ 2) := by
    funext z
    rw [defectDensity_pullback_eq, complexCoord_complexEmbedding]
    unfold planarDefectDensity WarpedMetric.scalarCurvature
    ring
  rw [heq]
  exact (((hdf.comp hl).add ((hcov.comp hl).norm.pow 2)).add ((hN.comp (hfM.comp hl)).sub
    ((hfM.comp hl).norm.pow 2))).add (((((hcs.norm.pow 2).add (continuous_const.mul (hscal.comp hl))).pow 2).div_const 3).sub
    (((hcs.norm.pow 2).sub continuous_const).pow 2))

end ComplexCoordPullback
end MonopoleEquations
