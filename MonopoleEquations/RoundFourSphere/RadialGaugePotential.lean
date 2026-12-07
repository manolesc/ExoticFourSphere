import MonopoleEquations.RoundFourSphere.RadialGaugeRotationCongr
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeRotation
variable {r s : ℕ}

def radialFraming (v : TwoChartConnection r s) (y : RealFourSpace) : GaugeAmbientAlgebra r s := v.clutchingMap y * segmentParallelTransport v.potentialAtInfinity 0 (quaternionNegInv y)

def radialGaugePotential (v : TwoChartConnection r s) : GaugePotential r s := gaugeTransform Frame.flat (fun w => segmentParallelTransport v.potentialAtInfinity w 0) v.potentialAtInfinity

def radialGaugePotentialPullback (v : TwoChartConnection r s) : GaugePotential r s := pullbackPotential (radialGaugePotential v) quaternionNegInv (fderiv ℝ quaternionNegInv)

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U := QuaternionInversion.flat_isSmoothOn hU

theorem comp_flat (L : RealFourSpace →L[ℝ] RealFourSpace) (x y : RealFourSpace) : L ∘L Frame.flat x = Frame.flat y ∘L L := by
  ext1 z; rfl

variable {v : TwoChartConnection r s}

section
variable [Fact SegmentTransportProperties]
theorem contDiff_segmentParallelTransport_potentialAtInfinity (hv : v.IsSmoothAntiSelfDual) : ContDiff ℝ ∞ (fun w : RealFourSpace × RealFourSpace => segmentParallelTransport v.potentialAtInfinity w.1 w.2) := by
  have := ((Fact.out : SegmentTransportProperties) r s univ v.potentialAtInfinity isOpen_univ convex_univ hv.contDiff_potentialAtInfinity.contDiffOn).2.1
  rwa [univ_prod_univ, contDiffOn_univ] at this

theorem segmentParallelTransport_potentialAtInfinity_mem_unitary (hv : v.IsSmoothAntiSelfDual) (x y : RealFourSpace) : segmentParallelTransport v.potentialAtInfinity x y ∈ unitary (GaugeAmbientAlgebra r s) :=
  (((Fact.out : SegmentTransportProperties) r s univ v.potentialAtInfinity isOpen_univ convex_univ hv.contDiff_potentialAtInfinity.contDiffOn).1 x trivial y trivial).1

theorem segmentParallelTransport_potentialAtInfinity_swap (hv : v.IsSmoothAntiSelfDual) (x y : RealFourSpace) : segmentParallelTransport v.potentialAtInfinity y x = star (segmentParallelTransport v.potentialAtInfinity x y) :=
  (((Fact.out : SegmentTransportProperties) r s univ v.potentialAtInfinity isOpen_univ convex_univ hv.contDiff_potentialAtInfinity.contDiffOn).1 x trivial y trivial).2.1

theorem isSmoothUnitaryOn_clutchingMap (hv : v.IsSmoothAntiSelfDual) : IsSmoothUnitaryOn v.clutchingMap {0}ᶜ := ⟨hv.isClutchingMap.1, fun y hy => hv.isClutchingMap.2 y hy⟩

theorem contDiffOn_zero_prod_quaternionNegInv : ContDiffOn ℝ ∞ (fun y : RealFourSpace => ((0 : RealFourSpace), quaternionNegInv y)) {0}ᶜ :=
  contDiffOn_const.prodMk QuaternionInversion.contDiffOn_quaternionNegInv

theorem contDiffOn_segmentParallelTransport_quaternionNegInv (hv : v.IsSmoothAntiSelfDual) : ContDiffOn ℝ ∞ (fun y => segmentParallelTransport v.potentialAtInfinity 0 (quaternionNegInv y)) {0}ᶜ := by
  have h := (contDiff_segmentParallelTransport_potentialAtInfinity hv).comp_contDiffOn contDiffOn_zero_prod_quaternionNegInv
  exact h

theorem isSmoothUnitaryOn_segmentParallelTransport_quaternionNegInv (hv : v.IsSmoothAntiSelfDual) : IsSmoothUnitaryOn (fun y => segmentParallelTransport v.potentialAtInfinity 0 (quaternionNegInv y)) {0}ᶜ := by
  constructor
  · exact contDiffOn_segmentParallelTransport_quaternionNegInv hv
  · intro y _
    exact segmentParallelTransport_potentialAtInfinity_mem_unitary hv 0 (quaternionNegInv y)

theorem isSmoothUnitaryOn_star_radialFraming (hv : v.IsSmoothAntiSelfDual) : IsSmoothUnitaryOn (fun y => star (radialFraming v y)) {0}ᶜ :=
  GaugeTransformCovariance.isSmoothUnitaryOn_star (GaugeTransformCovariance.isSmoothUnitaryOn_mul (isSmoothUnitaryOn_clutchingMap hv) (isSmoothUnitaryOn_segmentParallelTransport_quaternionNegInv hv))
end

theorem isSmoothUnitaryOn_parallelTransport_potentialAtInfinity [Fact RadialGaugeExistsUnique] (hv : v.IsSmoothAntiSelfDual) : IsSmoothUnitaryOn (fun w => segmentParallelTransport v.potentialAtInfinity w 0) univ :=
  ((Fact.out : RadialGaugeExistsUnique) r s v.potentialAtInfinity hv.contDiff_potentialAtInfinity).1

theorem contDiff_radialGaugePotential [Fact RadialGaugeExistsUnique] (hv : v.IsSmoothAntiSelfDual) : ContDiff ℝ ∞ (radialGaugePotential v) :=
  contDiffOn_univ.1 ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ v.potentialAtInfinity _ (flat_isSmoothOn isOpen_univ)
    hv.contDiff_potentialAtInfinity.contDiffOn (isSmoothUnitaryOn_parallelTransport_potentialAtInfinity hv)).1

theorem contDiffOn_pullbackPotential_quaternionNegInv [Fact NegInvPullbackIsConformal] {B : GaugePotential r s} (hB : ContDiff ℝ ∞ B) :
    ContDiffOn ℝ ∞ (pullbackPotential B quaternionNegInv (fderiv ℝ quaternionNegInv)) {0}ᶜ := by
  have := ((Fact.out : NegInvPullbackIsConformal) r s B univ isOpen_univ hB.contDiffOn).2.1
  rwa [preimage_univ, ← compl_eq_univ_sdiff] at this

theorem contDiffOn_radialGaugePotentialPullback [Fact RadialGaugeExistsUnique] [Fact NegInvPullbackIsConformal] (hv : v.IsSmoothAntiSelfDual) : ContDiffOn ℝ ∞ (radialGaugePotentialPullback v) {0}ᶜ :=
  contDiffOn_pullbackPotential_quaternionNegInv (contDiff_radialGaugePotential hv)

variable [Fact SegmentTransportProperties] [Fact RadialGaugeExistsUnique] [Fact NegInvPullbackIsConformal]

theorem radialGaugePotentialPullback_eqOn_gaugeTransform (hv : v.IsSmoothAntiSelfDual) : EqOn (radialGaugePotentialPullback v) (gaugeTransform Frame.flat (fun y => star (radialFraming v y)) v.potential) {0}ᶜ := by
  intro y hy
  have hU : IsOpen ({0}ᶜ : Set RealFourSpace) := isOpen_compl_singleton
  have hP1 := contDiffOn_pullbackPotential_quaternionNegInv hv.contDiff_potentialAtInfinity
  have hg : IsSmoothUnitaryOn v.clutchingMap {0}ᶜ := isSmoothUnitaryOn_clutchingMap hv
  have GC := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat {0}ᶜ _ v.clutchingMap (flat_isSmoothOn hU) hP1 hg
  have s1 : gaugeTransform Frame.flat (fun y => star (radialFraming v y)) v.potential y =
      gaugeTransform Frame.flat (fun y => star (radialFraming v y))
        (gaugeTransform Frame.flat v.clutchingMap (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv))) y := by
    simp only [gaugeTransform, hv.potential_eq_gaugeTransform_pullback_of_ne_zero y hy]
  have s2 : gaugeTransform Frame.flat (fun y => star (radialFraming v y))
        (gaugeTransform Frame.flat v.clutchingMap (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv))) y =
      gaugeTransform Frame.flat (fun y => star (radialFraming v y) * v.clutchingMap y) (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) y :=
    GC.2.2.2.1 _ (isSmoothUnitaryOn_star_radialFraming hv) hy
  have s3 : gaugeTransform Frame.flat (fun y => star (radialFraming v y) * v.clutchingMap y) (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) y =
      gaugeTransform Frame.flat ((fun w => segmentParallelTransport v.potentialAtInfinity w 0) ∘ quaternionNegInv) (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) y := by
    apply gaugeTransform_congr _ _ hU _ hy
    intro z hz
    simp only [radialFraming, star_mul, Function.comp, mul_assoc]
    rw [Unitary.star_mul_self_of_mem (hv.isClutchingMap.2 z hz), mul_one, ← segmentParallelTransport_potentialAtInfinity_swap hv]
  have s4 := ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat {0}ᶜ univ quaternionNegInv (fderiv ℝ quaternionNegInv) v.potentialAtInfinity
    (flat_isSmoothOn hU) (flat_isSmoothOn isOpen_univ) QuaternionInversion.contDiffOn_quaternionNegInv (mapsTo_univ _ _)
    (fun x _ => comp_flat _ _ _) hv.contDiff_potentialAtInfinity.contDiffOn).2.2.2 (fun w => segmentParallelTransport v.potentialAtInfinity w 0) (isSmoothUnitaryOn_parallelTransport_potentialAtInfinity hv).contDiffOn hy
  calc radialGaugePotentialPullback v y = _ := s4
    _ = _ := s3.symm
    _ = _ := s2.symm
    _ = _ := s1.symm

theorem fieldStrength_radialGaugePotentialPullback (hv : v.IsSmoothAntiSelfDual) {y : RealFourSpace} (hy : y ≠ 0) (i j : Fin 4) :
    fieldStrength Frame.flat (radialGaugePotentialPullback v) y i j = InfinitesimalGaugeAlgebra.adjointAction (star (radialFraming v y)) (fieldStrength Frame.flat v.potential y i j) := by
  rw [fieldStrength_congr Frame.flat isOpen_compl_singleton (radialGaugePotentialPullback_eqOn_gaugeTransform hv) hy]
  exact ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat {0}ᶜ v.potential _ (flat_isSmoothOn isOpen_compl_singleton)
    hv.contDiff_potential.contDiffOn (isSmoothUnitaryOn_star_radialFraming hv)).2.1 y hy i j

theorem transportFromInfinity_inv_norm_smul_eq_radialFraming [Fact FramingAtInfinityProperties] (hv : v.IsSmoothAntiSelfDual) {y : RealFourSpace} (hy : y ≠ 0) : v.transportFromInfinity y (‖y‖⁻¹ • y) = radialFraming v y := by
  have V := (Fact.out : FramingAtInfinityProperties) r s v hv
  rw [(V.1 y y hy).2.2.1 _ (inv_pos.2 (norm_pos_iff.2 hy)), V.2.2.1 y hy]
  rfl

theorem antiSelfDualFieldStrength_radialGaugePotentialPullback [Fact FramingAtInfinityProperties] (hv : v.IsSmoothAntiSelfDual) {y : RealFourSpace} (hy : y ≠ 0) : antiSelfDualFieldStrength Frame.flat (radialGaugePotentialPullback v) y = v.framedAntiSelfDualFieldStrength y := by
  refine PiLp.ext fun a => ?_
  rw [TwoChartConnection.framedAntiSelfDualFieldStrength, transportFromInfinity_inv_norm_smul_eq_radialFraming hv hy, selfDualTensorMap_one_apply]
  exact GaugeTransformCovariance.antiSelfDualPart_adjointAction _ _ _ (fieldStrength_radialGaugePotentialPullback hv hy) a

theorem selfDualFieldStrength_radialGaugePotentialPullback (hv : v.IsSmoothAntiSelfDual) {y : RealFourSpace} (hy : y ≠ 0) : selfDualFieldStrength Frame.flat (radialGaugePotentialPullback v) y = 0 := by
  refine PiLp.ext fun a => ?_
  rw [selfDualFieldStrength, GaugeTransformCovariance.selfDualPart_adjointAction _ _ _ (fieldStrength_radialGaugePotentialPullback hv hy) a]
  have h := hv.selfDualFieldStrength_eq_zero y
  rw [selfDualFieldStrength] at h
  rw [h]
  simp

theorem contDiffOn_framedAntiSelfDualFieldStrength [Fact FramingAtInfinityProperties] [Fact GaugeConnectionIdentities] (hv : v.IsSmoothAntiSelfDual) : ContDiffOn ℝ ∞ v.framedAntiSelfDualFieldStrength {0}ᶜ := by
  have h1 : ContDiffOn ℝ ∞ (fieldStrength Frame.flat (radialGaugePotentialPullback v)) {0}ᶜ :=
    ((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature (flat_isSmoothOn isOpen_compl_singleton) (contDiffOn_radialGaugePotentialPullback hv)).2.1
  have h2 : ContDiffOn ℝ ∞ (antiSelfDualFieldStrength Frame.flat (radialGaugePotentialPullback v)) {0}ᶜ :=
    (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).contDiff.comp_contDiffOn h1
  exact h2.congr fun y hy => (antiSelfDualFieldStrength_radialGaugePotentialPullback hv hy).symm

end RadialGaugeRotation
end MonopoleEquations
