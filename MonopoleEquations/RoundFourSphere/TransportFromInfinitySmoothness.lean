import MonopoleEquations.RoundFourSphere.TransportFromInfinity
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RayTransportFromInfinity
variable {r s : ℕ}

def normLtMulNormSet (R : ℝ) : Set (RealFourSpace × RealFourSpace) := {w | ‖w.1‖ < R * ‖w.2‖}

theorem isOpen_normLtMulNormSet (R : ℝ) : IsOpen (normLtMulNormSet R) := isOpen_lt (by fun_prop) (by fun_prop)

theorem contDiffOn_transportFromInfinity_normLtMulNormSet [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] {v : TwoChartConnection r s}
    (hv : v.IsSmoothAntiSelfDual) (R : ℝ) : ContDiffOn ℝ ∞ (fun w : RealFourSpace × RealFourSpace => v.transportFromInfinity w.1 w.2) (normLtMulNormSet R) := by
  have hT : ContDiffOn ℝ ∞ (fun w : RealFourSpace × RealFourSpace => parallelTransport fun σ => potentialAlongRayInversion v.potentialAtInfinity R (σ, w)) (normLtMulNormSet R) :=
    ((Fact.out : ParallelTransportContDiff) r s).2 (RealFourSpace × RealFourSpace) (normLtMulNormSet R) (raySmoothDomain R) (potentialAlongRayInversion v.potentialAtInfinity R) (isOpen_normLtMulNormSet R) (isOpen_raySmoothDomain R)
      (fun p hp => mem_raySmoothDomain (Y := p.2.1) (θ := p.2.2) hp.2 hp.1) (contDiffOn_potentialAlongRayInversion hv.contDiff_potentialAtInfinity R)
  have hP : ContDiffOn ℝ ∞ (fun w : RealFourSpace × RealFourSpace => segmentParallelTransport v.potential (w.1 + R • w.2) w.1) (normLtMulNormSet R) := by
    have := ((Fact.out : SegmentTransportProperties) r s univ v.potential isOpen_univ convex_univ hv.contDiff_potential.contDiffOn).2.1
    rw [univ_prod_univ, contDiffOn_univ] at this
    exact (this.comp (by fun_prop : ContDiff ℝ ∞ fun w : RealFourSpace × RealFourSpace => (w.1 + R • w.2, w.1))).contDiffOn
  have hG : ContDiffOn ℝ ∞ (fun w : RealFourSpace × RealFourSpace => v.clutchingMap (w.1 + R • w.2)) (normLtMulNormSet R) :=
    hv.isClutchingMap.1.comp (by fun_prop : ContDiff ℝ ∞ fun w : RealFourSpace × RealFourSpace => w.1 + R • w.2).contDiffOn
      fun w hw => add_smul_ne_zero_of_norm_lt (Y := w.1) (θ := w.2) hw le_rfl
  refine ((hP.mul hG).mul hT).congr fun w hw => ?_
  have hw' : ‖w.1‖ < R * ‖w.2‖ := hw
  rw [transportFromInfinity_eq hv hw']
  congr 1
  exact ((Fact.out : OrderedExponentialProperties) r s _ (continuousOn_potentialAlongRay hv.contDiff_potentialAtInfinity hw')).2.2.1 _ fun σ hσ =>
    potentialAlongRay_eq_potentialAlongRayInversion _ (mem_raySmoothDomain hw' hσ)

theorem contDiffOn_transportFromInfinity [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] {v : TwoChartConnection r s}
    (hv : v.IsSmoothAntiSelfDual) : ContDiffOn ℝ ∞ (fun w : RealFourSpace × RealFourSpace => v.transportFromInfinity w.1 w.2) (univ ×ˢ {0}ᶜ) :=
  contDiffOn_of_locally_contDiffOn fun w hw => ⟨normLtMulNormSet ((‖w.1‖ + 1) / ‖w.2‖), isOpen_normLtMulNormSet _,
    norm_lt_div_norm_mul_norm w.1 hw.2, (contDiffOn_transportFromInfinity_normLtMulNormSet hv _).mono inter_subset_right⟩

end RayTransportFromInfinity
end MonopoleEquations
