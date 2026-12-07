import MonopoleEquations.RoundFourSphere.QuaternionAffineMapNonvanishing
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SimilarityTransformedPotential
variable {r s : ℕ} {c : ℝ → RealFourSpace} {q : ℝ → ℍ} {v : TwoChartConnection r s}

def inversionPullbackPotential (v : TwoChartConnection r s) : GaugePotential r s := pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)
def movingInversionPullbackPotential (v : TwoChartConnection r s) (c : ℝ → RealFourSpace) (q : ℝ → ℍ) (t : ℝ) : GaugePotential r s :=
  pullbackPotential v.potentialAtInfinity (quaternionNegInv ∘ quaternionAffineMap (c t) (q t)) (fderiv ℝ (quaternionNegInv ∘ quaternionAffineMap (c t) (q t)))
def inversionChartTransportInverted (v : TwoChartConnection r s) (c : ℝ → RealFourSpace) (q : ℝ → ℍ) (t : ℝ) : RealFourSpace → GaugeAmbientAlgebra r s := fun y => inversionChartTransport v c q (t, quaternionNegInv y)
def puncturedUnitBall : Set RealFourSpace := {w | w ≠ 0 ∧ ‖w‖ < 1}
theorem isOpen_puncturedUnitBall : IsOpen puncturedUnitBall := isOpen_compl_singleton.inter (isOpen_lt continuous_norm continuous_const)

theorem ne_zero_of_mem_outsideUnitBall {y : RealFourSpace} (hy : y ∈ outsideUnitBall) : y ≠ 0 := by
  intro h; have : (1 : ℝ) < ‖y‖ := hy; rw [h, norm_zero] at this; linarith
theorem mk_quaternionNegInv_mem_timesUnitBall (t : ℝ) {y : RealFourSpace} (hy : y ∈ outsideUnitBall) : (t, quaternionNegInv y) ∈ timesUnitBall :=
  ⟨mem_univ _, by rw [mem_ball_zero_iff, norm_quaternionNegInv]; exact inv_lt_one_of_one_lt₀ hy⟩
theorem quaternionNegInv_mem_outsideUnitBall {w : RealFourSpace} (hw : w ∈ puncturedUnitBall) : quaternionNegInv w ∈ outsideUnitBall := by
  show 1 < ‖quaternionNegInv w‖; rw [norm_quaternionNegInv]; exact (one_lt_inv₀ (norm_pos_iff.2 hw.1)).2 hw.2

theorem continuous_contract {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (u : RealFourSpace) :
    Continuous (fun a : CotangentTensor W => contract u a) := by
  unfold contract; exact continuous_finset_sum _ fun m _ => continuous_const.smul (piLpProj W m).continuous

theorem contDiffOn_inversionPullbackPotential [Fact NegInvPullbackIsConformal] (hv : v.IsSmoothAntiSelfDual) : ContDiffOn ℝ ∞ (inversionPullbackPotential v) {0}ᶜ := by
  have h := ((Fact.out : NegInvPullbackIsConformal) r s v.potentialAtInfinity univ isOpen_univ hv.contDiff_potentialAtInfinity.contDiffOn).2.1
  rw [preimage_univ, ← compl_eq_univ_diff] at h
  exact h

theorem segmentParallelTransport_inversionPullbackPotential [Fact OrderedExponentialProperties] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) (t : ℝ) {y : RealFourSpace} (hy : y ∈ outsideUnitBall) :
    segmentParallelTransport (inversionPullbackPotential v) (quaternionAffineMap (c t) (q t) y) y = inversionChartTransport v c q (t, quaternionNegInv y) := by
  have hy0 := ne_zero_of_mem_outsideUnitBall hy
  rw [segmentParallelTransport_eq_parallelTransport, inversionChartTransport]
  symm
  apply ((Fact.out : OrderedExponentialProperties) r s _ (continuousOn_segmentPotentialIntegrand hv H (mk_quaternionNegInv_mem_timesUnitBall t hy))).2.2.1
  intro σ hσ
  set m := quaternionAffineMap (c t) (q t) y
  have hs := quaternionAffineMap_add_smul_sub_ne_zero H t hy hσ
  have hf : (fun τ => inversionChartSegment c q (τ, (t, quaternionNegInv y))) = fun τ => quaternionNegInv (m + τ • (y - m)) :=
    funext (inversionChartSegment_quaternionNegInv t hy0)
  have hder : deriv (fun τ => inversionChartSegment c q (τ, (t, quaternionNegInv y))) σ =
      fderiv ℝ quaternionNegInv (m + σ • (y - m)) (y - m) := by
    rw [hf]
    have h1 : HasDerivAt (fun τ : ℝ => m + τ • (y - m)) (y - m) σ := by
      simpa using ((hasDerivAt_id σ).smul_const (y - m)).const_add m
    exact (((contDiffAt_quaternionNegInv hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt σ h1).deriv
  show contract (deriv (fun τ => inversionChartSegment c q (τ, (t, quaternionNegInv y))) σ) (v.potentialAtInfinity (inversionChartSegment c q (σ, t, quaternionNegInv y))) = _
  rw [hder, inversionChartSegment_quaternionNegInv t hy0, ← contract_cotangentTensorMap]
  rfl

theorem segmentTransport_mul_clutchingMap [Fact OrderedExponentialProperties] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) (t : ℝ)
    {y : RealFourSpace} (hy : y ∈ outsideUnitBall) :
    segmentTransport v c q (t, y) * v.clutchingMap (quaternionAffineMap (c t) (q t) y) = v.clutchingMap y * inversionChartTransport v c q (t, quaternionNegInv y) := by
  set m := quaternionAffineMap (c t) (q t) y
  have hseg := segment_quaternionAffineMap_subset_compl_zero H t hy
  have hPA := (Fact.out : SegmentTransportProperties) r s univ v.potential isOpen_univ convex_univ hv.contDiff_potential.contDiffOn
  have h1 : segmentParallelTransport v.potential m y = segmentParallelTransport (gaugeTransform Frame.flat v.clutchingMap (inversionPullbackPotential v)) m y := by
    rw [segmentParallelTransport_eq_parallelTransport, segmentParallelTransport_eq_parallelTransport]
    have hc : ContinuousOn (fun σ : ℝ => contract (y - m) (v.potential (m + σ • (y - m)))) (Icc 0 1) :=
      ((continuous_contract _).comp (hv.contDiff_potential.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))).continuousOn
    apply ((Fact.out : OrderedExponentialProperties) r s _ hc).2.2.1
    intro σ hσ
    show contract (y - m) (v.potential (m + σ • (y - m))) = contract (y - m) (gaugeTransform Frame.flat v.clutchingMap (inversionPullbackPotential v) (m + σ • (y - m)))
    rw [hv.potential_eq_gaugeTransform_pullback_of_ne_zero _ (quaternionAffineMap_add_smul_sub_ne_zero H t hy hσ)]
    rfl
  have hcA : ContinuousOn (inversionPullbackPotential v) (segment ℝ m y) := (contDiffOn_inversionPullbackPotential hv).continuousOn.mono hseg
  have h2 := (hPA.2.2.2 (inversionPullbackPotential v) m y hv.contDiff_potential.continuous.continuousOn hcA).2 {0}ᶜ v.clutchingMap
    isOpen_compl_singleton hseg ⟨hv.isClutchingMap.1, hv.isClutchingMap.2⟩
  have hu := Unitary.star_mul_self_of_mem (hv.isClutchingMap.2 m (quaternionAffineMap_ne_zero H t hy))
  show segmentParallelTransport v.potential m y * v.clutchingMap m = _
  rw [h1, h2, segmentParallelTransport_inversionPullbackPotential hv H t hy, mul_assoc, hu, mul_one]

end SimilarityTransformedPotential
end MonopoleEquations
