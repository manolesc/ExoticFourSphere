import MonopoleEquations.RoundFourSphere.ClutchingConjugateDecayEstimates
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ClutchingConjugateDecay
variable {r s : ℕ}

theorem segmentParallelTransport_mem_unitary [Fact SegmentTransportProperties] (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) (x y : RealFourSpace) :
    segmentParallelTransport v.potential x y ∈ unitary (GaugeAmbientAlgebra r s) :=
  (((Fact.out : SegmentTransportProperties) r s univ v.potential isOpen_univ convex_univ hv.contDiff_potential.contDiffOn).1 x (mem_univ _) y
    (mem_univ _)).1

theorem segmentParallelTransport_eq_of_symmetry [Fact SegmentTransportProperties] [Fact SimilarityPullbackLaws] (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) {c : RealFourSpace} {h : ℍ}
    {k : RealFourSpace → GaugeAmbientAlgebra r s} (hk : IsSmoothUnitaryOn k univ) (hA : v.potential = gaugeTransform Frame.flat k (pullbackSimilarity v.potential c h))
    (x y : RealFourSpace) : segmentParallelTransport v.potential x y = k y * segmentParallelTransport v.potential (quaternionAffineMap c h x) (quaternionAffineMap c h y) * star (k x) := by
  have hsm : ContDiffOn ℝ ∞ (pullbackSimilarity v.potential c h) univ := by
    simpa using (((Fact.out : SimilarityPullbackLaws) r s v.potential c h).2.2.2.1 univ isOpen_univ hv.contDiff_potential.contDiffOn).1
  have hp := (((Fact.out : SegmentTransportProperties) r s univ v.potential isOpen_univ convex_univ hv.contDiff_potential.contDiffOn).2.2.2
    (pullbackSimilarity v.potential c h) x y hv.contDiff_potential.continuous.continuousOn (hsm.continuousOn.mono (subset_univ _))).2
    univ k isOpen_univ (subset_univ _) hk
  conv_lhs => rw [hA]
  rw [hp, ((Fact.out : SimilarityPullbackLaws) r s v.potential c h).1 x y]

theorem clutchingConjugate_add_smul_eq [Fact SegmentTransportProperties] [Fact SimilarityPullbackLaws] (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) {c : RealFourSpace} {h : ℍ}
    {k : RealFourSpace → GaugeAmbientAlgebra r s} (hk : IsSmoothUnitaryOn k univ) (hA : v.potential = gaugeTransform Frame.flat k (pullbackSimilarity v.potential c h))
    (Y θ : RealFourSpace) (R : ℝ) : clutchingConjugate v k c h (Y + R • θ) =
      star (segmentParallelTransport v.potential (Y + R • θ) Y * v.clutchingMap (Y + R • θ)) * k Y *
        (segmentParallelTransport v.potential (quaternionAffineMap c h Y + R • leftRightMulCLM h 1 θ) (quaternionAffineMap c h Y) * v.clutchingMap (quaternionAffineMap c h Y + R • leftRightMulCLM h 1 θ)) := by
  have hm : quaternionAffineMap c h (Y + R • θ) = quaternionAffineMap c h Y + R • leftRightMulCLM h 1 θ := by
    simp [quaternionAffineMap, map_add, map_smul, add_assoc]
  rw [← hm]
  have hpu := Unitary.star_mul_self_of_mem (segmentParallelTransport_mem_unitary v hv (quaternionAffineMap c h (Y + R • θ)) (quaternionAffineMap c h Y))
  have hku := Unitary.star_mul_self_of_mem (hk.mem_unitary Y (mem_univ _))
  rw [segmentParallelTransport_eq_of_symmetry v hv hk hA (Y + R • θ) Y]
  simp only [clutchingConjugate, star_mul, star_star, mul_assoc]
  rw [← mul_assoc (star (k Y)) (k Y), hku, one_mul, ← mul_assoc (star (segmentParallelTransport _ _ _)), hpu, one_mul]

theorem tendsto_clutchingConjugate_along_ray [Fact FramingAtInfinityProperties] [Fact SegmentTransportProperties] [Fact SimilarityPullbackLaws] (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) {c : RealFourSpace} {h : ℍ}
    (hh : ‖h‖ = 1) {k : RealFourSpace → GaugeAmbientAlgebra r s} (hk : IsSmoothUnitaryOn k univ)
    (hA : v.potential = gaugeTransform Frame.flat k (pullbackSimilarity v.potential c h)) (Y θ : RealFourSpace) (hθ : ‖θ‖ = 1) :
    Tendsto (fun R : ℝ => clutchingConjugate v k c h (Y + R • θ)) atTop
      (𝓝 (star (v.transportFromInfinity Y θ) * k Y * v.transportFromInfinity (quaternionAffineMap c h Y) (leftRightMulCLM h 1 θ))) := by
  have hθ0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have hL0 : leftRightMulCLM h 1 θ ≠ 0 := by
    intro h0; have := norm_leftRightMulCLM_apply h 1 θ; rw [h0] at this; simp [hh, hθ] at this
  have l1 := (((Fact.out : FramingAtInfinityProperties) r s v hv).1 Y θ hθ0).2.1
  have l2 := (((Fact.out : FramingAtInfinityProperties) r s v hv).1 (quaternionAffineMap c h Y) (leftRightMulCLM h 1 θ) hL0).2.1
  have l1' := ((GaugeAlgebraBracketFormulas.starCLM (r := r) (s := s)).continuous.tendsto (v.transportFromInfinity Y θ)).comp l1
  have := (l1'.mul_const (k Y)).mul l2
  exact this.congr fun R => (clutchingConjugate_add_smul_eq v hv hk hA Y θ R).symm

theorem transportFromInfinity_eq_of_symmetry [Fact FramingAtInfinityProperties] [Fact SegmentTransportProperties] [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] [Fact NegInvPullbackIsConformal] [Fact FactorwiseNormalizeIsSmoothRetraction]
    (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) {c : RealFourSpace} {h : ℍ} (hh : ‖h‖ = 1) {k : RealFourSpace → GaugeAmbientAlgebra r s}
    (hk : IsSmoothUnitaryOn k univ) (hA : v.potential = gaugeTransform Frame.flat k (pullbackSimilarity v.potential c h))
    (h0 : ∀ θ : RealFourSpace, ‖θ‖ = 1 → v.transportFromInfinity 0 θ = k 0 * v.transportFromInfinity c (leftRightMulCLM h 1 θ)) (Y θ : RealFourSpace) (hθ : ‖θ‖ = 1) :
    v.transportFromInfinity Y θ = k Y * v.transportFromInfinity (quaternionAffineMap c h Y) (leftRightMulCLM h 1 θ) := by
  have hθ0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have hL0 : leftRightMulCLM h 1 θ ≠ 0 := by
    intro h0; have := norm_leftRightMulCLM_apply h 1 θ; rw [h0] at this; simp [hh, hθ] at this
  have LY := tendsto_clutchingConjugate_along_ray v hv hh hk hA Y θ hθ
  have L0 := tendsto_clutchingConjugate_along_ray v hv hh hk hA 0 θ hθ
  simp only [zero_add] at L0
  have hc0 : quaternionAffineMap c h 0 = c := by simp [quaternionAffineMap]
  rw [hc0, h0 θ hθ] at L0
  have hd := tendsto_clutchingConjugate_add_sub_along_ray v hv hh hk hA Y θ hθ
  have hJ := tendsto_nhds_unique (LY.sub L0) hd
  have hi' := (((Fact.out : FramingAtInfinityProperties) r s v hv).1 c (leftRightMulCLM h 1 θ) hL0).1
  have hk0 := hk.mem_unitary 0 (mem_univ _)
  have hJ0 : star (k 0 * v.transportFromInfinity c (leftRightMulCLM h 1 θ)) * k 0 * v.transportFromInfinity c (leftRightMulCLM h 1 θ) = 1 := by
    rw [star_mul, mul_assoc (star _) (star (k 0)) (k 0), Unitary.star_mul_self_of_mem hk0, mul_one,
      Unitary.star_mul_self_of_mem hi']
  rw [hJ0, sub_eq_zero] at hJ
  have hiY := (((Fact.out : FramingAtInfinityProperties) r s v hv).1 Y θ hθ0).1
  calc v.transportFromInfinity Y θ = v.transportFromInfinity Y θ * (star (v.transportFromInfinity Y θ) * k Y * v.transportFromInfinity (quaternionAffineMap c h Y) (leftRightMulCLM h 1 θ)) := by
        rw [hJ, mul_one]
    _ = k Y * v.transportFromInfinity (quaternionAffineMap c h Y) (leftRightMulCLM h 1 θ) := by
        rw [← mul_assoc, ← mul_assoc, Unitary.mul_star_self_of_mem hiY, one_mul]

end ClutchingConjugateDecay
end MonopoleEquations
