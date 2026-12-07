import MonopoleEquations.RoundFourSphere.TransformedConnectionAntiSelfDual
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SimilarityTransformedPotential
variable {r s : ℕ} {c : ℝ → RealFourSpace} {q : ℝ → ℍ} {v : TwoChartConnection r s}

theorem tendsto_norm_add_smul_atTop (Y θ : RealFourSpace) (hθ : θ ≠ 0) :
    Tendsto (fun R : ℝ => ‖Y + R • θ‖) atTop atTop := by
  have hθp : 0 < ‖θ‖ := norm_pos_iff.2 hθ
  have h1 : Tendsto (fun R : ℝ => id R * ‖θ‖ + -‖Y‖) atTop atTop :=
    (Tendsto.atTop_mul_const hθp tendsto_id).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_ge_atTop 0] with R hR
  have h2 := norm_add_le (Y + R • θ) (-Y)
  rw [add_neg_cancel_comm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, norm_neg] at h2
  simp only [id]; linarith

theorem tendsto_quaternionNegInv_add_smul_atTop (Y θ : RealFourSpace) (hθ : θ ≠ 0) :
    Tendsto (fun R : ℝ => quaternionNegInv (Y + R • θ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_quaternionNegInv]
  exact tendsto_inv_atTop_zero.comp (tendsto_norm_add_smul_atTop Y θ hθ)

theorem transformedConnection_transportFromInfinity [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] [Fact CurvatureGaugeCovariant]
    [Fact FieldStrengthPullbackNaturality] [Fact SimilarityPullbackLaws] [Fact FramingAtInfinityProperties] (hv : v.IsSmoothAntiSelfDual) (H : IsSmallSmoothPath c q) (t : ℝ) (Y θ : RealFourSpace)
    (hθ : θ ≠ 0) :
    (transformedConnection v c q t).transportFromInfinity Y θ = segmentTransport v c q (t, Y) * v.transportFromInfinity (quaternionAffineMap (c t) (q t) Y) (leftRightMulCLM (q t) 1 θ) := by
  set m := quaternionAffineMap (c t) (q t)
  have hq0 : q t ≠ 0 := by
    intro h; have := (H.norm_lt_quarter t).2; rw [h, zero_sub, norm_neg, norm_one] at this; norm_num at this
  have hθ' : leftRightMulCLM (q t) 1 θ ≠ 0 := by
    rw [← norm_pos_iff, norm_leftRightMulCLM_one]; exact mul_pos (norm_pos_iff.2 hq0) (norm_pos_iff.2 hθ)
  have hVx := (((Fact.out : FramingAtInfinityProperties) r s v hv).1 (m Y) (leftRightMulCLM (q t) 1 θ) hθ').2.1
  have hU1c : ContinuousAt (inversionChartTransport v c q) (t, 0) :=
    (contDiffOn_inversionChartTransport hv H).continuousOn.continuousAt (isOpen_timesUnitBall.mem_nhds ⟨mem_univ _, by simp⟩)
  have hU1t : Tendsto (fun R : ℝ => star (inversionChartTransport v c q (t, quaternionNegInv (Y + R • θ)))) atTop (𝓝 1) := by
    have h := hU1c.tendsto.comp (tendsto_const_nhds.prodMk_nhds (tendsto_quaternionNegInv_add_smul_atTop Y θ hθ))
    rw [inversionChartTransport_zero] at h
    have h' := (continuous_star.tendsto (1 : GaugeAmbientAlgebra r s)).comp h
    rw [star_one] at h'
    exact h'
  have hlim := (tendsto_const_nhds (x := segmentTransport v c q (t, Y))).mul hVx |>.mul hU1t
  rw [mul_one] at hlim
  have hPc : Continuous (pullbackSimilarity v.potential (c t) (q t)) := by
    have e : pullbackSimilarity v.potential (c t) (q t) = (fun z : ℝ × RealFourSpace => pullbackSimilarity v.potential (c z.1) (q z.1) z.2) ∘
      (fun y => (t, y)) := rfl
    rw [e]; exact ((contDiff_pullbackSimilarity_uncurry hv H).comp (contDiff_const.prodMk contDiff_id)).continuous
  have hPA := (Fact.out : SegmentTransportProperties) r s univ v.potential isOpen_univ convex_univ hv.contDiff_potential.contDiffOn
  have hev : ∀ᶠ R : ℝ in atTop, segmentParallelTransport (transformedPotential v c q t) (Y + R • θ) Y * v.clutchingMap (Y + R • θ) =
      segmentTransport v c q (t, Y) * (segmentParallelTransport v.potential (m Y + R • leftRightMulCLM (q t) 1 θ) (m Y) * v.clutchingMap (m Y + R • leftRightMulCLM (q t) 1 θ)) *
        star (inversionChartTransport v c q (t, quaternionNegInv (Y + R • θ))) := by
    filter_upwards [(tendsto_norm_add_smul_atTop Y θ hθ).eventually_gt_atTop 1] with R hR
    set x := Y + R • θ with hxdef
    have hx : x ∈ outsideUnitBall := hR
    have ha := (hPA.2.2.2 (pullbackSimilarity v.potential (c t) (q t)) x Y hv.contDiff_potential.continuous.continuousOn
      hPc.continuousOn).2 univ (fun y => segmentTransport v c q (t, y)) isOpen_univ (subset_univ _) (isSmoothUnitaryOn_segmentTransport hv H t univ)
    have hb := ((Fact.out : SimilarityPullbackLaws) r s v.potential (c t) (q t)).1 x Y
    have hmx : m x = m Y + R • leftRightMulCLM (q t) 1 θ := by
      simp only [m, quaternionAffineMap, hxdef, map_add, map_smul]; abel
    have htr := segmentTransport_mul_clutchingMap hv H t hx
    have hu0 : segmentTransport v c q (t, x) ∈ unitary (GaugeAmbientAlgebra r s) := segmentParallelTransport_mem_unitary hv _ _
    have hu1 := inversionChartTransport_mem_unitary hv H (mk_quaternionNegInv_mem_timesUnitBall t hx)
    have hc : star (segmentTransport v c q (t, x)) * v.clutchingMap x = v.clutchingMap (m x) * star (inversionChartTransport v c q (t, quaternionNegInv x)) := by
      calc star (segmentTransport v c q (t, x)) * v.clutchingMap x = star (segmentTransport v c q (t, x)) * v.clutchingMap x *
            (inversionChartTransport v c q (t, quaternionNegInv x) * star (inversionChartTransport v c q (t, quaternionNegInv x))) := by
            rw [Unitary.mul_star_self_of_mem hu1, mul_one]
        _ = star (segmentTransport v c q (t, x)) * (v.clutchingMap x * inversionChartTransport v c q (t, quaternionNegInv x)) * star (inversionChartTransport v c q (t, quaternionNegInv x)) := by
            simp only [mul_assoc]
        _ = star (segmentTransport v c q (t, x)) * (segmentTransport v c q (t, x) * v.clutchingMap (m x)) * star (inversionChartTransport v c q (t, quaternionNegInv x)) := by
            rw [htr]
        _ = v.clutchingMap (m x) * star (inversionChartTransport v c q (t, quaternionNegInv x)) := by
            rw [← mul_assoc (star _), Unitary.star_mul_self_of_mem hu0, one_mul]
    show segmentParallelTransport (gaugeTransform Frame.flat (fun y => segmentTransport v c q (t, y)) (pullbackSimilarity v.potential (c t) (q t))) x Y * v.clutchingMap x = _
    rw [ha, hb, mul_assoc, hc, ← hmx]
    simp only [mul_assoc]
    rfl
  show limUnder atTop (fun R : ℝ => segmentParallelTransport (transformedPotential v c q t) (Y + R • θ) Y * v.clutchingMap (Y + R • θ)) = _
  exact (hlim.congr' (hev.mono fun R h => h.symm)).limUnder_eq

end SimilarityTransformedPotential
end MonopoleEquations
