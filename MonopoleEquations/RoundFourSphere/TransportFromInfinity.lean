import MonopoleEquations.RoundFourSphere.RayTransportReparametrization
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RayTransportFromInfinity
variable {r s : ℕ}

theorem tendsto_transport_ray_and_mem_unitary [Fact OrderedExponentialProperties] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {Y θ : RealFourSpace} {R : ℝ}
    (hR : ‖Y‖ < R * ‖θ‖) :
    Tendsto (fun R' : ℝ => segmentParallelTransport v.potential (Y + R' • θ) Y * v.clutchingMap (Y + R' • θ)) atTop
      (𝓝 (segmentParallelTransport v.potential (Y + R • θ) Y * v.clutchingMap (Y + R • θ) * parallelTransport (potentialAlongRay v.potentialAtInfinity Y θ R))) ∧
    segmentParallelTransport v.potential (Y + R • θ) Y * v.clutchingMap (Y + R • θ) * parallelTransport (potentialAlongRay v.potentialAtInfinity Y θ R) ∈ unitary (GaugeAmbientAlgebra r s) := by
  have hRp := pos_of_norm_lt_mul_norm hR
  obtain ⟨T, hT⟩ := ((Fact.out : OrderedExponentialProperties) r s _ (continuousOn_potentialAlongRay hv.contDiff_potentialAtInfinity hR)).1
  have H := ((Fact.out : OrderedExponentialProperties) r s _ (continuousOn_potentialAlongRay hv.contDiff_potentialAtInfinity hR)).2.1 T hT
  rw [H.1]
  refine ⟨?_, ?_⟩
  · have ev : ∀ᶠ R' in atTop, segmentParallelTransport v.potential (Y + R • θ) Y * v.clutchingMap (Y + R • θ) * T 1 * star (T (R / R')) =
        segmentParallelTransport v.potential (Y + R' • θ) Y * v.clutchingMap (Y + R' • θ) := by
      filter_upwards [eventually_ge_atTop R] with R' hR'
      have hl := segmentParallelTransport_mul_of_collinear hv.contDiff_potential Y θ R' R 0
      simp only [zero_smul, add_zero] at hl
      have hu : star (v.clutchingMap (Y + R' • θ)) * v.clutchingMap (Y + R' • θ) = 1 :=
        Unitary.star_mul_self_of_mem (hv.isClutchingMap.2 _ (add_smul_ne_zero_of_norm_lt hR hR'))
      rw [← hl, segmentParallelTransport_ray_eq hv hR hR' T hT]
      simp only [mul_assoc, hu, mul_one]
    have hT0 : ContinuousWithinAt T (Icc 0 1) 0 :=
      (hT.2 0 ⟨le_rfl, zero_le_one⟩).continuousWithinAt
    have hlim : Tendsto (fun R' : ℝ => R / R') atTop (𝓝[Icc 0 1] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
      filter_upwards [eventually_ge_atTop R] with R' h
      exact ⟨div_nonneg hRp.le (hRp.le.trans h), div_le_one_of_le₀ h (hRp.le.trans h)⟩
    have h1 := (continuous_star.tendsto _).comp (hT0.tendsto.comp hlim)
    rw [hT.1, star_one] at h1
    have h2 := (tendsto_const_nhds (x := segmentParallelTransport v.potential (Y + R • θ) Y * v.clutchingMap (Y + R • θ) * T 1)).mul h1
    rw [mul_one] at h2
    exact h2.congr' ev
  · exact mul_mem (mul_mem (segmentParallelTransport_mem_unitary hv.contDiff_potential _ _) (hv.isClutchingMap.2 _ (add_smul_ne_zero_of_norm_lt hR le_rfl)))
      (H.2.1 1 ⟨zero_le_one, le_rfl⟩)

theorem transportFromInfinity_eq [Fact OrderedExponentialProperties] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {Y θ : RealFourSpace} {R : ℝ}
    (hR : ‖Y‖ < R * ‖θ‖) :
    v.transportFromInfinity Y θ = segmentParallelTransport v.potential (Y + R • θ) Y * v.clutchingMap (Y + R • θ) * parallelTransport (potentialAlongRay v.potentialAtInfinity Y θ R) :=
  (tendsto_transport_ray_and_mem_unitary hv hR).1.limUnder_eq

theorem norm_lt_div_norm_mul_norm (Y : RealFourSpace) {θ : RealFourSpace} (hθ : θ ≠ 0) : ‖Y‖ < (‖Y‖ + 1) / ‖θ‖ * ‖θ‖ := by
  rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 hθ)]; linarith

theorem tendsto_transportFromInfinity [Fact OrderedExponentialProperties] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {Y θ : RealFourSpace}
    (hθ : θ ≠ 0) :
    Tendsto (fun R : ℝ => segmentParallelTransport v.potential (Y + R • θ) Y * v.clutchingMap (Y + R • θ)) atTop (𝓝 (v.transportFromInfinity Y θ)) := by
  rw [transportFromInfinity_eq hv (norm_lt_div_norm_mul_norm Y hθ)]; exact (tendsto_transport_ray_and_mem_unitary hv (norm_lt_div_norm_mul_norm Y hθ)).1

theorem transportFromInfinity_mem_unitary [Fact OrderedExponentialProperties] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {Y θ : RealFourSpace}
    (hθ : θ ≠ 0) : v.transportFromInfinity Y θ ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [transportFromInfinity_eq hv (norm_lt_div_norm_mul_norm Y hθ)]; exact (tendsto_transport_ray_and_mem_unitary hv (norm_lt_div_norm_mul_norm Y hθ)).2

theorem transportFromInfinity_smul_of_pos [Fact OrderedExponentialProperties] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {Y θ : RealFourSpace}
    (hθ : θ ≠ 0) {c : ℝ} (hc : 0 < c) : v.transportFromInfinity Y (c • θ) = v.transportFromInfinity Y θ := by
  have h : Tendsto (fun R : ℝ => segmentParallelTransport v.potential (Y + R • (c • θ)) Y * v.clutchingMap (Y + R • (c • θ))) atTop
      (𝓝 (v.transportFromInfinity Y θ)) := by
    have := (tendsto_transportFromInfinity hv (Y := Y) hθ).comp (tendsto_id.atTop_mul_const hc)
    refine this.congr fun R => ?_
    simp only [Function.comp, id, smul_smul]
  exact h.limUnder_eq

theorem transportFromInfinity_eq_transport_mul [Fact OrderedExponentialProperties] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {Y θ : RealFourSpace}
    (hθ : θ ≠ 0) (ρ : ℝ) : v.transportFromInfinity Y θ = segmentParallelTransport v.potential (Y + ρ • θ) Y * v.transportFromInfinity (Y + ρ • θ) θ := by
  have h1 := (tendsto_const_nhds (x := segmentParallelTransport v.potential (Y + ρ • θ) Y)).mul (tendsto_transportFromInfinity hv (Y := Y + ρ • θ) hθ)
  have h2 : Tendsto (fun R : ℝ => segmentParallelTransport v.potential (Y + (ρ + R) • θ) Y * v.clutchingMap (Y + (ρ + R) • θ)) atTop
      (𝓝 (v.transportFromInfinity Y θ)) :=
    (tendsto_transportFromInfinity hv (Y := Y) hθ).comp (tendsto_atTop_add_const_left _ ρ tendsto_id)
  refine tendsto_nhds_unique h2 (h1.congr fun R => ?_)
  have e : Y + ρ • θ + R • θ = Y + (ρ + R) • θ := by rw [add_smul, add_assoc]
  have hl := segmentParallelTransport_mul_of_collinear hv.contDiff_potential Y θ (ρ + R) ρ 0
  simp only [zero_smul, add_zero] at hl
  rw [e, ← mul_assoc, hl]

theorem transportFromInfinity_self [Fact OrderedExponentialProperties] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {y : RealFourSpace}
    (hy : y ≠ 0) : v.transportFromInfinity y y = v.clutchingMap y * segmentParallelTransport v.potentialAtInfinity 0 (quaternionNegInv y) := by
  have h1 := transportFromInfinity_eq_transport_mul hv (Y := y) hy (-1)
  have e0 : y + (-1 : ℝ) • y = 0 := by simp
  rw [e0] at h1
  have hR : ‖(0 : RealFourSpace)‖ < 1 * ‖y‖ := by simpa using hy
  rw [h1, transportFromInfinity_eq hv hR]
  have e1 : (0 : RealFourSpace) + (1 : ℝ) • y = y := by simp
  rw [e1]
  have hl := segmentParallelTransport_mul_of_collinear hv.contDiff_potential 0 y 1 0 1
  have hxx : segmentParallelTransport v.potential y y = 1 :=
    (((Fact.out : SegmentTransportProperties) r s univ v.potential isOpen_univ convex_univ hv.contDiff_potential.contDiffOn).1 y trivial y
      trivial).2.2.1
  simp only [zero_smul, add_zero, one_smul, zero_add] at hl
  rw [hxx] at hl
  have hray : rayInChartAtInfinity 0 y 1 = fun τ => τ • quaternionNegInv y := funext fun τ => by rw [rayInChartAtInfinity_eq]; simp
  have htrc : parallelTransport (potentialAlongRay v.potentialAtInfinity 0 y 1) = segmentParallelTransport v.potentialAtInfinity 0 (quaternionNegInv y) := by
    rw [segmentParallelTransport_eq_parallelTransport]
    congr 1
    funext τ
    have hd : deriv (fun τ : ℝ => τ • quaternionNegInv y) τ = quaternionNegInv y := by
      simpa using ((hasDerivAt_id' τ).smul_const (quaternionNegInv y)).deriv
    simp only [potentialAlongRay, hray, hd, sub_zero, zero_add]
  rw [← mul_assoc, ← mul_assoc, hl, one_mul, htrc]

theorem tendsto_quaternionNegInv_ray [Fact NegInvPullbackIsConformal] {Y θ : RealFourSpace} (hθ : θ ≠ 0) :
    Tendsto (fun R : ℝ => quaternionNegInv (Y + R • θ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun R : ℝ => ‖Y + R • θ‖) atTop atTop := by
    have hlin : Tendsto (fun R : ℝ => R * ‖θ‖ + -‖Y‖) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const (norm_pos_iff.2 hθ))
    refine tendsto_atTop_mono' _ ?_ hlin
    filter_upwards [eventually_ge_atTop 0] with R hR
    have := norm_sub_norm_le (R • θ) (-Y)
    rw [sub_neg_eq_add, norm_neg, add_comm, norm_smul, Real.norm_of_nonneg hR] at this
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hn.inv_tendsto_atTop.congr fun R => ?_
  simp [(contDiffOn_quaternionNegInv_and_involutive.2 _).2]

theorem transportFromInfinity_of_basedIsomorphism [Fact OrderedExponentialProperties] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] {v v' : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual)
    {h0 h1 : RealFourSpace → GaugeAmbientAlgebra r s} (hI : v.BasedIsomorphism v' h0 h1) {Y θ : RealFourSpace} (hθ : θ ≠ 0) :
    v'.transportFromInfinity Y θ = h0 Y * v.transportFromInfinity Y θ := by
  have hc1 : Continuous h1 := (contDiffOn_univ.1 hI.isSmoothUnitaryOn_chartOne.contDiffOn).continuous
  have hh1 : Tendsto (fun R : ℝ => star (h1 (quaternionNegInv (Y + R • θ)))) atTop (𝓝 1) := by
    have := (continuous_star.tendsto _).comp ((hc1.tendsto 0).comp (tendsto_quaternionNegInv_ray (Y := Y) hθ))
    rwa [hI.chartOne_apply_zero, star_one] at this
  have hlim := ((tendsto_const_nhds (x := h0 Y)).mul (tendsto_transportFromInfinity hv (Y := Y) hθ)).mul hh1
  rw [mul_one] at hlim
  refine Tendsto.limUnder_eq (hlim.congr' ?_)
  filter_upwards [eventually_ge_atTop ((‖Y‖ + 1) / ‖θ‖)] with R hR
  have hx := add_smul_ne_zero_of_norm_lt (norm_lt_div_norm_mul_norm Y hθ) hR
  have P := (Fact.out : SegmentTransportProperties) r s univ v.potential isOpen_univ convex_univ hv.contDiff_potential.contDiffOn
  have hp : segmentParallelTransport v'.potential (Y + R • θ) Y = h0 Y * segmentParallelTransport v.potential (Y + R • θ) Y * star (h0 (Y + R • θ)) := by
    rw [hI.potential_eq]
    exact (P.2.2.2 v.potential (Y + R • θ) Y hv.contDiff_potential.continuous.continuousOn
      hv.contDiff_potential.continuous.continuousOn).2 univ h0 isOpen_univ (subset_univ _) hI.isSmoothUnitaryOn_chartZero
  have hg : v'.clutchingMap (Y + R • θ) = h0 (Y + R • θ) * v.clutchingMap (Y + R • θ) * star (h1 (quaternionNegInv (Y + R • θ))) := by
    rw [hI.clutchingMap_eq _ hx, mul_assoc, Unitary.mul_star_self_of_mem (hI.isSmoothUnitaryOn_chartOne.mem_unitary _ trivial), mul_one]
  show h0 Y * (segmentParallelTransport v.potential (Y + R • θ) Y * v.clutchingMap (Y + R • θ)) * star (h1 (quaternionNegInv (Y + R • θ))) =
    segmentParallelTransport v'.potential (Y + R • θ) Y * v'.clutchingMap (Y + R • θ)
  rw [hp, hg]
  simp only [mul_assoc]
  rw [← mul_assoc (star (h0 (Y + R • θ))) (h0 (Y + R • θ)),
    Unitary.star_mul_self_of_mem (hI.isSmoothUnitaryOn_chartZero.mem_unitary _ trivial), one_mul]

end RayTransportFromInfinity
end MonopoleEquations
