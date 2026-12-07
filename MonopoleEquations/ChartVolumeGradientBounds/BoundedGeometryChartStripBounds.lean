import MonopoleEquations.ChartVolumeGradientBounds.LiftedChartStandingHypotheses
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.LiftedChartDomain
open MonopoleEquations.BubbleGluing

variable {a : DeformationData} {C₁ : ℝ}

theorem continuous_secondComplexCoord : Continuous secondComplexCoordinate := by
  have : secondComplexCoordinate = fun x : RealFourSpace => ((x 2 : ℝ) : ℂ) + ((x 3 : ℝ) : ℂ) * Complex.I := by
    ext x; apply Complex.ext <;> simp [secondComplexCoordinate, realFourSpaceToComplexPair]
  rw [this]; fun_prop

theorem one_sub_smul_mem_ball {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (1 - r) • ξ ∈ ball (0 : RealFourSpace) 1 := by
  rw [mem_ball_zero_iff] at hξ ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hr.2])]
  have := norm_nonneg ξ
  nlinarith [hr.1, hr.2]

theorem inStrip_and_abs_stripCoord_le_of_boundedGeometryChart (h : StandingHypotheses a C₁) {p : ℝ} {sg : ℝ → ℝ} {x₀ : RealFourSpace} {kv : Prop} {φ : RealFourSpace → RealFourSpace} {e' : Frame}
    (hq : IsBoundedGeometryChart a.constantData p sg x₀ a.constant a.boundConstant kv φ e') {σ : ℝ} (hσ : a.constantData.baseData.deformationTime ≤ σ)
    (hwin : ∀ t ∈ Icc (BubblingData.height x₀ / 2) (2 * BubblingData.height x₀), sg t = σ) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1)
    (j k : ℤ) (h0 : a.InStrip σ j k (secondComplexCoordinate (φ ξ))) (h0' : |a.constantData.stripCoord σ j k (φ ξ)| ≤ 3) :
    a.InStrip σ j k (secondComplexCoordinate x₀) ∧ |a.constantData.stripCoord σ j k x₀| ≤ 3 + 1 / 10 ^ 6 := by
  have hq' := hq
  obtain ⟨q1, q2, -, -, -, -, -, -, -, -, qlast⟩ := hq'
  have Q := qlast σ hσ hwin
  have hl : 0 < a.constantData.baseData.periodScale σ := (h.admissible.baseGeometry.length_bounds_and_period σ hσ).1
  have hmg : 1 ≤ a.constantData.baseData.stripMargin := h.admissible.baseGeometry.threshold_margin_bounds.2.2.1
  have hW : 2 * TubeModelGeometry.arctanSinh 12 / a.constantData.baseData.periodScale σ ≤ π / a.constantData.baseData.periodScale σ - a.constantData.baseData.stripMargin := by
    have := (h.admissible.baseGeometry.coord_collar_eq σ hσ).2
    rwa [mul_comm] at this
  have hZc : ContinuousOn (fun z => (a.constantData.baseData.baseData σ).coord z) a.constantData.gluing.cuspComplement :=
    h.admissible.baseGeometry.contDiffOn_coord.continuousOn.comp (f := fun z : ℂ => (σ, z)) (Continuous.continuousOn (by fun_prop))
      (fun z hz => ⟨mem_univ _, hz⟩)
  have hF : ContinuousOn (fun r : ℝ => ((a.constantData.baseData.baseData σ).coord (secondComplexCoordinate (φ ((1 - r) • ξ)) + a.constantData.gluing.torusLattice j k)).re)
      (Icc 0 1) := by
    refine Complex.continuous_re.comp_continuousOn (hZc.comp ?_ ?_)
    · refine ContinuousOn.add (continuous_secondComplexCoord.comp_continuousOn (q2.continuousOn.comp ?_ ?_)) continuousOn_const
      · exact Continuous.continuousOn (by fun_prop)
      · exact fun r hr => one_sub_smul_mem_ball hξ hr
    · intro r hr
      exact (h.admissible.baseGeometry.lattice_translate_coord_add σ j k _ (isBoundedGeometryChart_oscillation_bounds h hq (one_sub_smul_mem_ball hξ hr)).2.2.2.2.2.2.2.2.2).1
  have hw := abs_lt_and_abs_arsinhTanHalf_le_of_abs_deriv_le (F := fun r : ℝ => ((a.constantData.baseData.baseData σ).coord (secondComplexCoordinate (φ ((1 - r) • ξ)) + a.constantData.gluing.torusLattice j k)).re)
    (n := fun r : ℝ => a.constantData.stripCoord σ j k (φ ((1 - r) • ξ))) hl hW (by linarith) hF (fun _ => rfl) ?_
    (by simpa [DeformationData.InStrip] using h0) (by simpa using h0')
  · simpa [q1, DeformationData.InStrip] using hw
  · intro r hr hs
    obtain ⟨s1, s2⟩ := Q _ (one_sub_smul_mem_ball hξ hr) j k hs
    have hfd := (s1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hqd : HasDerivAt (fun r : ℝ => (1 - r) • ξ) (-ξ) r := by
      have := ((hasDerivAt_id r).const_sub 1).smul_const ξ
      simpa using this
    have hcomp : HasDerivAt (fun r : ℝ => a.constantData.stripCoord σ j k (φ ((1 - r) • ξ)))
        (fderiv ℝ (a.constantData.stripCoord σ j k ∘ φ) ((1 - r) • ξ) (-ξ)) r :=
      HasFDerivAt.comp_hasDerivAt (l := a.constantData.stripCoord σ j k ∘ φ) (f := fun r : ℝ => (1 - r) • ξ) r hfd hqd
    refine ⟨_, hcomp, ?_⟩
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_neg]
    have hn : ‖ξ‖ ≤ 1 := (mem_ball_zero_iff.1 hξ).le
    calc _ ≤ 1 / 10 ^ 6 * (1 : ℝ) := by gcongr
      _ = _ := by ring

theorem geometricHeight_le_of_boundedGeometryChart (h : StandingHypotheses a C₁) {s : ℝ} {x : RealFourSpace} (hx : x ∈ a.innerRegion) {kv : Prop} {φ : RealFourSpace → RealFourSpace} {e' : Frame}
    (hq : IsBoundedGeometryChart a.constantData (DeformationData.widthParameter s) (a.schedule s) (a.pathGeometricChart s x) a.constant a.boundConstant kv φ e') {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1)
    (hh : a.geometricHeight (DeformationData.widthParameter s) (φ ξ) ≤ 3) : a.geometricHeight (DeformationData.widthParameter s) (a.pathGeometricChart s x) ≤ 39 / 10 := by
  obtain ⟨o1, o2, o3, -, -, o6, o7, o8, -, o10⟩ := isBoundedGeometryChart_oscillation_bounds h hq hξ
  have hXM := shiftedHeight_le_widthAt_of_isBoundedGeometryChart h hx hq hξ
  have h1 := ((h.geometric_chart_properties s).2 x hx).2
  have hb1 : 0 ≤ a.constantData.baseDepth (φ ξ) := (h.admissible.lowest_order_estimate.2.2.2 _ o10).2.1
  have hb0 : 0 ≤ a.constantData.baseDepth (a.pathGeometricChart s x) := by
    have := (isBoundedGeometryChart_oscillation_bounds h hq (mem_ball_self one_pos)).2.2.2.2.2.2.2.2.2
    rw [hq.1] at this
    exact (h.admissible.lowest_order_estimate.2.2.2 _ this).2.1
  unfold BubblingData.shiftedHeight at hXM h1
  set a₀ := BubblingData.height (a.pathGeometricChart s x)
  set a₁ := BubblingData.height (φ ξ)
  set M₀ := a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x)
  set M₁ := a.constantData.widthAt (DeformationData.widthParameter s) (φ ξ)
  have hp := Real.pi_pos
  have hp' := Real.pi_lt_d2
  have e0 : π * a₀ / (2 * M₀) = π / 2 * (a₀ / M₀) := by field_simp
  have e1 : π * a₁ / (2 * M₁) = π / 2 * (a₁ / M₁) := by field_simp
  have r0 : a₀ / M₀ ≤ 1 / 2 := by rw [div_le_iff₀ o7]; linarith
  have r1 : a₁ / M₁ ≤ 1 / 2 + 1 / 10 ^ 5 := by rw [div_le_iff₀ o6]; linarith
  have r0p : 0 < a₀ / M₀ := div_pos o2 o7
  have r1p : 0 < a₁ / M₁ := div_pos o1 o6
  have r01 : a₁ / M₁ ≤ 101 / 100 * (a₀ / M₀) := by
    rw [div_le_iff₀ o6]
    have e : a₀ = a₀ / M₀ * M₀ := by field_simp
    have := mul_nonneg r0p.le (sub_nonneg.2 o8)
    nlinarith
  unfold DeformationData.geometricHeight at hh ⊢
  refine neg_log_tan_le_of_neg_log_tan_le (w₁ := π * a₁ / (2 * M₁)) ?_ ?_ ?_ ?_ ?_ hh
  · rw [e0]; positivity
  · rw [e0]; nlinarith
  · rw [e1]; positivity
  · rw [e1]; nlinarith
  · rw [e0, e1]; nlinarith

end MonopoleEquations.LiftedChartDomain
