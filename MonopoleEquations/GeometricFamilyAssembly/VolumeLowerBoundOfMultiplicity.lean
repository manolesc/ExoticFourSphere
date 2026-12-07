import MonopoleEquations.GeometricFamilyAssembly.LocalDiffeomorphCoveringDensity
open scoped ContDiff Topology Manifold ENNReal
open Set MeasureTheory Metric
noncomputable section
namespace MonopoleEquations

theorem volumeLowerBoundOfMultiplicity_holds [Fact LinkEquivalenceAdaptedLocalIsometryProperties] : VolumeLowerBoundOfMultiplicity := by
  intro C m
  set c : ℝ := (24 * |C| ^ 4 + 1)⁻¹ with hcdef
  set μB : ℝ≥0∞ := volume (ball (0 : RealFourSpace) 1) with hμB
  have hμpos : 0 < μB := measure_ball_pos _ _ one_pos
  have hμfin : μB ≠ ⊤ := measure_ball_lt_top.ne
  have hc : 0 < c := by positivity
  have hμr : 0 < μB.toReal := ENNReal.toReal_pos hμpos.ne' hμfin
  have hm1 : 0 < |m| + 1 := by positivity
  refine ⟨c * (μB.toReal / (|m| + 1)), by positivity, ?_⟩
  intro X _ _ _ _ _ ι F Ω s ψ e n hAd hFB hM hnm
  have L := (inferInstance : Fact LinkEquivalenceAdaptedLocalIsometryProperties).out F Ω
  have hloc : ∀ x ∈ ball (0 : RealFourSpace) 1, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ ψ x :=
    L.2.2.2.2.2.2.1 s _ ψ e hAd
  obtain ⟨Φ, hΦψ, hΦB⟩ := FrameCarryingCovering.exists_partialHomeomorph_cover_of_isLocalDiffeomorphAt ⟨0, mem_ball_self one_pos⟩ hloc
  have hS := FrameCarryingCovering.hasMeasurableSections_of_subset_iUnion_source Φ hΦψ hΦB
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have h := hM (ψ 0)
      rw [h0, Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero] at h
      have h0m : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 ∩ ψ ⁻¹' {ψ 0} := ⟨mem_ball_self one_pos, rfl⟩
      rw [h] at h0m
      exact h0m.elim
    · exact h0
  obtain ⟨D, hD, hcov⟩ := FrameCarryingCovering.exists_injOn_cover_of_encard_fiber_le measurableSet_ball hS n hM
  obtain ⟨j, hj⟩ := FrameCarryingCovering.exists_measure_le_mul_of_subset_biUnion (μ := volume) D hn hcov
  refine ⟨ball 0 1, D j, ψ, e, hAd, (hD j).2.1, (hD j).1, (hD j).2.2, ?_⟩
  have hint : ENNReal.ofReal c * volume (D j) ≤ ∫⁻ x in D j, ENNReal.ofReal (e.volumeDensity x) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' (hD j).2.1 fun x hx => ENNReal.ofReal_le_ofReal ?_
    have hxb := (hD j).1 hx
    have h0 := (hFB x hxb).2 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at h0
    exact FrameCarryingCovering.inv_le_volumeDensity_of_norm_le (hAd.1.isInvertible x hxb) h0
  refine le_trans ?_ hint
  rw [ENNReal.ofReal_mul hc.le]
  gcongr
  rw [ENNReal.ofReal_div_of_pos hm1, ENNReal.ofReal_toReal hμfin]
  apply ENNReal.div_le_of_le_mul
  refine hj.trans ?_
  rw [mul_comm]
  gcongr
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self m])

instance instFactVolumeLowerBoundOfMultiplicity [Fact LinkEquivalenceAdaptedLocalIsometryProperties] : Fact VolumeLowerBoundOfMultiplicity := ⟨volumeLowerBoundOfMultiplicity_holds⟩

end MonopoleEquations
