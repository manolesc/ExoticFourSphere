import MonopoleEquations.CuspNeckDensities.PeriodicCosecantProfileBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityBounds
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma two_mul_scaleOfModulus_mul_le (h : DensityHypotheses P) : 2 * scaleOfModulus P.constants P.baseModulus * (P.constants.lengthOffset + P.cuspDepthThreshold + 1) ≤ 1 / 10 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := constant_bounds h
  unfold scaleOfModulus LengthIndependentData.cuspDepthThreshold
  have hp : 0 < P.baseModulus + P.constants.lengthOffset := by linarith
  rw [show 2 * (2 * P.baseModulus + 2 * P.constants.lengthOffset)⁻¹ * (P.constants.lengthOffset + (P.constants.terminalDepth + 10) + 1) =
    (P.constants.lengthOffset + P.constants.terminalDepth + 11) / (P.baseModulus + P.constants.lengthOffset) by field_simp; ring, div_le_iff₀ hp]
  linarith

lemma scaleOfModulus_pos (h : DensityHypotheses P) : 0 < scaleOfModulus P.constants P.baseModulus := by
  have := h.isAdmissible.one_le_lengthOffset; have := le_baseModulus h; unfold scaleOfModulus; positivity

lemma contDiffOn_twistedCoordinate (h : DensityHypotheses P) : ContDiffOn ℝ ∞ (fun r : (ℝ × ℝ) × ℂ => P.twistedCoordinate r.1.1 r.1.2 r.2)
    ({p : ℝ × ℝ | 10 < p.1} ×ˢ univ) := by
  obtain ⟨g, hg⟩ := h.coordinateFamilySpec.isSmoothDiffeoFamily_twistedCoordinate; exact hg.contDiffOn_map

lemma contDiffOn_deformedCoordinateAtBaseModulus (h : DensityHypotheses P) : ContDiffOn ℝ ∞ (fun r : (ℝ × ℝ) × ℂ => P.deformedCoordinateAtBaseModulus r.1.1 r.1.2 r.2)
    (P.admissibleParams ×ˢ univ) := by
  obtain ⟨g, hg⟩ := h.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.1; exact hg.contDiffOn_map

lemma twistedCoordinate_mem_cuspDensityDomain (h : DensityHypotheses P) {l : ℝ} (hl : P.baseModulus ≤ l) (a t : ℝ) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus)
    (ht : |t| * (P.constants.lengthOffset + P.cuspDepthOfData x) < 1) :
    (l, t, P.twistedCoordinate l a x) ∈ {q : ℝ × ℝ × ℂ | P.baseModulus / 2 < q.1 ∧ q.2.2 ∈ offPunctures q.1 ∧
      |q.2.1| * (P.constants.lengthOffset + cuspDepth P.constants q.1 q.2.2) < 1} := by
  have h10 : 10 < l := by linarith [le_baseModulus h]
  refine ⟨by linarith [le_baseModulus h], ((h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint l a h10 x 0 0).2.2.2.2.2.1).mpr hx, ?_⟩
  simp only; rw [(h.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate l a h10 x).2.2]; exact ht

theorem exists_initialDensityBoundedNearThreshold (h : DensityHypotheses P) : ∃ M, InitialDensityBoundedNearThreshold P M := by
  have h10 := ten_lt_baseModulus h
  have hK0 := h.cuspDepthProperties.isCompact_cuspDepth_sublevel (P.cuspDepthThreshold + 1)
  set K0 := {x ∈ offPunctures P.baseModulus | |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π ∧ P.cuspDepthOfData x ≤ P.cuspDepthThreshold + 1}
  have hbeK0 : ContinuousOn P.cuspDepthOfData K0 := h.cuspDepthProperties.contDiffOn_cuspDepth.continuousOn.mono fun x hx => hx.1
  have hKc : IsClosed (K0 ∩ P.cuspDepthOfData ⁻¹' Ici (P.cuspDepthThreshold - 1)) :=
    hbeK0.preimage_isClosed_of_isClosed hK0.isClosed isClosed_Ici
  have hK : IsCompact (K0 ∩ P.cuspDepthOfData ⁻¹' Ici (P.cuspDepthThreshold - 1)) := hK0.of_isClosed_subset hKc inter_subset_left
  set S := Icc (-(2 * scaleOfModulus P.constants P.baseModulus)) (2 * scaleOfModulus P.constants P.baseModulus) ×ˢ Icc (0:ℝ) 1 ×ˢ (K0 ∩ P.cuspDepthOfData ⁻¹' Ici (P.cuspDepthThreshold - 1))
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod hK)
  have hW : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℂ => P.twistedCoordinate P.baseModulus p.2.1 p.2.2) S :=
    (contDiffOn_twistedCoordinate h).comp (f := fun p : ℝ × ℝ × ℂ => ((P.baseModulus, p.2.1), p.2.2)) (by fun_prop)
      fun p _ => ⟨h10, trivial⟩
  have htl := two_mul_scaleOfModulus_mul_le h
  have hA := h.isAdmissible.one_le_lengthOffset
  have hf : ContinuousOn (fun p : ℝ × ℝ × ℂ => initialDensity P.constants P.baseModulus p.1 (P.twistedCoordinate P.baseModulus p.2.1 p.2.2)) S := by
    refine (h.initialDensityProperties.contDiffOn_initialDensity.comp (f := fun p : ℝ × ℝ × ℂ => (P.baseModulus, p.1, P.twistedCoordinate P.baseModulus p.2.1 p.2.2))
      (contDiffOn_const.prodMk (contDiffOn_fst.prodMk hW)) ?_).continuousOn
    rintro ⟨t, a, x⟩ ⟨ht, -, ⟨hx, -, -, hb⟩, -⟩
    refine twistedCoordinate_mem_cuspDensityDomain h le_rfl a t hx ?_
    have h1 : |t| ≤ 2 * scaleOfModulus P.constants P.baseModulus := abs_le.mpr ht
    have h2 : 0 ≤ P.constants.lengthOffset + P.cuspDepthOfData x := by linarith [h.cuspDepthProperties.cuspDepth_nonneg x]
    calc |t| * (P.constants.lengthOffset + P.cuspDepthOfData x) ≤ 2 * scaleOfModulus P.constants P.baseModulus * (P.constants.lengthOffset + P.cuspDepthThreshold + 1) := by
          apply mul_le_mul h1 (by linarith) h2 (by linarith [scaleOfModulus_pos h])
      _ < 1 := by linarith
  obtain ⟨M, hM⟩ := hS.bddAbove_image hf
  refine ⟨M, fun t a x ht ha0 ha1 hx hb1 hb2 => ?_⟩
  have hl4 : (4:ℝ) ≤ P.baseModulus := by linarith
  have e : initialDensity P.constants P.baseModulus t (P.twistedCoordinate P.baseModulus a x) = initialDensity P.constants P.baseModulus t (P.twistedCoordinate P.baseModulus a (latticeReduce P.baseModulus x)) := by
    conv_lhs => rw [eq_latticeReduce_add_latticePoint P.baseModulus x]
    rw [(h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint _ _ h10 _ _ _).1, h.initialDensityProperties.initialDensity_add_latticePoint _ _ (by linarith)]
  have hbe : P.cuspDepthOfData (latticeReduce P.baseModulus x) = P.cuspDepthOfData x := by
    conv_rhs => rw [eq_latticeReduce_add_latticePoint P.baseModulus x]
    rw [h.cuspDepthProperties.cuspDepth_add_latticePoint]
  rw [e]
  apply hM
  refine ⟨(t, a, latticeReduce P.baseModulus x), ⟨abs_le.mp ht, ⟨ha0, ha1⟩, ⟨⟨(latticeReduce_mem_offPunctures_iff h.twoArtanhHalfProperties hl4 x).mpr hx,
    (h.twoArtanhHalfProperties.abs_re_le_abs_im_le_reduce P.baseModulus hl4 x).1, (h.twoArtanhHalfProperties.abs_re_le_abs_im_le_reduce P.baseModulus hl4 x).2.1, by rw [hbe]; exact hb2⟩, ?_⟩⟩, rfl⟩
  show P.cuspDepthThreshold - 1 ≤ P.cuspDepthOfData (latticeReduce P.baseModulus x)
  rw [hbe]; exact hb1

lemma neg_two_mul_log_le_smoothStep_mul_profile (h : DensityHypotheses P) {τ B : ℝ} (hB : P.baseBound - 1 < B) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus)
    (hbe : P.cuspDepthThreshold - 1 ≤ P.cuspDepthOfData x) : -2 * Real.log (P.baseModulus / 4 + 2 + P.sliceParam) ≤
      smoothStep (τ - 3) * periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B) ((P.deformedCoordinateAtBaseModulus τ B x).re - P.neckPeriod τ B / 2) := by
  have hL := log_quarter_baseModulus_add_nonneg h
  rcases le_or_gt τ 3 with hτ | hτ
  · rw [smoothStep_of_nonpos (by linarith), zero_mul]; linarith
  have s2 : smoothStep (τ - 2) = 1 := smoothStep_of_one_le (by linarith)
  have hs1 := h.isAdmissible.twenty_le_initialDepth; have hs3 := h.isAdmissible.initialDepth_add_two_le_terminalDepth
  have hne : P.cuspDepthOfData x ≠ 0 := by simp only [LengthIndependentData.cuspDepthThreshold] at hbe; intro h0; rw [h0] at hbe; linarith
  obtain ⟨hr, -, hlg⟩ := h.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero x hx hne
  obtain ⟨-, -, he⟩ := basePuncture_pos_and_le_exp h
  set xr := latticeReduce P.baseModulus x
  have hxr : ‖xr‖ < 1 := by linarith
  have hc := h.coordinateFamilySpec.eq_translate_near_punctures τ B hB xr hxr (Or.inl (by linarith))
  have hW0 : P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) xr = xr := by rw [s2, sub_self, h.coordinateFamilySpec.twistedCoordinate_baseModulus_zero]
  have hX := deformedCoordinateAtBaseModulus_eq_latticeReduce_add h hB (τ := τ) x
  have hQ := four_lt_neckPeriod h τ (pos_of_baseBound_sub_one_lt h hB).le
  have hre1 : |xr.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) hxr
  have key : ∃ y0 : ℝ, ∃ n : ℤ, |y0| ≤ P.baseModulus / 4 + 1 ∧
      (P.deformedCoordinateAtBaseModulus τ B x).re - P.neckPeriod τ B / 2 = y0 + n * P.neckPeriod τ B := by
    rw [hX, Complex.add_re, latticePoint_periods_re τ B hτ.le]
    rcases lt_or_ge 0 xr.re with hp | hp
    · rw [(hc.1 hp).1, hW0]
      refine ⟨xr.re - P.baseModulus / 4, 2 * realLatticeIndex P.baseModulus x + imagLatticeIndex x, ?_, ?_⟩
      · have := abs_lt.mp hre1; rw [abs_le]; constructor <;> linarith [le_baseModulus h]
      · simp only [Complex.add_re, Complex.ofReal_re, LengthIndependentData.neckPeriod, LengthIndependentData.halfBaseModulus]; push_cast; ring
    · rw [(hc.2 hp).1, hW0]
      refine ⟨xr.re + P.baseModulus / 4, 2 * realLatticeIndex P.baseModulus x + imagLatticeIndex x - 1, ?_, ?_⟩
      · have := abs_lt.mp hre1; rw [abs_le]; constructor <;> linarith [le_baseModulus h]
      · simp only [Complex.sub_re, Complex.ofReal_re, LengthIndependentData.neckPeriod, LengthIndependentData.halfBaseModulus]; push_cast; ring
  obtain ⟨y0, n, hy0, hy⟩ := key
  have hk : -2 * Real.log (P.baseModulus / 4 + 2 + P.sliceParam) ≤ periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B) ((P.deformedCoordinateAtBaseModulus τ B x).re - P.neckPeriod τ B / 2) := by
    rw [hy, periodicCosecantProfile_add_int_mul h hQ]
    refine le_trans ?_ (neg_two_mul_log_le_periodicCosecantProfile h.isAdmissible.isSmoothAbs h.isAdmissible.one_le_neckShift (by linarith) y0)
    have := Real.log_le_log (by linarith [abs_nonneg y0, h.isAdmissible.one_le_neckShift]) (show |y0| + 1 + P.sliceParam ≤ P.baseModulus / 4 + 2 + P.sliceParam by linarith)
    linarith
  have := smoothStep_nonneg (τ - 3); have := smoothStep_le_one (τ - 3)
  nlinarith

end MonopoleEquations.CuspDensityBounds
