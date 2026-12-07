import MonopoleEquations.CuspNeckDensities.PeriodicCosecantProfileBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityBounds
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma le_abs_sub_intCast_mul_of_le_neg {a q R : ℝ} (n : ℤ) (hq : 0 < q) (h1 : a ≤ -R) (h2 : R ≤ a + q) : R ≤ |a - n * q| := by
  rcases le_or_gt 0 n with hn | hn
  · have : (0:ℝ) ≤ n * q := mul_nonneg (by exact_mod_cast hn) hq.le
    exact le_abs.mpr (Or.inr (by linarith))
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
    have : (n : ℝ) * q ≤ -q := by nlinarith
    exact le_abs.mpr (Or.inl (by linarith))

theorem strip_bound_of_densityHypotheses (h : DensityHypotheses P) : ∀ t B, P.baseBound ≤ B → ∀ τ, 6 ≤ τ → ∀ x,
    |(P.complexCoordinate τ B x).re| ≤ P.collarLength B / 2 - P.collarMargin + 1 → x ∈ offPunctures P.baseModulus ∧ P.cuspDepthOfData x = 0 ∧
    P.density t τ B x = twoLogCosecantProfile (P.collarLength B)⁻¹ (P.collarLength B / 2 - |(P.complexCoordinate τ B x).re|) + P.massConst := by
  intro t B hB τ hτ x hx
  have hB1 : P.baseBound - 1 < B := by linarith
  have hBp := pos_of_baseBound_sub_one_lt h hB1
  have s1 : smoothStep (τ - 1) = 1 := smoothStep_of_one_le (by linarith)
  have s2 : smoothStep (τ - 2) = 1 := smoothStep_of_one_le (by linarith)
  have s3 : smoothStep (τ - 3) = 1 := smoothStep_of_one_le (by linarith)
  have s4 : smoothStep (τ - 4) = 1 := smoothStep_of_one_le (by linarith)
  have hZ : (P.complexCoordinate τ B x).re = (P.deformedCoordinateAtBaseModulus τ B x).re := by
    simp [LengthIndependentData.complexCoordinate, (h.coordinateFamilySpec.complexCoordinate_eq_of_small_time τ B hB1 x).2.1 (by linarith)]
  rw [hZ] at hx ⊢
  set u := (P.deformedCoordinateAtBaseModulus τ B x).re with hu
  have hper : P.neckPeriod τ B = P.baseModulus / 2 + B := by simp [LengthIndependentData.neckPeriod, LengthIndependentData.halfBaseModulus, s4]
  have hAB : P.collarLength B = P.baseModulus / 2 + B + 2 * P.sliceParam := by simp [LengthIndependentData.collarLength, LengthIndependentData.halfBaseModulus]
  have hpp : P.polePosition τ B = ((P.basePuncture + B / 2 : ℝ) : ℂ) := by simp [LengthIndependentData.polePosition, s4]
  have hmg : P.collarMargin = P.baseModulus / 4 + 2 * P.sliceParam + (P.baseModulus + 10) + 2 := rfl
  have hR : P.bumpRadius = P.baseModulus + 10 := rfl
  obtain ⟨hs0, hs0', he⟩ := basePuncture_pos_and_le_exp h
  have hss := h.isAdmissible.one_le_neckShift
  have hl0 := le_baseModulus h
  rw [hAB, hmg] at hx
  have hux := abs_le.mp hx
  have hq : 0 < P.neckPeriod τ B := by linarith
  have hfar : ∀ m : ℤ × ℤ, P.bumpRadius ≤ ‖P.deformedCoordinateAtBaseModulus τ B x - P.polePosition τ B - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m‖ ∧
      P.bumpRadius ≤ ‖P.deformedCoordinateAtBaseModulus τ B x + P.polePosition τ B - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m‖ := by
    rintro ⟨j, k⟩
    have hl := latticePoint_periods_re (P := P) τ B (by linarith) j k
    constructor
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      have : (P.deformedCoordinateAtBaseModulus τ B x - P.polePosition τ B - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) (j, k)).re =
          (u - (P.basePuncture + B / 2)) - ((2 * j + k : ℤ) : ℝ) * P.neckPeriod τ B := by
        simp only [Complex.sub_re, hpp, Complex.ofReal_re, hl, hu]; push_cast; ring
      rw [this]
      exact le_abs_sub_intCast_mul_of_le_neg _ hq (by rw [hper] at *; linarith) (by rw [hper] at *; linarith)
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      have : (P.deformedCoordinateAtBaseModulus τ B x + P.polePosition τ B - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) (j, k)).re =
          (u + (P.basePuncture + B / 2) - P.neckPeriod τ B) - ((2 * j + k - 1 : ℤ) : ℝ) * P.neckPeriod τ B := by
        simp only [Complex.sub_re, Complex.add_re, hpp, Complex.ofReal_re, hl, hu]; push_cast; ring
      rw [this]
      exact le_abs_sub_intCast_mul_of_le_neg _ hq (by rw [hper] at *; linarith) (by rw [hper] at *; linarith)
  have hR0 : 0 < P.bumpRadius := by linarith
  have hUD : (P.firstPeriod τ B, P.secondPeriod τ B, P.polePosition τ B, P.deformedCoordinateAtBaseModulus τ B x) ∈ latticeBumpSumDomain := by
    refine ⟨im_secondPeriod_mul_conj_firstPeriod_ne_zero h τ B hBp.le, fun m => ⟨?_, ?_⟩⟩
    · intro he'; have := (hfar m).1; rw [he', sub_self, norm_zero] at this; linarith
    · intro he'; have := (hfar m).2; rw [he', sub_self, norm_zero] at this; linarith
  have hSf : x ∈ offPunctures P.baseModulus := (h.coordinateFamilySpec.mem_offPunctures_iff_mem_latticeBumpSumDomain τ B hB1 x).mpr hUD
  have hbe : P.cuspDepthOfData x = 0 := by
    by_contra hne
    obtain ⟨hr, -, hlg⟩ := h.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero x hSf hne
    have hs1 := h.isAdmissible.twenty_le_initialDepth
    set xr := latticeReduce P.baseModulus x
    have hxr : ‖xr‖ < 1 := by linarith
    have hc := h.coordinateFamilySpec.eq_translate_near_punctures τ B hB1 xr hxr (Or.inl (by linarith))
    have hW0 : P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) xr = xr := by rw [s2, sub_self, h.coordinateFamilySpec.twistedCoordinate_baseModulus_zero]
    have hX := deformedCoordinateAtBaseModulus_eq_latticeReduce_add h hB1 (τ := τ) x
    rcases lt_or_ge 0 xr.re with hp | hp
    · have h1 := (hc.1 hp).1
      rw [hW0, s4] at h1
      have := (hfar (realLatticeIndex P.baseModulus x, imagLatticeIndex x)).1
      rw [hX, h1, hpp] at this
      have e : xr + ((1 * B / 2 : ℝ) : ℂ) + latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) (realLatticeIndex P.baseModulus x, imagLatticeIndex x) -
          ((P.basePuncture + B / 2 : ℝ) : ℂ) - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) (realLatticeIndex P.baseModulus x, imagLatticeIndex x) = xr - (P.basePuncture : ℂ) := by
        push_cast; ring
      rw [e] at this
      have := norm_sub_le xr (P.basePuncture : ℂ)
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at this
      linarith
    · have h1 := (hc.2 hp).1
      rw [hW0, s4] at h1
      have := (hfar (realLatticeIndex P.baseModulus x, imagLatticeIndex x)).2
      rw [hX, h1, hpp] at this
      have e : xr - ((1 * B / 2 : ℝ) : ℂ) + latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) (realLatticeIndex P.baseModulus x, imagLatticeIndex x) +
          ((P.basePuncture + B / 2 : ℝ) : ℂ) - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) (realLatticeIndex P.baseModulus x, imagLatticeIndex x) = xr + (P.basePuncture : ℂ) := by
        push_cast; ring
      rw [e] at this
      have := norm_add_le xr (P.basePuncture : ℂ)
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at this
      linarith
  refine ⟨hSf, hbe, ?_⟩
  have hbs : ¬ P.cuspDepthThreshold < P.cuspDepthOfData x := by
    rw [hbe]; have := h.isAdmissible.initialDepth_add_two_le_terminalDepth; have := h.isAdmissible.twenty_le_initialDepth; simp only [LengthIndependentData.cuspDepthThreshold]; linarith
  have hU : P.density t τ B x = P.latticeNeckDensity τ B (P.deformedCoordinateAtBaseModulus τ B x) := by simp [LengthIndependentData.density, LengthIndependentData.cuspMaxDensity, s1, hbs]
  have hUfl := (((h.latticeBumpSumProperties P.transition P.bumpRadius h.isAdmissible.isSmoothConvexRamp hR0).2.2.2 _ _ (P.polePosition τ B) (im_secondPeriod_mul_conj_firstPeriod_ne_zero h τ B hBp.le)).2.2.2.2.1 _ hUD).2.2.2
    (fun m => ⟨by simpa [sub_sub] using (hfar m).1, by simpa [add_sub_assoc] using (hfar m).2⟩)
  rw [hU]
  simp only [LengthIndependentData.latticeNeckDensity, hUfl, s3, zero_add, one_mul]
  congr 1
  obtain ⟨C, -, hk⟩ := h.periodicCosecantProfileProperties P.smoothing h.isAdmissible.isSmoothAbs
  have hP4 := four_lt_neckPeriod h τ hBp.le
  have hxneg : u - P.neckPeriod τ B / 2 < -1 := by rw [hper]; linarith
  have habs : |u - P.neckPeriod τ B / 2| = P.neckPeriod τ B / 2 - u := by rw [abs_of_neg (by linarith)]; ring
  have hk2 := ((hk P.sliceParam hss).2 (P.neckPeriod τ B) hP4).2.2.1 (u - P.neckPeriod τ B / 2)
    (by rw [habs, hper]; linarith) (by rw [hper]; linarith)
  rw [← hu, hk2, habs]
  have hA : P.neckPeriod τ B + 2 * P.sliceParam = P.baseModulus / 2 + B + 2 * P.sliceParam := by rw [hper]
  split_ifs with hc
  · have hsm := h.isAdmissible.isSmoothAbs.eq_abs_of_one_le_abs (u - P.neckPeriod τ B / 2) (by rw [habs]; linarith)
    rw [hsm, habs, hA, abs_of_nonneg (by linarith : 0 ≤ u)]
    congr 1; rw [hper, hAB]; ring
  · rw [hA, abs_of_neg (by linarith : u < 0)]
    have := h.twoLogCosecantProfileProperties.apply_sub_eq (P.baseModulus / 2 + B + 2 * P.sliceParam) (P.neckPeriod τ B / 2 - u + P.sliceParam) (by linarith)
      (by rw [hper]; linarith)
    rw [← this]; congr 1; rw [hper, hAB]; ring

end MonopoleEquations.CuspDensityBounds
