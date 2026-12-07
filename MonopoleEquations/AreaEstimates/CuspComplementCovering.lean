import MonopoleEquations.AreaEstimates.CuspComplementEstimates
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.CuspComplementCover
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions

variable {P : LengthIndependentData} {g : GluingData}

theorem cuspDepth_eq_zero_of_mem_sheetRegion (hA : TwoArtanhHalfProperties) (hP : PunctureEstimatesHold) (h : P.GluingHypotheses g) (j : ℤ) {z} (hz : z ∈ g.sheetRegion j) :
    z ∈ offPunctures g.depth ∧ cuspDepth P.constants g.depth z = 0 := by
  obtain ⟨hs1, hl0, hL⟩ := initialDepth_baseModulus_depth_bounds h
  obtain ⟨e1, e2, e3, e4, e5⟩ := exp_neg_mul_bounds_of_le (L := g.depth) (by linarith)
  obtain ⟨h1, h2, h3⟩ := hz
  have hpun := hP g.depth (by linarith)
  have hp1 := hpun.puncturePos_bounds
  have hred := hA.abs_re_le_abs_im_le_reduce g.depth (by linarith) z
  set W := latticeReduce g.depth z with hW
  have hpn : ‖((puncturePos g.depth : ℝ) : ℂ)‖ = puncturePos g.depth := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [Real.exp_pos (-(2 * g.depth))])]
  by_cases hw : ‖W‖ < 1 / 2
  · have hre : W.re = z.re - (realLatticeIndex g.depth z : ℝ) * g.depth := by simp [hW, latticeReduce, rectangularLatticePoint]
    have hj : realLatticeIndex g.depth z = j := by
      have a1 := abs_le.1 (abs_re_le_norm W |>.trans hw.le)
      have a2 := abs_lt.1 h1
      have hd : ((realLatticeIndex g.depth z - j : ℤ) : ℝ) * g.depth = (z.re - j * g.depth) - W.re := by push_cast; rw [hre]; ring
      by_contra hne
      rcases (by omega : 1 ≤ realLatticeIndex g.depth z - j ∨ realLatticeIndex g.depth z - j ≤ -1) with h5 | h5
      · have : (1 : ℝ) ≤ ((realLatticeIndex g.depth z - j : ℤ) : ℝ) := by exact_mod_cast h5
        nlinarith
      · have : ((realLatticeIndex g.depth z - j : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h5
        nlinarith
    have hzj : z - (j : ℂ) * g.depth = W + (imagLatticeIndex z : ℂ) * (2 * π * I) := by
      rw [hW, ← hj]; simp only [latticeReduce, rectangularLatticePoint]; ring
    rw [hzj, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one] at h2 h3
    have hW0 : W ≠ 0 := by rintro h0; rw [h0, Complex.exp_zero] at h3; exact h3 rfl
    have hsz := hA.norm_localCoord_exp_bounds W (by linarith)
    have hb : 0 < ‖localCoordAtOne (exp W)‖ := by linarith [norm_pos_iff.2 hW0]
    have hb2 : Real.exp (-(6 / 5 * g.depth)) < ‖localCoordAtOne (exp W)‖ := (Real.lt_log_iff_exp_lt hb).1 h2
    have hmid := hpun.abs_logNorm_le_two_of_between W (by linarith) (Or.inr (by linarith))
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro hc
      rw [← hW] at hc
      rw [hc, hpun.localCoordAtOne_exp_puncturePos.1] at hb2
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hb2
      linarith [Real.exp_pos (-(2 * g.depth))]
    · intro hc
      rw [← hW] at hc
      rw [hc, hpun.localCoordAtOne_exp_puncturePos.2] at hb2
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hb2
      linarith [Real.exp_pos (-(2 * g.depth))]
    · simp only [cuspDepth, ← hW, if_pos hw]
      exact triangularEndDepthSum_horizontalNeg_eq_zero_of_abs_le _ hs1 (by simpa [logNorm] using hmid)
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro hc; rw [← hW] at hc; apply hw; rw [hc, hpn]; linarith
    · intro hc; rw [← hW] at hc; apply hw; rw [hc, norm_neg, hpn]; linarith
    · simp only [cuspDepth, ← hW, if_neg hw]

theorem cuspDepth_eq_triangularEndDepthSum_of_mem_latticeDiskRegion (hA : TwoArtanhHalfProperties) (hP : PunctureEstimatesHold) (h : P.GluingHypotheses g) (hD : P.CoordinateCorrespondence g) (j k : ℤ) {z} (hz : z ∈ g.latticeDiskRegion j k) :
    cuspDepth P.constants g.depth z = P.constants.triangularEndDepthSum .horizontalNeg (g.twistedBaseCoord (z - g.torusLattice j k)) := by
  obtain ⟨hs1, hl0, hL⟩ := initialDepth_baseModulus_depth_bounds h
  obtain ⟨e1, e2, e3, e4, e5⟩ := exp_neg_mul_bounds_of_le (L := g.depth) (by linarith)
  obtain ⟨hzB, h1, h2, h3⟩ := hz
  have hpun := hP g.depth (by linarith)
  have hsf := mem_offPunctures_of_mem_cuspComplement h hD hzB
  rw [(hD.modulusChange_add_lattice j k).1] at h1 h2 h3 ⊢
  have hjk := ((hA.abs_re_le_abs_im_le_reduce g.depth (by linarith) z).2.2 j k).2.2.2 (by linarith)
  have hW : latticeReduce g.depth z = z - rectangularLatticePoint g.depth j k := by simp only [latticeReduce, hjk.1, hjk.2]
  replace hsf : z - rectangularLatticePoint g.depth j k ≠ ((puncturePos g.depth : ℝ) : ℂ) ∧ z - rectangularLatticePoint g.depth j k ≠ -((puncturePos g.depth : ℝ) : ℂ) := by
    rw [← hW]; exact hsf
  set W := z - rectangularLatticePoint g.depth j k with hWd
  have hn : ‖g.twistedBaseCoord W‖ = ‖twistCoordOfLog g.depth W‖ := by
    rw [← Complex.norm_conj (g.twistedBaseCoord W), (hD.normalizedBaseCoord_eq W).2]
    simp [LengthIndependentData.radialTwistMap, Complex.norm_exp_ofReal_mul_I]
  have hsmall : ‖W‖ < 1 / 2 := by
    by_cases hW0 : W = 0
    · rw [hW0]; simp
    have ana := hpun.analyticAt_twistCoordOfLog W (by linarith) hsf.2
    have prod := congrArg norm (ana.2.2.2.2 hW0)
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at prod
    rw [(hD.normalizedBaseCoord_eq W).1, localCoordAtOne_conj] at h2
    simp only [logNorm, Complex.norm_conj] at h2
    have ha0 : ‖localCoordAtOne (twistCoordOfLog g.depth W)‖ ≠ 0 := by
      intro h0; rw [h0, zero_mul] at prod; exact (Real.exp_pos _).ne' prod.symm
    have ha : 0 < ‖localCoordAtOne (twistCoordOfLog g.depth W)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)
    have ha2 : Real.exp (-(6 / 5 * g.depth)) < ‖localCoordAtOne (twistCoordOfLog g.depth W)‖ := (Real.lt_log_iff_exp_lt ha).1 h2
    have hb : ‖localCoordAtOne (exp W)‖ < Real.exp (-(4 / 5 * g.depth)) := by
      by_contra hc; rw [not_lt] at hc
      have := Real.exp_pos (-(4 / 5 * g.depth))
      have := Real.exp_pos (-(6 / 5 * g.depth))
      nlinarith
    have hsz := hA.norm_localCoord_exp_bounds W (by linarith)
    linarith
  simp only [cuspDepth, hW, if_pos hsmall]
  exact triangularEndDepthSum_horizontalNeg_eq_of_norm_eq _ (by rw [hn, Complex.norm_conj])

theorem mem_sheetRegion_or_latticeDiskRegion (hA : TwoArtanhHalfProperties) (hP : PunctureEstimatesHold) (h : P.GluingHypotheses g) (hD : P.CoordinateCorrespondence g) {z} (hz : z ∈ g.cuspComplement) :
    (∃ j, z ∈ g.sheetRegion j) ∨ ∃ j k, z ∈ g.latticeDiskRegion j k := by
  obtain ⟨hs1, hl0, hL⟩ := initialDepth_baseModulus_depth_bounds h
  obtain ⟨e1, e2, e3, e4, e5⟩ := exp_neg_mul_bounds_of_le (L := g.depth) (by linarith)
  have hpun := hP g.depth (by linarith)
  have hsf := mem_offPunctures_of_mem_cuspComplement h hD hz
  have hred := hA.abs_re_le_abs_im_le_reduce g.depth (by linarith) z
  set W := latticeReduce g.depth z with hW
  have hzj : z - (realLatticeIndex g.depth z : ℂ) * g.depth = W + (imagLatticeIndex z : ℂ) * (2 * π * I) := by
    rw [hW]; simp only [latticeReduce, rectangularLatticePoint]; ring
  have hexp : exp (z - (realLatticeIndex g.depth z : ℂ) * g.depth) = exp W := by
    rw [hzj, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  by_cases hc : -(6 / 5 * g.depth) < logNorm (localCoordAtOne (exp W)) ∧ exp W ≠ 1
  · left
    refine ⟨realLatticeIndex g.depth z, ?_, ?_, ?_⟩
    · have : z.re - (realLatticeIndex g.depth z : ℝ) * g.depth = W.re := by simp [hW, latticeReduce, rectangularLatticePoint]
      show |z.re - (realLatticeIndex g.depth z : ℝ) * g.depth| < 3 / 5 * g.depth
      rw [this]; linarith [hred.1]
    · show -(6 / 5 * g.depth) < logNorm (localCoordAtOne (exp (z - (realLatticeIndex g.depth z : ℂ) * g.depth)))
      rw [hexp]; exact hc.1
    · show exp (z - (realLatticeIndex g.depth z : ℂ) * g.depth) ≠ 1
      rw [hexp]; exact hc.2
  · right
    refine ⟨realLatticeIndex g.depth z, imagLatticeIndex z, ?_⟩
    have hlat : z - g.torusLattice (realLatticeIndex g.depth z) (imagLatticeIndex z) = W := by rw [(hD.modulusChange_add_lattice _ _).1]; rfl
    show z ∈ g.cuspComplement ∧ ‖z - g.torusLattice _ _‖ < 1 ∧ -(6 / 5 * g.depth) < logNorm (localCoordAtOne (g.normalizedBaseCoord (z - g.torusLattice _ _))) ∧
      g.normalizedBaseCoord (z - g.torusLattice _ _) ≠ 1
    rw [hlat]
    refine ⟨hz, ?_⟩
    by_cases h1 : exp W = 1
    · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
      have hn0 : n = 0 := eq_zero_of_abs_intCast_mul_two_pi_le (x := W.im) (by rw [hn]; simp) (by linarith [hred.2.1])
      have hW0 : W = 0 := by rw [hn, hn0]; simp
      rw [hW0, (hD.normalizedBaseCoord_eq 0).1]
      have hv : twistCoordOfLog g.depth 0 = -1 := by simp [twistCoordOfLog, twistCoordinate, localCoordAtOne]
      rw [hv]
      refine ⟨by simp, ?_, by norm_num⟩
      have : localCoordAtOne (conj (-1 : ℂ)) = 0 := by simp [localCoordAtOne]
      rw [this]; simp only [logNorm, norm_zero, Real.log_zero]; linarith
    · have h2 : logNorm (localCoordAtOne (exp W)) ≤ -(6 / 5 * g.depth) := by
        by_contra h3; exact hc ⟨lt_of_not_ge h3, h1⟩
      have hb0 : localCoordAtOne (exp W) ≠ 0 := by
        intro h0; rw [h0] at h2; simp only [logNorm, norm_zero, Real.log_zero] at h2; linarith
      have hb : 0 < ‖localCoordAtOne (exp W)‖ := norm_pos_iff.2 hb0
      have hb2 : ‖localCoordAtOne (exp W)‖ ≤ Real.exp (-(6 / 5 * g.depth)) := (Real.log_le_iff_le_exp hb).1 h2
      have hsm := norm_le_of_norm_localCoordAtOne_exp_le hA hred.2.1 hb0 (by linarith)
      have hW0 : W ≠ 0 := by rintro h0; rw [h0, Complex.exp_zero] at h1; exact h1 rfl
      have ana := hpun.analyticAt_twistCoordOfLog W (by linarith) hsf.2
      have prod := congrArg norm (ana.2.2.2.2 hW0)
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at prod
      have ha : Real.exp (-(4 / 5 * g.depth)) ≤ ‖localCoordAtOne (twistCoordOfLog g.depth W)‖ := by
        by_contra hc'; rw [not_le] at hc'
        have := Real.exp_pos (-(4 / 5 * g.depth))
        have := Real.exp_pos (-(6 / 5 * g.depth))
        have := norm_nonneg (localCoordAtOne (twistCoordOfLog g.depth W))
        nlinarith
      refine ⟨by linarith, ?_, ?_⟩
      · rw [(hD.normalizedBaseCoord_eq W).1, localCoordAtOne_conj]
        simp only [logNorm, Complex.norm_conj]
        have := Real.log_le_log (Real.exp_pos _) ha
        rw [Real.log_exp] at this
        linarith
      · rw [(hD.normalizedBaseCoord_eq W).1]
        intro hc'
        apply ana.2.2.1
        have := congrArg conj hc'
        simpa using this

theorem measurableSet_fundamentalRectangle (l : ℝ) : MeasurableSet (fundamentalRectangle l) := by
  have hr : Measurable (fun x : ℝ => round x) := by
    have : (fun x : ℝ => round x) = fun x => ⌊x + 1 / 2⌋ := funext round_eq
    rw [this]; exact Int.measurable_floor.comp (measurable_id.add_const _)
  have h1 : Measurable (fun z : ℂ => realLatticeIndex l z) := hr.comp (Complex.measurable_re.div_const _)
  have h2 : Measurable (fun z : ℂ => imagLatticeIndex z) := hr.comp (Complex.measurable_im.div_const _)
  have : fundamentalRectangle l = (fun z => realLatticeIndex l z) ⁻¹' {0} ∩ (fun z => imagLatticeIndex z) ⁻¹' {0} := by ext; simp [fundamentalRectangle]
  rw [this]
  exact (h1 (measurableSet_singleton 0)).inter (h2 (measurableSet_singleton 0))

theorem exists_add_torusLattice_mem_fundamentalRectangle (hA : TwoArtanhHalfProperties) (hP : PunctureEstimatesHold) (h : P.GluingHypotheses g) (hD : P.CoordinateCorrespondence g) {z} (hz : z ∈ g.cuspComplement) :
    ∃ j k, z + g.torusLattice j k ∈ g.cuspComplement ∩ fundamentalRectangle g.depth := by
  obtain ⟨hs1, hl0, hL⟩ := initialDepth_baseModulus_depth_bounds h
  refine ⟨-realLatticeIndex g.depth z, -imagLatticeIndex z, ?_, ?_⟩
  · rw [(hD.mem_cuspComplement_iff _).1]
    have := (hD.mem_cuspComplement_iff z).1.1 hz
    rw [((hD.modulusChange_add_lattice _ _).2 z)]
    have hp := hP P.baseModulus (by linarith)
    exact ⟨((hp.isOpen_offPunctures_and_invariant.2 _ _ _).1).2 this.1, by rw [h.standardHypotheses.cuspDepthProperties.cuspDepth_add_latticePoint]; exact this.2⟩
  · rw [(hD.modulusChange_add_lattice _ _).1]
    have := (hA.abs_re_le_abs_im_le_reduce g.depth (by linarith) z).2.2 (-realLatticeIndex g.depth z) (-imagLatticeIndex z)
    show realLatticeIndex g.depth _ = 0 ∧ imagLatticeIndex _ = 0
    rw [this.1, this.2.1]; omega

theorem cuspDepth_eq_of_isReflection (h : P.GluingHypotheses g) (hD : P.CoordinateCorrespondence g) {z} (hz : z ∈ g.cuspComplement) {z'} (hr : g.IsReflection z z') :
    z' ∈ g.cuspComplement ∧ P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z') = P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z) := by
  have h1 := (hD.mem_cuspComplement_iff z).1.1 hz
  have h2 := (hD.isReflection_iff z z').1 hr
  have h3 := h.standardHypotheses.coordinateFamilySpec.reflection_involutive (P.modulusChange g.depth P.baseModulus z)
  refine ⟨(hD.mem_cuspComplement_iff z').1.2 ⟨?_, ?_⟩, ?_⟩ <;> rw [h2]
  · exact h3.2.1.2 h1.1
  · rw [h3.2.2.1]; exact h1.2
  · exact h3.2.2.1

end MonopoleEquations.CuspComplementCover

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.CuspComplementCover MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions

theorem coveringConditions [Fact GluingDictionary] [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] : CoveringConditions := by
  intro P g h C
  have hD : P.CoordinateCorrespondence g := (Fact.out : GluingDictionary) P g h
  have hA : TwoArtanhHalfProperties := Fact.out
  have hP : PunctureEstimatesHold := Fact.out
  obtain ⟨hs1, hl0, hL⟩ := initialDepth_baseModulus_depth_bounds h
  refine ⟨fun z hz => mem_sheetRegion_or_latticeDiskRegion hA hP h hD hz, fun j z hz => ?_, fun j k z hz => ?_,
    fun z hz z' hr => cuspDepth_eq_of_isReflection h hD hz hr, ?_⟩
  · obtain ⟨h1, h2⟩ := cuspDepth_eq_zero_of_mem_sheetRegion hA hP h j hz
    refine ⟨mem_cuspComplement_of_cuspDepth_lt h hD h1 (by rw [h2]; linarith), ?_⟩
    show P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z) = 0
    rw [hD.cuspDepth_modulusChange]; exact h2
  · show P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z) = _
    rw [hD.cuspDepth_modulusChange]; exact cuspDepth_eq_triangularEndDepthSum_of_mem_latticeDiskRegion hA hP h hD j k hz
  · exact ⟨hD.isOpen_cuspComplement.measurableSet.inter (measurableSet_fundamentalRectangle _), inter_subset_left,
      fun z hz => exists_add_torusLattice_mem_fundamentalRectangle hA hP h hD hz⟩

instance instFactCoveringConditions [Fact GluingDictionary] [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] :
    Fact CoveringConditions := ⟨coveringConditions⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
