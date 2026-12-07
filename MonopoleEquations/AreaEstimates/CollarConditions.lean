import MonopoleEquations.AreaEstimates.CollarMapAtDepth
open scoped Manifold ContDiff Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.CollarMap
open MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions MonopoleEquations.SurfaceDegenerationHypotheses
variable {P : LengthIndependentData} {g : GluingData}

lemma zero_lt_re_localCoordAtOne_exp_iff (hA : TwoArtanhHalfProperties) {y : ℂ} (hy : ‖y‖ < 1) : 0 < (localCoordAtOne (exp y)).re ↔ 0 < y.re := by
  have h1 := (hA.norm_localCoord_exp_bounds y hy.le).2
  have h2 := (hA.map_neg_map_conj_re_pos_iff (localCoordAtOne (exp y)) (by linarith)).2.2
  rw [(hA.twoArtanhHalf_localCoord_exp y (by linarith)).1] at h2
  exact h2

lemma angularTwist_eq_zero_of_abs_lt_one (t : TwistFunctions) {y : ℝ} (hy : |y| < 1) : t.angularTwist y = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  have := Real.pi_gt_three
  exact t.angularTwist_eq_zero y (by linarith) (by linarith)

lemma two_areaCoord_add_angularTwist_collarMapAtDepth_pos (hD : P.CoordinateCorrespondence g) (hN : P.ModulusChangeSpec) (hA : TwoArtanhHalfProperties) (hl0 : 10 < P.baseModulus) (hL : 10 < g.depth)
    (hs : 0 < P.basePuncture) (hs1 : P.basePuncture ≤ 1) (ht : g.twists = P.twists) (hS : g.areaCoord = P.normalizedScale g.depth) (θ n : ℝ)
    (h0 : 0 < n) (h12 : n < 12) :
    0 < 2 * g.areaCoord (P.collarMapAtDepth g (θ, n)).re + g.twists.angularTwist (P.collarMapAtDepth g (θ, n)).im := by
  have hx : P.modulusChange g.depth P.baseModulus (P.collarMapAtDepth g (θ, n)) = P.collarMap (θ, n) := modulusChange_collarMapAtDepth hD _
  generalize P.collarMapAtDepth g (θ, n) = z at hx ⊢
  have hl0' : 0 < P.baseModulus := by linarith
  by_cases hfar : 1 / 10 ≤ ‖latticeReduce g.depth z‖
  · have h1 := (hN.eq_stripNeckRescale_of_far g.depth P.baseModulus hL hl0 z hfar).1
    rw [hx] at h1
    have hre : (P.collarMap (θ, n)).re = periodicNeckRescale P.profile P.profileInv g.depth P.baseModulus z.re := by rw [h1]; simp [stripNeckRescale]
    have him : (P.collarMap (θ, n)).im = z.im := by rw [h1]; simp [stripNeckRescale]
    rw [hS, ht, ← him]
    simp only [LengthIndependentData.normalizedScale]
    rw [← hre, collarMap_re, collarMap_im]
    have : 2 * ((n * P.basePuncture / 48 - P.baseModulus / 2 * P.twists.angularTwist (2 * θ)) / P.baseModulus) + P.twists.angularTwist (2 * θ) =
        n * P.basePuncture / (24 * P.baseModulus) := by field_simp; ring
    simp only
    rw [this]; positivity
  · rw [not_le] at hfar
    obtain ⟨j, k, w, hw, hw10⟩ : ∃ (j k : ℤ) (w : ℂ), z = w + rectangularLatticePoint g.depth j k ∧ ‖w‖ < 1 / 10 :=
      ⟨realLatticeIndex g.depth z, imagLatticeIndex z, latticeReduce g.depth z, by simp [latticeReduce], hfar⟩
    have hw1 : ‖w‖ < 1 := by linarith
    have hNw : P.modulusChange g.depth P.baseModulus w = P.collarMap (θ, n) - rectangularLatticePoint P.baseModulus j k := by
      have := hN.map_add_latticePoint g.depth P.baseModulus hL hl0 w j k
      rw [← hw, hx] at this; rw [this]; ring
    have near0 := hN.map_near_latticePoint g.depth P.baseModulus hL hl0 w 0 0
    rw [latticePoint_zero_zero, latticePoint_zero_zero, sub_zero, sub_zero] at near0
    have hv1 : ‖P.modulusChange g.depth P.baseModulus w‖ < 1 := near0.1.1 hw1
    have hXX := (near0.2 hw1).2
    have hvre : (P.modulusChange g.depth P.baseModulus w).re = n * P.basePuncture / 48 - P.baseModulus / 2 * P.twists.angularTwist (2 * θ) - j * P.baseModulus := by
      rw [hNw, Complex.sub_re, collarMap_re, latticePoint_re]
    have hvim : (P.modulusChange g.depth P.baseModulus w).im = 2 * θ - k * (2 * π) := by
      rw [hNw, Complex.sub_im, collarMap_im, latticePoint_im]
    have hre1 : |(P.modulusChange g.depth P.baseModulus w).re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) hv1
    have him1 : |(P.modulusChange g.depth P.baseModulus w).im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm _) hv1
    have hg1 : P.twists.angularTwist (2 * θ) = k := by
      have := angularTwist_add_int_mul_two_pi P.twists (P.modulusChange g.depth P.baseModulus w).im k
      rw [angularTwist_eq_zero_of_abs_lt_one _ him1, hvim] at this
      rw [show 2 * θ - k * (2 * π) + k * (2 * π) = 2 * θ by ring] at this
      rw [this]; ring
    have hg2 : P.twists.angularTwist z.im = k := by
      have := angularTwist_add_int_mul_two_pi P.twists w.im k
      rw [angularTwist_eq_zero_of_abs_lt_one _ (lt_of_le_of_lt (Complex.abs_im_le_norm _) hw1)] at this
      rw [hw, Complex.add_im, latticePoint_im, this]; ring
    rw [hg1] at hvre
    have hvre' : (P.modulusChange g.depth P.baseModulus w).re = n * P.basePuncture / 48 - ((2 * j + k : ℤ) : ℝ) * (P.baseModulus / 2) := by
      rw [hvre]; push_cast; ring
    have hz : (2 * j + k : ℤ) = 0 := by
      by_contra hne
      have h3 : (1 : ℝ) ≤ |((2 * j + k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h4 : |((2 * j + k : ℤ) : ℝ) * (P.baseModulus / 2)| < 2 := by
        have e : ((2 * j + k : ℤ) : ℝ) * (P.baseModulus / 2) = n * P.basePuncture / 48 - (P.modulusChange g.depth P.baseModulus w).re := by
          rw [hvre']; ring
        obtain ⟨c1, c2⟩ := abs_lt.1 hre1
        rw [e, abs_lt]; constructor <;> nlinarith
      rw [abs_mul, abs_of_pos (by linarith : 0 < P.baseModulus / 2)] at h4
      nlinarith
    have hzr : (2 * j + k : ℝ) = 0 := by exact_mod_cast hz
    have hvpos : 0 < (P.modulusChange g.depth P.baseModulus w).re := by
      rw [hvre', hz]; simp only [Int.cast_zero, zero_mul, sub_zero]; positivity
    have h5 : 0 < (localCoordAtOne (exp (P.modulusChange g.depth P.baseModulus w))).re := (zero_lt_re_localCoordAtOne_exp_iff hA hv1).2 hvpos
    rw [hXX] at h5
    have h6 : 0 < (localCoordAtOne (exp w)).re := by
      unfold radialNeckMap at h5
      rw [Complex.re_mul_ofReal] at h5
      exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 h5
    have hwpos : 0 < w.re := (zero_lt_re_localCoordAtOne_exp_iff hA hw1).1 h6
    have hmono : StrictMono g.areaCoord := strictMono_of_deriv_pos g.deriv_areaCoord_pos
    have hS0 : g.areaCoord 0 = 0 := by have := g.areaCoord_neg 0; rw [neg_zero] at this; linarith
    have hSw : 0 < g.areaCoord w.re := by rw [← hS0]; exact hmono hwpos
    have hSz : g.areaCoord z.re = g.areaCoord w.re + j := by
      rw [hw, Complex.add_re, latticePoint_re, areaCoord_add_int_mul_depth]
    rw [ht, hg2, hSz]; linarith

lemma collarCoord_collarMapAtDepth (hT : P.GluingHypotheses g) (hD : P.CoordinateCorrespondence g) (hPar : P.PathParameterBounds g.depth) (hLate : P.IsStationaryAfterSix) (hl0 : 10 < P.baseModulus)
    (hs : 0 < P.basePuncture) (hs1 : P.basePuncture ≤ 1) (C : ℝ) : CollarCoord P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C := by
  intro σ hσ
  have hτ : 6 ≤ P.shiftedDepth g.depth σ := (hPar.rampTime_spec σ).2.2.1.1 hσ
  obtain ⟨hAB, -, hDom, -, -⟩ := hPar.collarLength_spec σ
  have hgd := hT.standardHypotheses.isAdmissible.arctanSinh_estimate_of_threshold_le _ hDom.1
  rw [hAB] at hgd
  have hpi := Real.pi_pos
  have hABpos : 0 < P.interpolatedCollarLength g.depth σ := by have := hgd.2; nlinarith
  constructor
  · intro θ n hn
    show P.complexCoordinate (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ) (P.modulusChange g.depth P.baseModulus (P.collarMapAtDepth g (θ, n))) = _
    rw [modulusChange_collarMapAtDepth hD, complexCoordinate_collarMap hLate hl0 hs hs1 _ hτ θ hn, hAB]
    show _ = 2 * (((TubeModelGeometry.arctanSinh n / (2 * π / P.interpolatedCollarLength g.depth σ) : ℝ) : ℂ) + ((θ + 2 / 3 * TubeModelGeometry.argStep n : ℝ) : ℂ) * I)
    have e1 : TubeModelGeometry.argStep n = π * (1 - smoothStep ((n + 1) / 2)) := by
      unfold TubeModelGeometry.argStep
      rw [show (1 - n) / 2 = 1 - (n + 1) / 2 by ring]
      exact congrArg _ (smoothStep_one_sub _)
    have e2 : TubeModelGeometry.arctanSinh n / (2 * π / P.interpolatedCollarLength g.depth σ) = P.interpolatedCollarLength g.depth σ / π * TubeModelGeometry.arctanSinh n / 2 := by
      field_simp
    rw [e1, e2]
    push_cast; ring
  · show TubeModelGeometry.arctanSinh 12 * 2 / (2 * π / P.interpolatedCollarLength g.depth σ) ≤ π / (2 * π / P.interpolatedCollarLength g.depth σ) - P.collarMargin
    have e1 : TubeModelGeometry.arctanSinh 12 * 2 / (2 * π / P.interpolatedCollarLength g.depth σ) = TubeModelGeometry.arctanSinh 12 * P.interpolatedCollarLength g.depth σ / π := by field_simp
    have e2 : π / (2 * π / P.interpolatedCollarLength g.depth σ) = P.interpolatedCollarLength g.depth σ / 2 := by field_simp
    rw [e1, e2]; exact hgd.1

end MonopoleEquations.CollarMap

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions MonopoleEquations.CollarMap

theorem collarConditions_holds [Fact DepthParameterHypotheses] [Fact GluingDictionary] [Fact LateTimeIndependence] [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] : CollarConditions := by
  intro P g hT C
  have hD : P.CoordinateCorrespondence g := (Fact.out : GluingDictionary) P g hT
  have hPar : P.PathParameterBounds g.depth := (Fact.out : DepthParameterHypotheses) P g hT
  have hLate : P.IsStationaryAfterSix := (Fact.out : LateTimeIndependence) P hT.standardHypotheses
  have hA : TwoArtanhHalfProperties := Fact.out
  have hN := hT.standardHypotheses.modulusChangeSpec
  have hl0 : 10 < P.baseModulus := hPar.scaleParameter_spec.2.2.2.2.1
  have hL : 10 < g.depth := lt_of_lt_of_le hl0 hPar.scaleParameter_spec.2.2.2.2.2
  have hpun := ((Fact.out : PunctureEstimatesHold) P.baseModulus hl0).puncturePos_bounds
  have hs : 0 < P.basePuncture := lt_of_lt_of_le (by positivity) hpun.1
  have hs1 : P.basePuncture ≤ 1 := hpun.2.trans (Real.exp_le_one_iff.2 (by linarith))
  refine ⟨⟨fun θ n _ => isLocalDiffeomorphAt_collarMapAtDepth hD hs _, fun θ n _ => collarMapAtDepth_add_two_pi hD hN hl0 hL θ n,
    fun θ n θ' n' j k hn hn' h => eq_of_collarMapAtDepth_eq_add_torusLattice hD hl0 hs hs1 θ n θ' n' j k hn hn' h,
    fun θ n _ => isReflection_collarMapAtDepth_neg hD θ n, fun θ n hn => collarMapAtDepth_mem_cuspComplementBoundedLog hT hD hLate hl0 hL hs hs1 θ hn,
    strictMono_collarMapAtDepth_im hD hN hl0 hL hs hs1,
    fun θ n h0 h12 => two_areaCoord_add_angularTwist_collarMapAtDepth_pos hD hN hA hl0 hL hs hs1 hT.twists_eq hT.areaCoord_eq θ n h0 h12⟩,
    collarCoord_collarMapAtDepth hT hD hPar hLate hl0 hs hs1 C⟩

instance instFactCollarConditions
    [Fact DepthParameterHypotheses] [Fact GluingDictionary] [Fact LateTimeIndependence] [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] : Fact CollarConditions :=
  ⟨collarConditions_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
