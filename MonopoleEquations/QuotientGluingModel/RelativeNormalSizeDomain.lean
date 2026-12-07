import MonopoleEquations.QuotientGluingModel.PairGluingRelation
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ExtendedCoverCharts
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

theorem localCoordAtOne_horizontalNegBaseCoord_zero : localCoordAtOne (g.horizontalNegBaseCoord 0) = 0 := by
  have hq := expNegDepth_sq_ne_zero g
  simp [GluingData.horizontalNegBaseCoord, localCoordAtOne, hq]

theorem relativeNormalSize_horizontalDeck_eq_of_norm_eq {x x' : ℂ} (w : ℂ) (h : ‖x‖ = ‖x'‖) :
    relativeNormalSize g.params .horizontalDeck (g.fromNormalized .horizontalDeck (x, w)) = relativeNormalSize g.params .horizontalDeck (g.fromNormalized .horizontalDeck (x', w)) := by
  simp only [relativeNormalSize, GluingData.fromNormalized, norm_div, norm_mul, h]

theorem relativeNormalSize_horizontalNeg_eq_of_norm_eq {x x' : ℂ} (w : ℂ) (h : ‖x‖ = ‖x'‖) :
    relativeNormalSize g.params .horizontalNeg (g.fromNormalized .horizontalNeg (x, w)) = relativeNormalSize g.params .horizontalNeg (g.fromNormalized .horizontalNeg (x', w)) := by
  simp only [relativeNormalSize, GluingData.fromNormalized, norm_mul, h]

theorem mem_normalizedTubeDomain_of_relativeNormalSize_lt (hNr : g.FromNormalizedProperties) (D : TubeFace) (hD : tubeDomain g.params D = horizontalTubeDomain g.params)
    (hr : ∀ P, relativeNormalSize g.params D P = ‖P.1‖ * max 1 ‖P.2‖) {p : ComplexTwoSpace} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) (h3 : p.2 ≠ 1)
    (hrel : relativeNormalSize g.params D (g.fromNormalized D p) < tubeRadius g.params) : p ∈ g.normalizedTubeDomain D := by
  obtain ⟨a, b, c⟩ := (hNr.bijOn_fromNormalized D).mapsTo (show p ∈ {p : ComplexTwoSpace | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} from ⟨h1, h2, h3⟩)
  refine ⟨h2, h3, ?_⟩
  rw [hD]; exact ⟨a, by rw [← hr]; exact hrel, b, c⟩

theorem mem_extendedCoverDomain_of_relativeNormalSize_lt (hX : MemMiddleDomainIffTubeCoords) (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) (hNr : g.FromNormalizedProperties) {y : ComplexTwoSpace} (h1 : y.1 ≠ 0)
    (h2 : -1 < g.scaledLogNorm y.1) (hZ : y.2 ∈ g.cuspComplement)
    (H23 : ∀ j : ℤ, |y.2.re - j * g.depth| ≤ g.depth / 2 → -1 < g.neighborOffset .horizontalDeck 2 (exp (y.2 - j * g.depth)) →
      relativeNormalSize g.params .horizontalDeck (g.fromNormalized .horizontalDeck (y.1, exp (y.2 - j * g.depth))) < tubeRadius g.params)
    (H13 : ∀ j k : ℤ, ‖y.2 - g.torusLattice j k‖ < 1 → g.neighborOffset .horizontalDeck 2 (exp (y.2 - g.torusLattice j k)) ≤ -1 ∨ y.2 = g.torusLattice j k →
      relativeNormalSize g.params .horizontalNeg (g.fromNormalized .horizontalNeg (y.1, g.horizontalNegBaseCoord (localCoordAtOne (exp (y.2 - g.torusLattice j k))))) < tubeRadius g.params) :
    y ∈ g.extendedCoverDomain := by
  have hL := hP.depth_ge
  have hL0 : 0 < g.depth := by linarith
  set j : ℤ := round (y.2.re / g.depth) with hj
  set w := exp (y.2 - j * g.depth) with hw
  have hjr : |y.2.re - j * g.depth| ≤ g.depth / 2 := by
    have := abs_sub_round (y.2.re / g.depth)
    rw [← hj] at this
    have e : y.2.re - j * g.depth = (y.2.re / g.depth - j) * g.depth := by field_simp
    rw [e, abs_mul, abs_of_pos hL0]; nlinarith
  have hlw : g.scaledLogNorm w = (y.2.re - j * g.depth) / (g.depth / 1000) := by rw [hw, scaledLogNorm_exp]; simp
  have hlw' : |g.scaledLogNorm w| ≤ 500 := by
    rw [hlw, abs_div, abs_of_pos (by positivity : (0:ℝ) < g.depth / 1000), div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hw1, hw2⟩ := abs_le.mp hlw'
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  by_cases hc : w ≠ 1 ∧ -1 < g.scaledLogNorm (localCoordAtOne w) + 1000
  · set p : ComplexTwoSpace := (y.1 * exp (-(π * g.twists.areaTwist (g.areaCoord (logNorm w))) * I), w) with hpdef
    have hp1 : p.1 ≠ 0 := mul_ne_zero h1 (Complex.exp_ne_zero _)
    have hpl : g.scaledLogNorm p.1 = g.scaledLogNorm y.1 := by
      have := scaledLogNorm_mul_exp_mul_I g y.1 (-(π * g.twists.areaTwist (g.areaCoord (logNorm w)))); push_cast at this; exact this
    have hrel : relativeNormalSize g.params .horizontalDeck (g.fromNormalized .horizontalDeck p) < tubeRadius g.params := by
      rw [relativeNormalSize_horizontalDeck_eq_of_norm_eq g w (x' := y.1) (by
        show ‖y.1 * exp (-(π * g.twists.areaTwist (g.areaCoord (logNorm w))) * I)‖ = ‖y.1‖
        have := Complex.norm_exp_ofReal_mul_I (-(π * g.twists.areaTwist (g.areaCoord (logNorm w))))
        push_cast at this
        rw [norm_mul, this, mul_one])]
      exact H23 j hjr (by rw [neighborOffset_horizontalDeck_two]; exact hc.2)
    have hpd : p ∈ g.normalizedTubeDomain .horizontalDeck := mem_normalizedTubeDomain_of_relativeNormalSize_lt g hNr .horizontalDeck rfl (fun _ => rfl) hp1 hw0 hc.1 hrel
    have hpM := mem_middleDomain_horizontalDeck_of_scaledLogNorm_bounds g hX hg hpd (by rw [hpl]; exact h2) (show -501 < g.scaledLogNorm w by linarith)
      (show g.scaledLogNorm w < 501 by linarith) hc.2
    refine ⟨((.middle, true), g.normalizedTubeChart .horizontalDeck p), hpM, Or.inl ⟨rfl, p, hpd, j, rfl, rfl, ?_⟩⟩
    simp only [hpdef]
    rw [mul_assoc, ← Complex.exp_add]
    rw [show -(↑π * ↑(g.twists.areaTwist (g.areaCoord (logNorm w)))) * I + ↑π * ↑(g.twists.areaTwist (g.areaCoord (logNorm w))) * I = 0 by ring,
      Complex.exp_zero, mul_one]
  · have hB : w = 1 ∨ g.scaledLogNorm (localCoordAtOne w) ≤ -1001 := by
      by_cases h : w = 1
      · exact Or.inl h
      · right; by_contra h'; exact hc ⟨h, by linarith⟩
    have hXw : ‖localCoordAtOne w‖ ≤ 1 / 10 ∧ w + 1 ≠ 0 ∧ (localCoordAtOne w ≠ 0 → g.scaledLogNorm (localCoordAtOne w) ≤ -1001) := by
      rcases hB with h | h
      · refine ⟨by simp [h, localCoordAtOne], by rw [h]; norm_num, fun h' => (h' (by simp [h, localCoordAtOne])).elim⟩
      · have h0 : localCoordAtOne w ≠ 0 := by intro e; rw [e, scaledLogNorm_zero] at h; norm_num at h
        refine ⟨(norm_le_exp_of_scaledLogNorm_le g hL0 h0 h).trans (exp_neg_mul_depth_le_one_tenth g (by norm_num) hL), ?_, fun _ => h⟩
        intro e; apply h0; simp [localCoordAtOne, e]
    obtain ⟨hs, hw1', hlr⟩ := hXw
    obtain ⟨hz0, hz1⟩ := norm_log_two_add_div_two_sub_lt_one hs
    rw [two_add_div_two_sub_localCoordAtOne hw1'] at hz0 hz1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hz1.trans hw).symm
    have hyl : y.2 - g.torusLattice j n = log w := by
      simp only [GluingData.torusLattice]; linear_combination hn
    have hex : exp (y.2 - g.torusLattice j n) = w := by rw [hyl, hz1]
    have hn1 : ‖y.2 - g.torusLattice j n‖ < 1 := by rw [hyl]; exact hz0
    obtain ⟨hZ1, hZ2, hZ3⟩ := hZ j n hn1
    rw [hex] at hZ1 hZ2 hZ3
    obtain ⟨hd, hb0, hb1⟩ := horizontalNegBaseCoord_ne_zero_and_ne_one g hZ1 hZ2
    have hcond : g.neighborOffset .horizontalDeck 2 (exp (y.2 - g.torusLattice j n)) ≤ -1 ∨ y.2 = g.torusLattice j n := by
      rcases hB with h | h
      · right
        have : y.2 - g.torusLattice j n = 0 := by rw [hyl, h, Complex.log_one]
        linear_combination this
      · left; rw [hex, neighborOffset_horizontalDeck_two]; linarith
    have hrel0 := H13 j n hn1 hcond
    rw [hex] at hrel0
    set p : ComplexTwoSpace := (conj y.1, g.horizontalNegBaseCoord (localCoordAtOne w)) with hpdef
    have hrel : relativeNormalSize g.params .horizontalNeg (g.fromNormalized .horizontalNeg p) < tubeRadius g.params := by
      rw [relativeNormalSize_horizontalNeg_eq_of_norm_eq g _ (x' := y.1) (by simp [hpdef])]; exact hrel0
    have hp1 : p.1 ≠ 0 := by simpa [hpdef] using h1
    have hpd : p ∈ g.normalizedTubeDomain .horizontalNeg := mem_normalizedTubeDomain_of_relativeNormalSize_lt g hNr .horizontalNeg rfl (fun _ => rfl) hp1 hb0 hb1 hrel
    have hXb : -1 < g.scaledLogNorm (localCoordAtOne p.2) + 1000 := by
      by_cases h0 : localCoordAtOne w = 0
      · simp only [hpdef]; rw [h0, localCoordAtOne_horizontalNegBaseCoord_zero, scaledLogNorm_zero]; norm_num
      · simp only [hpdef]; rw [localCoordAtOne_horizontalNegBaseCoord g h0 hd, scaledLogNorm_neg_expNegDepth_sq_div g hL0.ne' (by simpa using h0), scaledLogNorm_conj]
        linarith [hlr h0]
    have hpM := mem_middleDomain_horizontalNeg_of_scaledLogNorm_bounds g hX hg hpd (by simp only [hpdef]; rw [scaledLogNorm_conj]; exact h2) hZ3 hXb
    exact ⟨((.middle, false), g.normalizedTubeChart .horizontalNeg p), hpM,
      Or.inr ⟨rfl, p, hpd, j, n, rfl, hn1, by rw [hex], by simp [hpdef]⟩⟩

end MonopoleEquations.ExtendedCoverCharts
