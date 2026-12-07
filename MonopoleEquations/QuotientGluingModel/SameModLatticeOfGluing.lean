import MonopoleEquations.QuotientGluingModel.SameModLatticeRelation
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ExtendedCoverInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

variable (g : GluingData)

theorem sameModLattice_of_horizontalGluing (hO : g.IsAdmissible) (hA : g.CutoffProfileProperties) (hN : g.FromNormalizedProperties) (hB : g.TubeNeighborProperties) {y y' : ComplexTwoSpace}
    {c d : LabeledPiece × ComplexTwoSpace} (hy : g.HasExtendedCoverCoords y c) (hy' : g.HasExtendedCoverCoords y' d)
    (h : g.TubeGluing .horizontal .horizontalNegDeck true (fun p p' => p' = horizontalGluingMap p) c d) : SameModLattice g y y' := by
  obtain ⟨-, -, -, -, -, p, hp, p', hp', hpc, hpd, -, rfl⟩ := h
  rcases hy with ⟨-, ⟨-, q, hq, j, hqc, hq2, hy1⟩ | ⟨-, q, hq, j, k, hqc, -⟩⟩
  swap
  · exact (normalizedTubeChart_ne_of_not_neighbor g hB (by decide) (by decide) hp hq (hpc.trans hqc.symm)).elim
  rcases hy' with ⟨-, ⟨-, s, hs, j', hsd, -⟩ | ⟨-, r, hr, j', k', hrd, hn', hr2, hy1'⟩⟩
  · exact (normalizedTubeChart_ne_of_not_neighbor g hB (by decide) (by decide) hp' hs (hpd.trans hsd.symm)).elim
  obtain ⟨hnear, hX0, hr1, hXr⟩ :=
    crossing_coords_of_horizontalGluingMap g hO hA hN hp hq (hpc.trans hqc.symm) hp' hr (hpd.trans hrd.symm)
  have hc : g.params.cutoffRadius < 1 / 1000 := hA.tubeRadius_bounds.2.2.1
  have hlg : |logNorm q.2| < 1 := abs_logNorm_lt_one_of_norm_sub_one_lt (by linarith)
  have hy1e : y.1 = q.1 := by
    rw [hy1, areaTwist_areaCoord_eq_zero_of_abs_lt_one g hlg]; simp
  refine ⟨by rw [hy1', hr1, Complex.conj_conj, hy1e], ?_⟩
  set ζ := localCoordAtOne (exp (y'.2 - g.torusLattice j' k')) with hζ
  have hq0 : (g.expNegDepth : ℂ) ≠ 0 := expNegDepth_ofReal_ne_zero g
  have hXr0 : localCoordAtOne r.2 ≠ 0 := by
    rw [hXr]; exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ hq0)) ((map_ne_zero _).2 hX0)
  have hζ0 : ζ ≠ 0 := by
    intro h0; apply hXr0; rw [hr2, h0, horizontalNegBaseCoord_zero]; simp [localCoordAtOne]
  have hden := two_mul_conj_add_expNegDepth_sq_ne_zero g (hr2 ▸ hr.1)
  have e : -(g.expNegDepth : ℂ) ^ 2 / conj ζ = -(g.expNegDepth : ℂ) ^ 2 / conj (localCoordAtOne q.2) := by
    rw [← localCoordAtOne_horizontalNegBaseCoord g hζ0 hden, ← hr2, hXr]
  have hcz : conj ζ ≠ 0 := (map_ne_zero _).2 hζ0
  have hcx : conj (localCoordAtOne q.2) ≠ 0 := (map_ne_zero _).2 hX0
  rw [div_eq_div_iff hcz hcx] at e
  have e2 : conj ζ = conj (localCoordAtOne q.2) := by
    have hq2' : -(g.expNegDepth : ℂ) ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero _ hq0)
    apply mul_left_cancel₀ hq2'; linear_combination -e
  have e3 : ζ = localCoordAtOne q.2 := by simpa using congrArg conj e2
  have e4 := eq_of_localCoordAtOne_eq e3 (exp_add_one_ne_zero_of_norm_lt_one hn') (add_one_ne_zero_of_localCoordAtOne_ne_zero hX0)
  rw [hq2] at e4
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e4
  refine ⟨j' - j, k' + n, ?_⟩
  unfold GluingData.torusLattice at hn ⊢; push_cast; linear_combination hn

theorem sameModLattice_of_verticalGluing (hO : g.IsAdmissible) (hA : g.CutoffProfileProperties) (hB : g.TubeNeighborProperties) (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties)
    (hJ : TubeChartsCompatibleAtCrossings) {y y' : ComplexTwoSpace} {c d : LabeledPiece × ComplexTwoSpace} (hy : g.HasExtendedCoverCoords y c) (hy' : g.HasExtendedCoverCoords y' d)
    (h : g.TubeGluing .verticalInvDeck .vertical false (fun p p' => p' = verticalGluingMap p) c d) : SameModLattice g y y' := by
  obtain ⟨-, -, hl, hca, -, p, hp, p', hp', hpc, hpd, hlr, rfl⟩ := h
  rcases hy' with ⟨-, ⟨hd1, s, hs, j', hsd, hs2, hy1'⟩ | ⟨-, r, hr, j', k', hrd, -⟩⟩
  swap
  · exact (normalizedTubeChart_ne_of_not_neighbor g hB (by decide) (by decide) hp' hr (hpd.trans hrd.symm)).elim
  rcases hy with ⟨-, ⟨-, q, hq, j, hqc, hq2, hy1⟩ | ⟨hc1, q, hq, j, k, hqc, -⟩⟩
  swap
  · rw [hd1, hc1] at hl; simp at hl
  have hpS : p ∈ g.tubeStrip .verticalInvDeck 1 := mem_tubeStrip_of_scaledLogNorm_lt_one g hM hp (hpc ▸ hca) hlr
  obtain ⟨hper, hW⟩ := (hJ g hO).2.2 p hpS q hq (hpc.trans hqc.symm)
  have e : s = g.horizontalDeckPeriodMap q := hS.injOn_normalizedTubeChart .horizontalDeck hs hper (hsd.trans (hpd.symm.trans hW))
  subst e
  have hq20 : q.2 ≠ 0 := hq.1
  have hL : logNorm (g.expNegDepth * q.2) = logNorm q.2 + ((-1 : ℤ) : ℝ) * g.depth := by
    rw [logNorm_mul (expNegDepth_ofReal_ne_zero g) hq20, logNorm_expNegDepth]; push_cast; ring
  have hbe : g.twists.areaTwist (g.areaCoord (logNorm (g.expNegDepth * q.2))) = g.twists.areaTwist (g.areaCoord (logNorm q.2)) + ((-1 : ℤ) : ℝ) := by
    rw [hL, areaCoord_add_int_mul_depth, areaTwist_add_int]
  refine ⟨?_, ?_⟩
  · rw [hy1', hy1]
    simp only [GluingData.horizontalDeckPeriodMap]
    rw [hbe, exp_pi_mul_add_int_mul_I]
    simp
  · simp only [GluingData.horizontalDeckPeriodMap] at hs2
    have e1 : exp (y'.2 - j' * g.depth) = exp ((y.2 - j * g.depth) + (-g.depth : ℝ)) := by
      rw [← hs2, Complex.exp_add, ← hq2, ← Complex.ofReal_exp]; unfold GluingData.expNegDepth; ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e1
    refine ⟨j' - j - 1, n, ?_⟩
    unfold GluingData.torusLattice; push_cast at hn ⊢; linear_combination hn

end MonopoleEquations.ExtendedCoverInjectivity
