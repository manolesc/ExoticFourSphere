import MonopoleEquations.CollarDepthCharts.TorusLatticeBounds
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CollarDomainCover
open MonopoleEquations.BubbleGluing

structure CoverConditions (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (X : ExtendedCollar g) : Prop where
  params_eq : g.params = c.parameters
  thousand_le_depth : 1000 ≤ g.depth
  sixteenthRoot_pos : 0 < sixteenthRoot g.depth
  initialDepth_nonneg : 0 ≤ c.initialDepth
  two_mul_initialDepth_add_three_le : 2 * c.initialDepth + 3 ≤ 3 / 2 * sixteenthRoot g.depth
  sixteenthRoot_le_depth : 3 / 2 * sixteenthRoot g.depth ≤ 5 / 4 * g.depth
  initialDepth_add_one_le_depth : c.initialDepth + 1 ≤ 9 / 20 * g.depth
  extendedCoverCoordsProperties : g.ExtendedCoverCoordsProperties
  mem_middleDomain_iff : ∀ D, ∀ p ∈ g.normalizedTubeDomain D, (g.normalizedTubeChart D p ∈ g.middleDomain ↔ -1 < g.scaledLogNorm p.1 ∧
    ∀ j, -1 < neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) ∧ 30 < ‖logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)‖)
  stripProperties : g.NormalizedTubeChartProperties
  normProperties : g.FromNormalizedProperties
  cutoffProfileProperties : g.CutoffProfileProperties
  middlePieceAwayFromCorners_subset : g.middlePieceAwayFromCorners ⊆ g.middleDomain
  depth_spec : ∀ D : TubeFace,
    (∀ u ∈ genericLocus, IsSmoothNear (c.depth D) u ∧ 0 ≤ c.depth D u ∧ (2 * c.initialDepth + 3 ≤ c.depth D u → ∃ p ∈ c.deepLocus D, tubeChart c.parameters D p = u) ∧
      (c.depth D u ≠ 0 → ∃ p ∈ tubeDomain c.parameters D, tubeChart c.parameters D p = u ∧ c.initialDepth < tubeLogWeight (depthThreshold c.parameters) D p)) ∧
    (∀ p ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p ∧
      (∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D p) = c.neighbourDepth D j p.2) ∧
      ∀ E, E ≠ D → (∀ j, E ≠ neighborFace D j) → c.depth E (tubeChart c.parameters D p) = 0) ∧
    ∀ S : ℝ, IsCompact {u ∈ genericLocus | ∀ D, c.depth D u ≤ S}
  mem_tubeDomain_of_mem_deepLocus : ∀ D, ∀ p ∈ c.deepLocus D, p ∈ tubeDomain c.parameters D
  depth_horizontal_eq_logConformalFactor : ∀ x a, g.HasExtendedCoverCoords (expChart x) a → (sixteenthRoot g.depth / 2 < logConformalFactor c g x ∨ sixteenthRoot g.depth / 2 < c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2) →
    (secondComplexCoordinate x ∈ g.cuspComplement → c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2 = logConformalFactor c g x ∧
      (a.1.2 = false → c.depth .verticalDeck a.2 + c.depth .verticalInvDeck a.2 = be (secondComplexCoordinate x) ∧ c.depth .horizontalDeck a.2 = 0) ∧
      (a.1.2 = true → be (secondComplexCoordinate x) = 0 ∧ c.depth .horizontalNeg a.2 = 0) ∧
      ∃ p ∈ c.deepLocus (if a.1.2 then .horizontalDeck else .horizontalNeg), tubeChart c.parameters (if a.1.2 then .horizontalDeck else .horizontalNeg) p = a.2 ∧
        tubeLogWeight c.initialDepth (if a.1.2 then .horizontalDeck else .horizontalNeg) p = logConformalFactor c g x)
  strictMono_heightProfile : StrictMono X.heightFunction
  foldRelated_collarChart : ∀ y ∈ truncatedSlab 11, IsFoldRelated g (X.collarChart y) (X.collarChart (TubeModelGeometry.negPlaneInvolution y))

theorem logNorm_nonneg_of_scaledLogNorm_nonneg {g : GluingData} (hL : 0 < g.depth) {z : ℂ} (h : 0 ≤ g.scaledLogNorm z) : 0 ≤ logNorm z := by
  unfold GluingData.scaledLogNorm GluingData.heightUnit at h
  have hp : (0 : ℝ) < g.depth / 1000 := by linarith
  have := mul_nonneg h hp.le
  rwa [div_mul_cancel₀ _ hp.ne'] at this

theorem exists_relAfterWalls_cover_of_mem_middleDomain {c : ConstantChoice} {g : GluingData} {be : ℂ → ℝ} {X : ExtendedCollar g} (H : CoverConditions c g be X) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain)
    (b : Bool) {x : RealFourSpace} (hz : secondComplexCoordinate x ∈ g.cuspComplementBoundedLog) (hx0 : 0 ≤ x 0) (hl : 7 / 5 * sixteenthRoot g.depth ≤ logConformalFactor c g x)
    (hx : g.HasExtendedCoverCoords (expChart x) ((.middle, b), u)) :
    ∃ b a, g.RelAfterWalls a ((.middle, b), u) ∧
      ((∃ x ∈ innerRegion c X, g.HasExtendedCoverCoords (expChart x) a) ∨ ∃ y ∈ prongChartDomain, 0 ≤ y 2 ∧ evenCoordsNorm y ≤ 6 ∧ g.HasExtendedCoverCoords (expChart (X.collarChart y)) a) := by
  refine ⟨b, ((.middle, b), u), relAfterWalls_refl_of_mem_pieceDomain hu, ?_⟩
  by_cases ht : ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated g (X.collarChart y) x → 5 ≤ evenCoordsNorm y
  · exact Or.inl ⟨x, ⟨hz, hx0, hl, ht⟩, hx⟩
  · push Not at ht
    obtain ⟨y', hy', hrel, hr⟩ := ht
    exact Or.inr (exists_collarChart_hasExtendedCoverCoords_of_related X H.extendedCoverCoordsProperties H.strictMono_heightProfile H.foldRelated_collarChart hx0 hx hy' hrel hr)

end MonopoleEquations.CollarDomainCover

namespace MonopoleEquations.CollarDomainCover
open MonopoleEquations.BubbleGluing

theorem exists_relAfterWalls_cover_of_mem_middlePieceAwayFromCorners {c : ConstantChoice} {g : GluingData} {be : ℂ → ℝ} {X : ExtendedCollar g} (H : CoverConditions c g be X) {u : ComplexTwoSpace} (hu : u ∈ g.middlePieceAwayFromCorners)
    (hl : 3 / 2 * sixteenthRoot g.depth ≤ c.depth .horizontalDeck u) :
    ∃ b a, g.RelAfterWalls a ((.middle, b), u) ∧
      ((∃ x ∈ innerRegion c X, g.HasExtendedCoverCoords (expChart x) a) ∨ ∃ y ∈ prongChartDomain, 0 ≤ y 2 ∧ evenCoordsNorm y ≤ 6 ∧ g.HasExtendedCoverCoords (expChart (X.collarChart y)) a) := by
  have hL := H.thousand_le_depth
  have huMt := H.middlePieceAwayFromCorners_subset hu
  have huMp : u ∈ genericLocus := huMt.1
  obtain ⟨p, hpD, hpu⟩ := ((H.depth_spec .horizontalDeck).1 u huMp).2.2.1 (by linarith [H.two_mul_initialDepth_add_three_le])
  obtain ⟨p3, hp3, hp3e⟩ := H.normProperties.exists_fromNormalized_eq .horizontalDeck p (by rw [H.params_eq]; exact H.mem_tubeDomain_of_mem_deepLocus _ p hpD)
  have ht3 : g.normalizedTubeChart .horizontalDeck p3 = u := by unfold GluingData.normalizedTubeChart; rw [hp3e, H.params_eq]; exact hpu
  obtain ⟨y, hy⟩ := H.extendedCoverCoordsProperties.exists_of_mem_middleDomain.1 p3 hp3 (ht3 ▸ huMt)
  rw [ht3] at hy
  obtain ⟨hy10, -⟩ := H.extendedCoverCoordsProperties.fst_ne_zero_and_neg_one_lt_scaledLogNorm y _ hy
  rcases hy.2 with ⟨-, p', hp', j, hp'u, hp'2, hy1⟩ | ⟨h, -⟩
  swap
  · simp at h
  have hn : ‖y.1‖ = ‖p'.1‖ := by
    rw [hy1, norm_mul]
    have : ‖Complex.exp (↑π * ↑(g.twists.areaTwist (g.areaCoord (logNorm p'.2))) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [this, mul_one]
  have hlg : 0 ≤ logNorm p'.1 := logNorm_nonneg_of_scaledLogNorm_nonneg (by linarith) (hu.1.2 .horizontalDeck p' hp' hp'u)
  have hMt' := (H.mem_middleDomain_iff .horizontalDeck p' hp').mp (hp'u ▸ huMt)
  have e0 := (hMt'.2 0).1; have e1 := (hMt'.2 1).1; have e2 := (hMt'.2 2).1
  simp only [neighborLogRadius, GluingData.neighborOffset] at e0 e1 e2
  simp at e0 e1 e2
  rw [hp'2] at e0 e1 e2
  have hzB : y.2 ∈ g.cuspComplementBoundedLog := mem_cuspComplementBoundedLog_of_scaledLogNorm_exp_bounds hL (j := j) (by linarith) (by linarith) (by linarith)
  set x := logChartPoint y
  have hyx : expChart x = y := expChart_logChartPoint y hy10
  have hx0 : 0 ≤ x 0 := by rw [logChartPoint_zero]; unfold logNorm; rw [hn]; exact hlg
  have hzx : secondComplexCoordinate x = y.2 := secondComplexCoord_logChartPoint y
  have h13 := ((H.depth_spec .horizontalNeg).1 u huMp).2.1
  obtain ⟨hsum, -, htr, -⟩ := H.depth_horizontal_eq_logConformalFactor x ((.middle, true), u) (by rw [hyx]; exact hy)
    (Or.inr (by simp only; linarith [H.sixteenthRoot_pos])) (by rw [hzx]; exact hzB.1)
  obtain ⟨-, h130⟩ := htr rfl
  simp only at hsum h130
  exact exists_relAfterWalls_cover_of_mem_middleDomain H huMt true (by rw [hzx]; exact hzB) hx0 (by linarith [H.sixteenthRoot_pos]) (by rw [hyx]; exact hy)

end MonopoleEquations.CollarDomainCover

namespace MonopoleEquations.CollarDomainCover
open MonopoleEquations.BubbleGluing

theorem exists_relAfterWalls_of_deep_horizontalNeg {c : ConstantChoice} {g : GluingData} {be : ℂ → ℝ} {X : ExtendedCollar g} (H : CoverConditions c g be X) {u : ComplexTwoSpace} (hu : u ∈ g.middlePieceAwayFromCorners)
    (hl : 3 / 2 * sixteenthRoot g.depth ≤ c.depth .horizontalNeg u) (h23 : c.depth .horizontalDeck u < 3 / 2 * sixteenthRoot g.depth) (hnot : u ∉ modelFrameRegion c g (3 / 2) (9 / 20)) :
    ∃ b a, g.RelAfterWalls a ((.middle, b), u) ∧
      ((∃ x ∈ innerRegion c X, g.HasExtendedCoverCoords (expChart x) a) ∨ ∃ y ∈ prongChartDomain, 0 ≤ y 2 ∧ evenCoordsNorm y ≤ 6 ∧ g.HasExtendedCoverCoords (expChart (X.collarChart y)) a) := by
  have hL := H.thousand_le_depth
  have huMt := H.middlePieceAwayFromCorners_subset hu
  have huMp : u ∈ genericLocus := huMt.1
  obtain ⟨p, hpD, hpu⟩ := ((H.depth_spec .horizontalNeg).1 u huMp).2.2.1 (by linarith [H.two_mul_initialDepth_add_three_le])
  obtain ⟨p3, hp3, hp3e⟩ := H.normProperties.exists_fromNormalized_eq .horizontalNeg p (by rw [H.params_eq]; exact H.mem_tubeDomain_of_mem_deepLocus _ p hpD)
  have ht3 : g.normalizedTubeChart .horizontalNeg p3 = u := by unfold GluingData.normalizedTubeChart; rw [hp3e, H.params_eq]; exact hpu
  obtain ⟨y, hy⟩ := H.extendedCoverCoordsProperties.exists_of_mem_middleDomain.2 p3 hp3 (ht3 ▸ huMt)
  rw [ht3] at hy
  obtain ⟨hy10, -⟩ := H.extendedCoverCoordsProperties.fst_ne_zero_and_neg_one_lt_scaledLogNorm y _ hy
  rcases hy.2 with ⟨h, -⟩ | ⟨-, p', hp', j, k, hp'u, hz1, hp'2, hy1⟩
  · simp at h
  have hpp : p3 = p' := H.stripProperties.injOn_normalizedTubeChart .horizontalNeg hp3 hp' (ht3.trans hp'u.symm)
  subst hpp
  have hlg : 0 ≤ logNorm p3.1 := logNorm_nonneg_of_scaledLogNorm_nonneg (by linarith) (hu.1.2 .horizontalNeg p3 hp3 ht3)
  have hn2 : ‖p.2‖ = ‖p3.2‖ := by rw [← hp3e]; simp [GluingData.fromNormalized, Complex.norm_exp]
  have hs : logNorm p.2 = logNorm p3.2 := by unfold logNorm; rw [hn2]
  obtain ⟨hraw, hnb, -⟩ := (H.depth_spec .horizontalNeg).2.1 p hpD
  rw [hpu] at hraw hnb
  have h45 := hnb 0; have h25 := hnb 1
  simp [neighborFace, ConstantChoice.neighbourDepth, endDepth, isVertical] at h45 h25
  rw [hs] at h45 h25
  set s := logNorm p3.2 with hs_def
  by_cases hsum : c.depth .verticalDeck u + c.depth .verticalInvDeck u ≤ 9 / 20 * g.depth
  · have hsb : |s| ≤ 9 / 20 * g.depth / 2 := by
      apply abs_le_of_smoothRamp_add_le H.initialDepth_nonneg H.initialDepth_add_one_le_depth
      rw [← h25, ← h45]; linarith
    have hw : |g.scaledLogNorm (g.normalizedBaseCoord (y.2 - g.torusLattice j k))| ≤ 240 := by
      unfold GluingData.normalizedBaseCoord; rw [← hp'2]
      unfold GluingData.scaledLogNorm GluingData.heightUnit
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < g.depth / 1000), div_le_iff₀ (by linarith)]
      rw [← hs_def]; linarith
    have hw0 : g.normalizedBaseCoord (y.2 - g.torusLattice j k) ≠ 0 := by unfold GluingData.normalizedBaseCoord; rw [← hp'2]; exact hp3.1
    have hzB : y.2 ∈ g.cuspComplementBoundedLog := mem_cuspComplementBoundedLog_of_norm_sub_torusLattice_lt (by linarith) hz1 hw0 hw
    set x := logChartPoint y
    have hyx : expChart x = y := expChart_logChartPoint y hy10
    have hx0 : 0 ≤ x 0 := by rw [logChartPoint_zero, hy1]; unfold logNorm at hlg ⊢; rw [Complex.norm_conj]; exact hlg
    have hzx : secondComplexCoordinate x = y.2 := secondComplexCoord_logChartPoint y
    have h23n := ((H.depth_spec .horizontalDeck).1 u huMp).2.1
    obtain ⟨hsum', hfa, -, -⟩ := H.depth_horizontal_eq_logConformalFactor x ((.middle, false), u) (by rw [hyx]; exact hy)
      (Or.inr (by simp only; linarith [H.sixteenthRoot_pos])) (by rw [hzx]; exact hzB.1)
    obtain ⟨-, h230⟩ := hfa rfl
    simp only at hsum' h230
    exact exists_relAfterWalls_cover_of_mem_middleDomain H huMt false (by rw [hzx]; exact hzB) hx0 (by linarith [H.sixteenthRoot_pos]) (by rw [hyx]; exact hy)
  · exfalso
    push Not at hsum
    have hbig : 5 / 4 * g.depth < c.depth .horizontalNeg u := by
      by_contra hc; push Not at hc
      exact hnot ⟨huMt, ⟨hc, by linarith [H.sixteenthRoot_le_depth]⟩, h23, Or.inr hsum⟩
    have hsb : 9 / 20 * g.depth / 2 < |s| := by
      apply lt_abs_of_lt_smoothRamp_add H.initialDepth_nonneg
      rw [← h25, ← h45]; linarith
    have hq : 0 < g.expNegDepth := Real.exp_pos _
    have hraw' : c.depth .horizontalNeg u = -logNorm p.1 + rampedDepthCorrection c.initialDepth .horizontalNeg p.2 := by rw [hraw]; simp [tubeLogWeight, faceMultiplicity, isVertical]
    have hgam : rampedDepthCorrection c.initialDepth .horizontalNeg p.2 ≤ 0 := by
      unfold rampedDepthCorrection; have := smoothRamp_nonneg H.initialDepth_nonneg (endDepth .horizontalNeg (if isVertical .horizontalNeg then 2 else 1) p.2); linarith
    have hn1 : ‖p.1‖ = ‖p3.1‖ * g.expNegDepth * ‖cutoffOneSubAtThreePoints p3.2⁻¹‖ := by
      rw [← hp3e]; simp [GluingData.fromNormalized, Complex.norm_exp, abs_of_pos hq]
    have hp31 : p3.1 ≠ 0 := H.normProperties.fst_ne_zero_of_mem_normalizedTubeDomain .horizontalNeg p3 hp3
    have hp32 : p3.2 ≠ 0 := hp3.1
    have hn3 : ‖p3.2‖ = Real.exp s := by rw [hs_def]; unfold logNorm; rw [Real.exp_log (norm_pos_iff.mpr hp32)]
    have hlq : Real.log g.expNegDepth = -g.depth := by unfold GluingData.expNegDepth; rw [Real.log_exp]
    have hlg1 : logNorm p3.1 = Real.log ‖p3.1‖ := rfl
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0] at hsb
      have he : 100 ≤ Real.exp s := by have := Real.add_one_le_exp s; linarith
      have hsm : ‖p3.2⁻¹‖ ≤ cutoffRadius := by
        rw [norm_inv, hn3]; unfold cutoffRadius; rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) he
      rw [H.cutoffProfileProperties.cutoffOneSub_eq_one_of_norm_le _ (inv_ne_zero hp32) hsm] at hn1
      have : logNorm p.1 = logNorm p3.1 - g.depth := by
        unfold logNorm; rw [hn1]; simp only [norm_one, mul_one]
        rw [Real.log_mul (norm_ne_zero_iff.mpr hp31) hq.ne', hlq]; ring
      linarith
    · rw [abs_of_neg hs0] at hsb
      have he : 100 ≤ Real.exp (-s) := by have := Real.add_one_le_exp (-s); linarith
      have hlar : cutoffRadius⁻¹ ≤ ‖p3.2⁻¹‖ := by
        rw [norm_inv, hn3, ← Real.exp_neg]; unfold cutoffRadius; norm_num; exact he
      rw [H.cutoffProfileProperties.cutoffOneSub_eq_neg_of_le_norm _ hlar, norm_neg, norm_inv, hn3, ← Real.exp_neg] at hn1
      have : logNorm p.1 = logNorm p3.1 - g.depth - s := by
        unfold logNorm; rw [hn1]
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (norm_ne_zero_iff.mpr hp31) hq.ne',
          hlq, Real.log_exp]; ring
      linarith

end MonopoleEquations.CollarDomainCover

namespace MonopoleEquations.CollarDomainCover
open MonopoleEquations.BubbleGluing

theorem mem_modelFrameRegion_or_exists_relAfterWalls {c : ConstantChoice} {g : GluingData} {be : ℂ → ℝ} {X : ExtendedCollar g} (H : CoverConditions c g be X) :
    ∀ u ∈ g.middlePieceAwayFromCorners, u ∈ modelFrameRegion c g (3 / 2) (9 / 20) ∨ ∃ b a, g.RelAfterWalls a ((.middle, b), u) ∧
      ((∃ x ∈ innerRegion c X, g.HasExtendedCoverCoords (expChart x) a) ∨ ∃ y ∈ prongChartDomain, 0 ≤ y 2 ∧ evenCoordsNorm y ≤ 6 ∧ g.HasExtendedCoverCoords (expChart (X.collarChart y)) a) := by
  intro u hu
  by_cases hUM : u ∈ modelFrameRegion c g (3 / 2) (9 / 20)
  · exact Or.inl hUM
  right
  by_cases hA : 3 / 2 * sixteenthRoot g.depth ≤ c.depth .horizontalDeck u
  · exact exists_relAfterWalls_cover_of_mem_middlePieceAwayFromCorners H hu hA
  push Not at hA
  by_cases hB : 3 / 2 * sixteenthRoot g.depth ≤ c.depth .horizontalNeg u
  · exact exists_relAfterWalls_of_deep_horizontalNeg H hu hB hA hUM
  push Not at hB
  exact absurd ⟨H.middlePieceAwayFromCorners_subset hu, ⟨by linarith [H.sixteenthRoot_le_depth], by linarith [H.sixteenthRoot_le_depth]⟩, hA, Or.inl hB⟩ hUM

end MonopoleEquations.CollarDomainCover
