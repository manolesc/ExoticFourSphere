import MonopoleEquations.QuotientGluingModel.VerticalMidRegionCoordChange
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.VerticalMidRegion

theorem neg_three_le_logNorm_div (a b : ℂ) (ha : 1 ≤ ‖a‖) (hb : ‖b‖ ≤ 8) : -3 ≤ logNorm (a / b) := by
  by_cases h : b = 0
  · simp [h, logNorm]
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 h
  have h8 : (1 : ℝ) / 8 ≤ ‖a / b‖ := by
    rw [norm_div, le_div_iff₀ hb0]; nlinarith
  have hl : Real.log (1 / 8) ≤ Real.log ‖a / b‖ := Real.log_le_log (by norm_num) h8
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h3 : Real.log (1 / 8 : ℝ) = -(3 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  unfold logNorm; linarith

theorem norm_bounds_of_mem_midFaceBaseRegion {w : ℂ} (hw : w ∈ midFaceBaseRegion) : ‖w‖ ≤ 4 ∧ 1 / 2 ≤ ‖w - 1‖ ∧ 1 / 2 ≤ ‖w + 1‖ := hw

theorem sub_one_ne_zero_of_mem_midFaceBaseRegion {w : ℂ} (hw : w ∈ midFaceBaseRegion) : w - 1 ≠ 0 := by
  intro h; have := (norm_bounds_of_mem_midFaceBaseRegion hw).2.1; rw [h] at this; norm_num at this
theorem add_one_ne_zero_of_mem_midFaceBaseRegion {w : ℂ} (hw : w ∈ midFaceBaseRegion) : w + 1 ≠ 0 := by
  intro h; have := (norm_bounds_of_mem_midFaceBaseRegion hw).2.2; rw [h] at this; norm_num at this

theorem norm_add_ofReal_le_seven (w : ℂ) (a : ℝ) (hw : ‖w‖ ≤ 4) (ha : |a| ≤ 3) : ‖w + a‖ ≤ 7 := by
  calc ‖w + a‖ ≤ ‖w‖ + ‖(a : ℂ)‖ := norm_add_le _ _
    _ ≤ 7 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith

theorem norm_sub_one_le_of_mem_midFaceBaseRegion {u : ℂ} (hu : u ∈ midFaceBaseRegion) : ‖u - 1‖ ≤ 5 := by
  have := norm_sub_le u 1
  have h4 := (norm_bounds_of_mem_midFaceBaseRegion hu).1
  simp at this; linarith

theorem norm_add_one_le_of_mem_midFaceBaseRegion {u : ℂ} (hu : u ∈ midFaceBaseRegion) : ‖u + 1‖ ≤ 5 := by
  have := norm_add_le u 1
  have h4 := (norm_bounds_of_mem_midFaceBaseRegion hu).1
  simp at this; linarith

theorem conj_mem_midFaceBaseRegion {w : ℂ} (hw : w ∈ midFaceBaseRegion) : conj w ∈ midFaceBaseRegion := by
  obtain ⟨h4, hm, hp⟩ := norm_bounds_of_mem_midFaceBaseRegion hw
  refine ⟨by rw [Complex.norm_conj]; exact h4, ?_, ?_⟩
  · rw [show conj w - 1 = conj (w - 1) by simp, Complex.norm_conj]; exact hm
  · rw [show conj w + 1 = conj (w + 1) by simp, Complex.norm_conj]; exact hp

theorem neg_three_le_logNorm_addOne_div_subOne {u : ℂ} (hu : u ∈ midFaceBaseRegion) :
    -3 ≤ logNorm (transitionAtZero ((u + 1) / (u - 1))) ∧ -3 ≤ logNorm (transitionAtInfinity ((u + 1) / (u - 1))) ∧
      -3 ≤ logNorm (localCoordAtOne ((u + 1) / (u - 1))) := by
  obtain ⟨h4, hm, hp⟩ := norm_bounds_of_mem_midFaceBaseRegion hu
  have h1 := sub_one_ne_zero_of_mem_midFaceBaseRegion hu
  refine ⟨?_, ?_, ?_⟩
  · unfold transitionAtZero
    rw [show 2 * ((u + 1) / (u - 1)) = (2 * (u + 1)) / (u - 1) by ring,
      show (2 : ℂ) - (u + 1) / (u - 1) = (u - 3) / (u - 1) by field_simp; ring,
      div_div_div_cancel_right₀ h1]
    apply neg_three_le_logNorm_div
    · rw [norm_mul]; norm_num; linarith
    · have := norm_add_ofReal_le_seven u (-3) h4 (by norm_num)
      rw [show u - 3 = u + ((-3 : ℝ) : ℂ) by push_cast; ring]; linarith
  · unfold transitionAtInfinity
    rw [show 2 * ((u + 1) / (u - 1)) - 1 = (u + 3) / (u - 1) by field_simp; ring,
      div_div_eq_mul_div]
    apply neg_three_le_logNorm_div
    · rw [norm_mul]; norm_num; linarith
    · have := norm_add_ofReal_le_seven u 3 h4 (by norm_num)
      rw [show u + 3 = u + ((3 : ℝ) : ℂ) by push_cast; ring]; linarith
  · unfold localCoordAtOne
    rw [show 2 * ((u + 1) / (u - 1) - 1) = 4 / (u - 1) by field_simp; ring,
      show (u + 1) / (u - 1) + 1 = (2 * u) / (u - 1) by field_simp; ring,
      div_div_div_cancel_right₀ h1]
    apply neg_three_le_logNorm_div
    · norm_num
    · rw [norm_mul]; norm_num; linarith

theorem neg_three_le_logNorm_subOne_div_addOne {u : ℂ} (hu : u ∈ midFaceBaseRegion) :
    -3 ≤ logNorm (transitionAtZero ((u - 1) / (u + 1))) ∧ -3 ≤ logNorm (transitionAtInfinity ((u - 1) / (u + 1))) ∧
      -3 ≤ logNorm (localCoordAtOne ((u - 1) / (u + 1))) := by
  obtain ⟨h4, hm, hp⟩ := norm_bounds_of_mem_midFaceBaseRegion hu
  have h1 := add_one_ne_zero_of_mem_midFaceBaseRegion hu
  refine ⟨?_, ?_, ?_⟩
  · unfold transitionAtZero
    rw [show 2 * ((u - 1) / (u + 1)) = (2 * (u - 1)) / (u + 1) by ring,
      show (2 : ℂ) - (u - 1) / (u + 1) = (u + 3) / (u + 1) by field_simp; ring,
      div_div_div_cancel_right₀ h1]
    apply neg_three_le_logNorm_div
    · rw [norm_mul]; norm_num; linarith
    · have := norm_add_ofReal_le_seven u 3 h4 (by norm_num)
      rw [show u + 3 = u + ((3 : ℝ) : ℂ) by push_cast; ring]; linarith
  · unfold transitionAtInfinity
    rw [show 2 * ((u - 1) / (u + 1)) - 1 = (u - 3) / (u + 1) by field_simp; ring,
      div_div_eq_mul_div]
    apply neg_three_le_logNorm_div
    · rw [norm_mul]; norm_num; linarith
    · have := norm_add_ofReal_le_seven u (-3) h4 (by norm_num)
      rw [show u - 3 = u + ((-3 : ℝ) : ℂ) by push_cast; ring]; linarith
  · unfold localCoordAtOne
    rw [show 2 * ((u - 1) / (u + 1) - 1) = -4 / (u + 1) by field_simp; ring,
      show (u - 1) / (u + 1) + 1 = (2 * u) / (u + 1) by field_simp; ring,
      div_div_div_cancel_right₀ h1]
    apply neg_three_le_logNorm_div
    · norm_num
    · rw [norm_mul]; norm_num; linarith

theorem neg_three_le_logNorm_negTwo_div_subOne {u : ℂ} (hu : u ∈ midFaceBaseRegion) :
    -3 ≤ logNorm (transitionAtZero (-2 / (u - 1))) ∧ -3 ≤ logNorm (localCoordAtOne (-2 / (u - 1))) := by
  obtain ⟨h4, hm, hp⟩ := norm_bounds_of_mem_midFaceBaseRegion hu
  have h1 := sub_one_ne_zero_of_mem_midFaceBaseRegion hu
  refine ⟨?_, ?_⟩
  · unfold transitionAtZero
    rw [show 2 * (-2 / (u - 1)) = (-4) / (u - 1) by ring,
      show (2 : ℂ) - -2 / (u - 1) = (2 * u) / (u - 1) by field_simp; ring,
      div_div_div_cancel_right₀ h1]
    apply neg_three_le_logNorm_div
    · norm_num
    · rw [norm_mul]; norm_num; linarith
  · unfold localCoordAtOne
    rw [show 2 * (-2 / (u - 1) - 1) = (-2 * (u + 1)) / (u - 1) by field_simp; ring,
      show -2 / (u - 1) + 1 = (u - 3) / (u - 1) by field_simp; ring,
      div_div_div_cancel_right₀ h1]
    apply neg_three_le_logNorm_div
    · rw [norm_mul]; norm_num; linarith
    · have := norm_add_ofReal_le_seven u (-3) h4 (by norm_num)
      rw [show u - 3 = u + ((-3 : ℝ) : ℂ) by push_cast; ring]; linarith

theorem norm_addOne_div_subOne_sub_one_ge {u : ℂ} (hu : u ∈ midFaceBaseRegion) : 1 / 10 ≤ ‖(u + 1) / (u - 1) - 1‖ := by
  have h1 := sub_one_ne_zero_of_mem_midFaceBaseRegion hu
  have h5 := norm_sub_one_le_of_mem_midFaceBaseRegion hu
  have hp : 0 < ‖u - 1‖ := norm_pos_iff.2 h1
  rw [show (u + 1) / (u - 1) - 1 = 2 / (u - 1) by field_simp; ring, norm_div, le_div_iff₀ hp]
  norm_num; linarith

theorem norm_subOne_div_addOne_sub_one_ge {u : ℂ} (hu : u ∈ midFaceBaseRegion) : 1 / 10 ≤ ‖(u - 1) / (u + 1) - 1‖ := by
  have h1 := add_one_ne_zero_of_mem_midFaceBaseRegion hu
  have h5 := norm_add_one_le_of_mem_midFaceBaseRegion hu
  have hp : 0 < ‖u + 1‖ := norm_pos_iff.2 h1
  rw [show (u - 1) / (u + 1) - 1 = -2 / (u + 1) by field_simp; ring, norm_div, le_div_iff₀ hp]
  norm_num; linarith

theorem norm_negTwo_div_subOne_sub_one_ge {u : ℂ} (hu : u ∈ midFaceBaseRegion) : 1 / 10 ≤ ‖-2 / (u - 1) - 1‖ := by
  have h1 := sub_one_ne_zero_of_mem_midFaceBaseRegion hu
  have h5 := norm_sub_one_le_of_mem_midFaceBaseRegion hu
  have hp : 0 < ‖u - 1‖ := norm_pos_iff.2 h1
  have := (norm_bounds_of_mem_midFaceBaseRegion hu).2.2
  rw [show -2 / (u - 1) - 1 = -(u + 1) / (u - 1) by field_simp; ring, norm_div, norm_neg,
    le_div_iff₀ hp]
  linarith

theorem ne_one_of_norm_sub_one_ge {f : ℂ} (h : 1 / 10 ≤ ‖f - 1‖) : f ≠ 1 := by
  intro e; rw [e, sub_self, norm_zero] at h; norm_num at h

theorem neckProfileAtZero_eq_zero_of_logNorm_ge (g : GluingData) (hP : g.CutoffProfileProperties) (f : ℂ) (h1 : -3 ≤ logNorm (localCoordAtOne f)) (h2 : -3 ≤ logNorm (transitionAtZero f)) :
    neckProfileAtZero f = 0 := by
  unfold neckProfileAtZero; rw [hP.smoothRamp_eq_zero_of_le _ (by linarith), hP.smoothRamp_eq_zero_of_le _ (by linarith)]; ring

theorem neckProfileAtInfinity_eq_zero_of_logNorm_ge (g : GluingData) (hP : g.CutoffProfileProperties) (f : ℂ) (h1 : -3 ≤ logNorm (localCoordAtOne f)) (h2 : -3 ≤ logNorm (transitionAtInfinity f)) :
    neckProfileAtInfinity f = 0 := by
  unfold neckProfileAtInfinity; rw [hP.smoothRamp_eq_zero_of_le _ (by linarith), hP.smoothRamp_eq_zero_of_le _ (by linarith)]; ring

theorem neg_one_le_scaledLogNorm_of_logNorm_ge (g : GluingData) (hP : g.CutoffProfileProperties) (z : ℂ) (h : -3 ≤ logNorm z) : -1 ≤ g.scaledLogNorm z := by
  have hL := hP.depth_ge
  have hr : 100 ≤ g.heightUnit := by unfold GluingData.heightUnit; linarith
  unfold GluingData.scaledLogNorm; rw [le_div_iff₀ (by linarith)]; nlinarith

theorem neighborOffset_ge_of_scaledLogNorm_ge (g : GluingData) (D : TubeFace) (hD : D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv ∨ D = .verticalInvDeck) (f : ℂ)
    (h0 : -1 ≤ g.scaledLogNorm (transitionAtZero f)) (h1 : -1 ≤ g.scaledLogNorm (transitionAtInfinity f)) (h2 : -1 ≤ g.scaledLogNorm (localCoordAtOne f)) :
    ∀ j, 70 ≤ g.neighborOffset D j f := by
  intro j
  rcases hD with rfl | rfl | rfl | rfl <;> fin_cases j <;> simp [GluingData.neighborOffset] <;> linarith

theorem neighborLogRadius_zero_pos (D : TubeFace) (j : Fin 3) (e : ℝ) (he : 0 < e) : 0 < neighborLogRadius D j 0 e := by
  cases D <;> fin_cases j <;> simp [neighborLogRadius] <;> linarith

theorem cutLevel_le (D : TubeFace) (j : Fin 3) : cutLevel D j ≤ 70 := by
  cases D <;> fin_cases j <;> simp [cutLevel] <;> norm_num

theorem truncLogRadius_pos_of_scaledLogNorm_eq_zero (g : GluingData) (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) (D D' : TubeFace) (hne : D ≠ D') (p : ComplexTwoSpace)
    (hp : p ∈ g.normalizedTubeDomain D) (h0 : g.scaledLogNorm p.1 = 0) (her : ∀ j, 70 ≤ g.neighborOffset D j p.2) :
    0 < g.truncLogRadius D' 1 (g.normalizedTubeChart D p) := by
  by_cases hT : g.normalizedTubeChart D p ∈ tube g.params D'
  · rw [← hS.image_normalizedTubeChart D'] at hT
    obtain ⟨p', hp', he⟩ := hT
    rw [← he, hS.truncLogRadius_normalizedTubeChart D' 1 p' hp']
    obtain ⟨j, -, hl, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D D' hne p hp p' hp' he.symm
    rw [hl, h0]
    exact lt_min (neighborLogRadius_zero_pos D j _ (by linarith [her j])) one_pos
  · rw [hS.truncLogRadius_of_not_mem_tube D' 1 _ hT]; exact one_pos

theorem normalizedTubeChart_mem_offFixedPiece [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] (g : GluingData) (hg : g.IsAdmissible) (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties)
    (C : FixedCurveCollar g) {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X]
    (M : QuotientModel g C X) (D : TubeFace) (hD13 : D ≠ .horizontalNeg) (hD23 : D ≠ .horizontalDeck) (p : ComplexTwoSpace) (h1 : ‖p.1‖ = 1)
    (hp0 : p.2 ≠ 0) (hp1 : p.2 ≠ 1) (her : ∀ j, 70 ≤ g.neighborOffset D j p.2) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ M.offFixedPieceAwayFromCorners := by
  have hp10 : p.1 ≠ 0 := by intro h; rw [h, norm_zero] at h1; norm_num at h1
  have hm := (Fact.out : TubeCoordMembership) g hg D p hp10 hp0 hp1
  have hlr : g.scaledLogNorm p.1 = 0 := by simp [GluingData.scaledLogNorm, logNorm, h1]
  have hPP := (hm.1 (by rw [hlr]; norm_num)).2
    ⟨hlr.ge, fun j => by rw [hlr]; exact (neighborLogRadius_zero_pos D j _ (by linarith [her j])).le⟩
  have hPc := (hm.2.1 h1).2 (fun j => (cutLevel_le D j).trans (her j))
  have hY := ((Fact.out : OffFixedPieceCharacterization) g hg C X M).1 _ hPP.2
    (truncLogRadius_pos_of_scaledLogNorm_eq_zero g hS hN D _ hD13 p hPP.1 hlr her) (truncLogRadius_pos_of_scaledLogNorm_eq_zero g hS hN D _ hD23 p hPP.1 hlr her)
  exact ⟨hPc.1, hPc.2, hY.2⟩

end MonopoleEquations.VerticalMidRegion
