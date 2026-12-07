import MonopoleEquations.QuotientGluingModel.VerticalMidRegionBounds
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.VerticalMidRegion

theorem cutoffNearOne_eq_zero_of_norm_sub_one_ge (g : GluingData) (hg : g.IsAdmissible) (hb : BasicCutoffProperties) (f : ℂ) (h : 1 / 10 ≤ ‖f - 1‖) : g.params.cutoffNearOne f = 0 :=
  hb.cutoffNearOne_eq_zero g.params f hg.1.isSmall.1 (by linarith [hg.1.isSmall.2.1])

theorem exp_neg_depth_div_two_pos (g : GluingData) : 0 < Real.exp (-g.depth / 2) := Real.exp_pos _

theorem exp_neg_depth_div_two_le (g : GluingData) (hP : g.CutoffProfileProperties) : Real.exp (-g.depth / 2) ≤ 1 / 100 := by
  have hL := hP.depth_ge
  have h := Real.add_one_le_exp (g.depth / 2)
  rw [show -g.depth / 2 = -(g.depth / 2) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num; linarith

theorem fromNormalized_verticalInvDeck_of_neckProfile_eq_zero (g : GluingData) (N f : ℂ) (h : neckProfileAtInfinity f = 0) :
    g.fromNormalized .verticalInvDeck (N, f) = (N * (Real.exp (-g.depth / 2) : ℂ), f) := by
  simp only [GluingData.fromNormalized, h, sub_zero]

theorem fromNormalized_vertical_of_neckProfileAtZero_eq_zero (g : GluingData) (D : TubeFace) (hD : D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv) (N f : ℂ) (h : neckProfileAtZero f = 0) :
    g.fromNormalized D (N, f) = (N * (Real.exp (-g.depth / 2) : ℂ), f) := by
  rcases hD with rfl | rfl | rfl <;> simp only [GluingData.fromNormalized, h, sub_zero]

theorem oneAddDivOneSub_addOne_div_subOne {u : ℂ} (h1 : u - 1 ≠ 0) : oneAddDivOneSub ((u + 1) / (u - 1)) = -u := by
  unfold oneAddDivOneSub
  rw [show 1 + (u + 1) / (u - 1) = (2 * u) / (u - 1) by field_simp; ring,
    show 1 - (u + 1) / (u - 1) = (-2) / (u - 1) by field_simp; ring, div_div_div_cancel_right₀ h1]
  field_simp

theorem oneAddDivOneSub_subOne_div_addOne {u : ℂ} (h2 : u + 1 ≠ 0) : oneAddDivOneSub ((u - 1) / (u + 1)) = u := by
  unfold oneAddDivOneSub
  rw [show 1 + (u - 1) / (u + 1) = (2 * u) / (u + 1) by field_simp; ring,
    show 1 - (u - 1) / (u + 1) = 2 / (u + 1) by field_simp; ring, div_div_div_cancel_right₀ h2]
  field_simp

theorem oneAddDivOneSub_negTwo_div_subOne {u : ℂ} (h1 : u - 1 ≠ 0) : oneAddDivOneSub (-2 / (u - 1)) = (u - 3) / (u + 1) := by
  unfold oneAddDivOneSub
  rw [show 1 + -2 / (u - 1) = (u - 3) / (u - 1) by field_simp; ring,
    show 1 - -2 / (u - 1) = (u + 1) / (u - 1) by field_simp; ring, div_div_div_cancel_right₀ h1]

theorem neg_two_sub_mul_ne_zero (ν a : ℂ) (hν : ‖ν‖ ≤ 1 / 100) (ha : ‖a‖ ≤ 20) : -2 - ν * a ≠ 0 := by
  intro h
  have e : ν * a = -2 := by linear_combination -h
  have h2 : ‖ν * a‖ = 2 := by rw [e]; norm_num
  rw [norm_mul] at h2
  have := mul_le_mul hν ha (norm_nonneg _) (by norm_num)
  linarith

theorem verticalGluedPair_tubeAtInfinitySub_tubeNearZeroOne [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] (g : GluingData) (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) (hS : g.NormalizedTubeChartProperties)
    (hN : g.TubeNeighborProperties) (hb : BasicCutoffProperties) (C : FixedCurveCollar g) {X : Type} [TopologicalSpace X]
    [ChartedSpace RealFourSpace X] [ClosedFourManifold X] (M : QuotientModel g C X) (u : ℂ) (hu : u ∈ midFaceBaseRegion) (ϑ : Circle) :
    M.VerticalGluedPair (tubeAtInfinitySub (Real.exp (-g.depth / 2)) u ϑ) (tubeNearZeroOne (Real.exp (-g.depth / 2)) (FourManifoldQuotient.subThreeDivAddOne u) ϑ) 0 := by
  have h1 := sub_one_ne_zero_of_mem_midFaceBaseRegion hu
  have h2 := add_one_ne_zero_of_mem_midFaceBaseRegion hu
  have hϑ := Circle.coe_ne_zero ϑ
  have hϑn := Circle.norm_coe ϑ
  have he : (Real.exp (-g.depth / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (exp_neg_depth_div_two_pos g).ne'
  have hfn := norm_subOne_div_addOne_sub_one_ge hu
  have hf0 : (u - 1) / (u + 1) ≠ 0 := div_ne_zero h1 h2
  have hf1 := ne_one_of_norm_sub_one_ge hfn
  obtain ⟨l0, l1, l2⟩ := neg_three_le_logNorm_subOne_div_addOne hu
  have hr : neckProfileAtInfinity ((u - 1) / (u + 1)) = 0 := neckProfileAtInfinity_eq_zero_of_logNorm_ge g hP _ l2 l1
  have hpn : ‖(-(ϑ : ℂ)⁻¹, (u - 1) / (u + 1)).1‖ = 1 := by simp [hϑn]
  have hmem := normalizedTubeChart_mem_offFixedPiece g hg hS hN C M .verticalInvDeck (by decide) (by decide) (-(ϑ : ℂ)⁻¹, (u - 1) / (u + 1))
    hpn hf0 hf1 (neighborOffset_ge_of_scaledLogNorm_ge g .verticalInvDeck (by simp) _ (neg_one_le_scaledLogNorm_of_logNorm_ge g hP _ l0) (neg_one_le_scaledLogNorm_of_logNorm_ge g hP _ l1) (neg_one_le_scaledLogNorm_of_logNorm_ge g hP _ l2))
  have hν : -(ϑ : ℂ)⁻¹ * (Real.exp (-g.depth / 2) : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hϑ)) he
  have e1 : g.normalizedTubeChart .verticalInvDeck (-(ϑ : ℂ)⁻¹, (u - 1) / (u + 1)) = tubeAtInfinitySub (Real.exp (-g.depth / 2)) u ϑ := by
    show tubeChart g.params .verticalInvDeck (g.fromNormalized .verticalInvDeck _) = _
    rw [fromNormalized_verticalInvDeck_of_neckProfile_eq_zero g _ _ hr, tubeChart_verticalInvDeck_eq_coordChange g.params _ _ (cutoffNearOne_eq_zero_of_norm_sub_one_ge g hg hb _ hfn) hν hf0 hf1, oneAddDivOneSub_subOne_div_addOne h2]
    unfold tubeAtInfinitySub
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring
  have hq : (1 : ℂ) - ((u - 1) / (u + 1))⁻¹ = -2 / (u - 1) := by
    rw [inv_div]; field_simp; ring
  have hgn := norm_negTwo_div_subOne_sub_one_ge hu
  obtain ⟨m0, m2⟩ := neg_three_le_logNorm_negTwo_div_subOne hu
  have hr' : neckProfileAtZero (-2 / (u - 1)) = 0 := neckProfileAtZero_eq_zero_of_logNorm_ge g hP _ m2 m0
  have hg0 : -2 / (u - 1) ≠ 0 := div_ne_zero (by norm_num) h1
  have hν' : (ϑ : ℂ) * (Real.exp (-g.depth / 2) : ℂ) ≠ 0 := mul_ne_zero hϑ he
  have e2 : g.normalizedTubeChart .vertical (MonopoleEquations.BubbleGluing.verticalGluingMap (-(ϑ : ℂ)⁻¹, (u - 1) / (u + 1))) =
      tubeNearZeroOne (Real.exp (-g.depth / 2)) (FourManifoldQuotient.subThreeDivAddOne u) ϑ := by
    show tubeChart g.params .vertical (g.fromNormalized .vertical _) = _
    simp only [MonopoleEquations.BubbleGluing.verticalGluingMap, inv_neg, inv_inv, neg_neg]
    rw [hq, fromNormalized_vertical_of_neckProfileAtZero_eq_zero g .vertical (by simp) _ _ hr', tubeChart_vertical_eq_coordChange g.params _ _ (cutoffNearOne_eq_zero_of_norm_sub_one_ge g hg hb _ hgn) hν' hg0 (ne_one_of_norm_sub_one_ge hgn),
      oneAddDivOneSub_negTwo_div_subOne h1]
    unfold tubeNearZeroOne FourManifoldQuotient.subThreeDivAddOne
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  exact ⟨⟨_, hmem.1, hpn, e1 ▸ hmem.2, e1.symm, e2.symm⟩, rfl⟩

end MonopoleEquations.VerticalMidRegion
