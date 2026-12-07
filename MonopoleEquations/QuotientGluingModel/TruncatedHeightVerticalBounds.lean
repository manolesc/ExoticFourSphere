import MonopoleEquations.QuotientGluingModel.TruncatedHeightHorizontalBounds
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TruncatedHeightFunction
open MonopoleEquations.BubbleGluing

lemma relativeNormalSize_fromNormalized_of_vertical (g : GluingData) (D : TubeFace) (hD : D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv) (p : ComplexTwoSpace) :
    relativeNormalSize g.params D (g.fromNormalized D p) = ‖p.1‖ * Real.exp (-g.depth / 2 - neckProfileAtZero p.2) / Real.sqrt (g.params.interpolatedNorm p.2) := by
  rcases hD with rfl | rfl | rfl <;>
    simp only [relativeNormalSize, GluingData.fromNormalized, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma relativeNormalSize_fromNormalized_verticalInvDeck (g : GluingData) (p : ComplexTwoSpace) :
    relativeNormalSize g.params .verticalInvDeck (g.fromNormalized .verticalInvDeck p) = ‖p.1‖ * Real.exp (-g.depth / 2 - neckProfileAtInfinity p.2) / Real.sqrt (g.params.interpolatedNorm p.2) := by
  simp only [relativeNormalSize, GluingData.fromNormalized, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma relativeNormalSize_fromNormalized_le_exp_of_height_le (g : GluingData) (hP : g.CutoffProfileProperties) (hS : g.NormalizedTubeChartProperties) (D : TubeFace) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0)
    (h2 : p.2 ≠ 0) (h3 : p.2 ≠ 1) (hht : g.truncatedHeight D p ≤ 2) :
    relativeNormalSize g.params D (g.fromNormalized D p) ≤ Real.exp (-g.depth / 100) := by
  have vcase : ∀ D, (D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv) → g.truncatedHeight D p ≤ 2 →
      relativeNormalSize g.params D (g.fromNormalized D p) ≤ Real.exp (-g.depth / 100) := by
    intro D hD hht
    rw [relativeNormalSize_fromNormalized_of_vertical g D hD]
    rw [truncatedHeight_vertical g D hD] at hht
    refine norm_mul_exp_div_sqrt_interpolatedNorm_le g hP p h1 h3 transitionAtZero (neckProfileAtZero p.2) rfl ?_ hht
    rintro ⟨ha, hb⟩
    have e0 : g.neighborOffset D 0 p.2 = g.scaledLogNorm (transitionAtZero p.2) + 2000 / 3 := by
      rcases hD with rfl | rfl | rfl <;> simp [GluingData.neighborOffset]
    have e2 : g.neighborOffset D 2 p.2 = g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3 := by
      rcases hD with rfl | rfl | rfl <;> simp [GluingData.neighborOffset]
    have := hS.eq_of_neighborOffset_lt D 0 2 p.2 h2 h3 (by rw [e0]; linarith) (by rw [e2]; linarith)
    exact absurd this (by decide)
  cases D with
  | vertical => exact vcase _ (Or.inl rfl) hht
  | verticalDeck => exact vcase _ (Or.inr (Or.inl rfl)) hht
  | verticalInv => exact vcase _ (Or.inr (Or.inr rfl)) hht
  | verticalInvDeck =>
    rw [relativeNormalSize_fromNormalized_verticalInvDeck]
    rw [truncatedHeight_verticalInvDeck] at hht
    refine norm_mul_exp_div_sqrt_interpolatedNorm_le g hP p h1 h3 transitionAtInfinity (neckProfileAtInfinity p.2) rfl ?_ hht
    rintro ⟨ha, hb⟩
    have e0 : g.neighborOffset .verticalInvDeck 1 p.2 = g.scaledLogNorm (transitionAtInfinity p.2) + 2000 / 3 := by simp [GluingData.neighborOffset]
    have e2 : g.neighborOffset .verticalInvDeck 2 p.2 = g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3 := by simp [GluingData.neighborOffset]
    have := hS.eq_of_neighborOffset_lt .verticalInvDeck 1 2 p.2 h2 h3 (by rw [e0]; linarith) (by rw [e2]; linarith)
    exact absurd this (by decide)
  | horizontal =>
    rw [relativeNormalSize_fromNormalized_of_horizontal g _ (Or.inl rfl)]; rw [truncatedHeight_horizontal g _ (Or.inl rfl)] at hht
    exact horizontal_relativeSize_le_exp_of_height_le g hP p h1 h2 hht
  | horizontalNegDeck =>
    rw [relativeNormalSize_fromNormalized_of_horizontal g _ (Or.inr rfl)]; rw [truncatedHeight_horizontal g _ (Or.inr rfl)] at hht
    exact horizontal_relativeSize_le_exp_of_height_le g hP p h1 h2 hht
  | horizontalDeck =>
    rw [relativeNormalSize_fromNormalized_horizontalDeck]; rw [truncatedHeight_horizontalDeck] at hht
    exact horizontalDeck_relativeSize_le_exp_of_height_le g hP p h1 h2 h3 hht
  | horizontalNeg =>
    rw [relativeNormalSize_fromNormalized_horizontalNeg]; rw [truncatedHeight_horizontalNeg] at hht
    exact horizontalNeg_relativeSize_le_exp_of_height_le g hP p h1 h2 h3 hht

lemma mem_tubeDomain_of_relativeNormalSize_lt (g : GluingData) (hP : g.CutoffProfileProperties) (D : TubeFace) (q : ComplexTwoSpace) (h1 : q.1 ≠ 0) (h2 : q.2 ≠ 0) (h3 : q.2 ≠ 1)
    (hr : relativeNormalSize g.params D q < tubeRadius g.params) : q ∈ tubeDomain g.params D := by
  have vcase : relativeNormalSize g.params .vertical q < tubeRadius g.params → q ∈ verticalTubeDomain g.params := by
    intro hr
    have hLL := (interpolatedNorm_pos_and_le_log g hP q.2 h3).1
    have hs : 0 < Real.sqrt (g.params.interpolatedNorm q.2) := Real.sqrt_pos.2 hLL
    refine ⟨h1, ?_, h2, h3⟩
    simp only [relativeNormalSize] at hr
    rwa [div_lt_iff₀ hs] at hr
  have hcase : relativeNormalSize g.params .horizontal q < tubeRadius g.params → q ∈ horizontalTubeDomain g.params := by
    intro hr
    exact ⟨h1, hr, h2, h3⟩
  cases D
  all_goals first | exact vcase hr | exact hcase hr

lemma mem_normalizedTubeDomain_and_size_le_of_height_le (g : GluingData) (hP : g.CutoffProfileProperties) (hN : g.FromNormalizedProperties) (hS : g.NormalizedTubeChartProperties) (D : TubeFace) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0)
    (h2 : p.2 ≠ 0) (h3 : p.2 ≠ 1) (hht : g.truncatedHeight D p ≤ 2) :
    p ∈ g.normalizedTubeDomain D ∧ relativeNormalSize g.params D (g.fromNormalized D p) ≤ Real.exp (-g.depth / 100) := by
  have hs := relativeNormalSize_fromNormalized_le_exp_of_height_le g hP hS D p h1 h2 h3 hht
  refine ⟨⟨h2, h3, ?_⟩, hs⟩
  obtain ⟨q1, q2, q3⟩ := (hN.bijOn_fromNormalized D).mapsTo (show p ∈ {p : ComplexTwoSpace | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} from ⟨h1, h2, h3⟩)
  apply mem_tubeDomain_of_relativeNormalSize_lt g hP D _ q1 q2 q3
  have hL := depth_pos g hP
  have : Real.exp (-g.depth / 100) < Real.exp (-g.depth / 1000) := Real.exp_lt_exp.2 (by linarith)
  linarith [hP.tubeRadius_bounds.2.2.2]

end MonopoleEquations.TruncatedHeightFunction
