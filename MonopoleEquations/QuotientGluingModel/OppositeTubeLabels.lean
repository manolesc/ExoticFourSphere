import MonopoleEquations.QuotientGluingModel.LogNormTwistIdentities
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ChartInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

variable (g : GluingData)

theorem exp_add_one_ne_zero_of_norm_lt_one {z : ℂ} (h : ‖z‖ < 1) : exp z + 1 ≠ 0 := by
  intro e
  have e' : exp z = exp (π * I) := by rw [Complex.exp_pi_mul_I]; linear_combination e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e'
  have him := congrArg Complex.im hn
  simp at him
  have hb := lt_of_le_of_lt (Complex.abs_im_le_norm z) h
  rw [him, abs_lt] at hb
  have := Real.two_le_pi
  rcases le_or_gt 0 n with hn0 | hn0
  · have : (0 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
    nlinarith

theorem eq_of_exp_eq_of_norm_lt_one {z z' : ℂ} (h : ‖z‖ < 1) (h' : ‖z'‖ < 1) (e : exp z = exp z') : z = z' := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have him := congrArg Complex.im hn
  simp at him
  have h1 := lt_of_le_of_lt (Complex.abs_im_le_norm z) h
  have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm z') h'
  rw [abs_lt] at h1 h2
  have := Real.two_le_pi
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hn0 | hn0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
      nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      nlinarith
  subst hn0; simpa using hn

theorem mem_middleDomain_of_hasCoverCoords (hM : g.MiddleDomainProperties) {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (h : g.HasCoverCoords y a) : a.1.1 = .middle ∧ a.2 ∈ g.middleDomain := by
  rcases h with ⟨ha, p, hp, j, hpa, -⟩ | ⟨ha, p, hp, j, k, hpa, -⟩
  · exact ⟨by rw [ha], hpa ▸ (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).2⟩
  · exact ⟨by rw [ha], hpa ▸ (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).2⟩

theorem eq_add_torusLattice_of_hasCoverCoords (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) {y y' : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (h : g.HasCoverCoords y a)
    (h' : g.HasCoverCoords y' a) : y'.1 = y.1 ∧ ∃ j k : ℤ, y'.2 = y.2 + g.torusLattice j k := by
  rcases h with ⟨ha, p, hp, j, hpa, hp2, hy1⟩ | ⟨ha, p, hp, j, k, hpa, hn, hp2, hy1⟩ <;>
  rcases h' with ⟨ha', p', hp', j', hpa', hp2', hy1'⟩ | ⟨ha', p', hp', j', k', hpa', hn', hp2', hy1'⟩
  · have e : p' = p :=
      hS.injOn_normalizedTubeChart .horizontalDeck (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp').1 (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).1 (hpa'.trans hpa.symm)
    subst e
    refine ⟨by rw [hy1, hy1'], ?_⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hp2'.symm.trans hp2)
    refine ⟨j' - j, n, ?_⟩
    unfold GluingData.torusLattice; push_cast; linear_combination hn
  · rw [ha] at ha'; simp at ha'
  · rw [ha] at ha'; simp at ha'
  · have e : p' = p :=
      hS.injOn_normalizedTubeChart .horizontalNeg (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp').1 (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).1 (hpa'.trans hpa.symm)
    subst e
    refine ⟨by rw [hy1, hy1'], ?_⟩
    have h0 : g.horizontalNegBaseCoord (localCoordAtOne (exp (y.2 - g.torusLattice j k))) ≠ 0 := by rw [← hp2]; exact hp'.2.1
    have hz := horizontalNegBaseCoord_inj g (hp2.symm.trans hp2') h0
    have hw := localCoordAtOne_inj hz (exp_add_one_ne_zero_of_norm_lt_one hn) (exp_add_one_ne_zero_of_norm_lt_one hn')
    have := eq_of_exp_eq_of_norm_lt_one hn hn' hw
    refine ⟨j' - j, k' - k, ?_⟩
    unfold GluingData.torusLattice at this ⊢; push_cast; linear_combination -this

def IsOppositeTubeLabel (b : LabeledPiece × ComplexTwoSpace) : Prop := b.1.1 = .middle ∧
  ((b.1.2 = false ∧ ∃ p ∈ g.tubeStrip .horizontalDeck 1, g.normalizedTubeChart .horizontalDeck p = b.2) ∨
   (b.1.2 = true ∧ ∃ p ∈ g.tubeStrip .horizontalNeg 1, g.normalizedTubeChart .horizontalNeg p = b.2))

theorem not_isOppositeTubeLabel_of_hasCoverCoords (hN : g.TubeNeighborProperties) (hM : g.MiddleDomainProperties) {y : ComplexTwoSpace} {b : LabeledPiece × ComplexTwoSpace} (h : g.HasCoverCoords y b)
    (h' : IsOppositeTubeLabel g b) : False := by
  rcases h with ⟨ha, p, hp, j, hpa, -⟩ | ⟨ha, p, hp, j, k, hpa, -⟩ <;>
  rcases h'.2 with ⟨hl, p', hp', hpa'⟩ | ⟨hl, p', hp', hpa'⟩
  · rw [ha] at hl; simp at hl
  · exact false_of_normalizedTubeChart_eq_of_not_neighbor g hN (by decide) (by decide) (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).1 (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp').1
      (hpa.trans hpa'.symm)
  · exact false_of_normalizedTubeChart_eq_of_not_neighbor g hN (by decide) (by decide) (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).1 (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp').1
      (hpa.trans hpa'.symm)
  · rw [ha] at hl; simp at hl

theorem exists_foldGluing_isOppositeTubeLabel (hM : g.MiddleDomainProperties)
    (h23 : ∀ p ∈ g.tubeStrip .horizontalDeck 1, ∃ p' ∈ g.tubeStrip .horizontalDeck 1, g.HorizontalDeckFoldRel p p')
    (hF : g.IsStripGluingMap .horizontalNeg .horizontalNeg horizontalNegFoldingMap) {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (h : g.HasCoverCoords y a) :
    ∃ d, g.FoldGluing a d ∧ IsOppositeTubeLabel g d := by
  rcases h with ⟨ha, p, hp, j, hpa, -⟩ | ⟨ha, p, hp, j, k, hpa, -⟩
  · obtain ⟨p', hp', hf⟩ := h23 p hp
    refine ⟨((.middle, false), g.normalizedTubeChart .horizontalDeck p'), Or.inr (Or.inr (Or.inr ?_)), rfl,
      Or.inl ⟨rfl, p', hp', rfl⟩⟩
    exact ⟨by rw [ha], rfl, by simp [ha], by rw [← hpa]; exact (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).2,
      (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp').2, p, (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).1, p', (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp').1, hpa, rfl,
      (scaledLogNorm_bounds_of_mem_tubeStrip g hp).2, hf⟩
  · have hp' := hF.1.mapsTo hp
    refine ⟨((.middle, true), g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap p)), Or.inr (Or.inr (Or.inl ?_)), rfl,
      Or.inr ⟨rfl, _, hp', rfl⟩⟩
    exact ⟨by rw [ha], rfl, by simp [ha], by rw [← hpa]; exact (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).2,
      (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp').2, p, (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).1, _, (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp').1, hpa, rfl,
      (scaledLogNorm_bounds_of_mem_tubeStrip g hp).2, rfl⟩

end MonopoleEquations.ChartInjectivity
