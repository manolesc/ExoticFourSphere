import MonopoleEquations.QuotientGluingModel.MiddleDomainMembershipCriterion
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.MiddleDomainCharacterization
open MonopoleEquations.BubbleGluing

lemma depth_pos (g : GluingData) (hP : g.CutoffProfileProperties) : 0 < g.depth := by linarith [hP.depth_ge]

lemma scaledLogNorm_eq (g : GluingData) (z : ℂ) : g.scaledLogNorm z = 1000 * logNorm z / g.depth := by
  unfold GluingData.scaledLogNorm GluingData.heightUnit; rw [div_div_eq_mul_div]; ring

lemma norm_sub_one_le_of_norm_localCoordAtOne_le {w : ℂ} (h0 : localCoordAtOne w ≠ 0) (h : ‖localCoordAtOne w‖ ≤ 1 / 10) : ‖w - 1‖ ≤ 2 * ‖localCoordAtOne w‖ := by
  unfold localCoordAtOne at h0 h ⊢
  have hne : w + 1 ≠ 0 := by intro e; rw [e] at h0; simp at h0
  set X := 2 * (w - 1) / (w + 1) with hX
  have key : (w - 1) * (2 - X) = 2 * X := by rw [hX]; field_simp; ring
  have h2 : ‖2 - X‖ ≥ 2 - ‖X‖ := by
    have := norm_sub_norm_le (2 : ℂ) X; simp at this; linarith
  have : ‖w - 1‖ * ‖2 - X‖ = 2 * ‖X‖ := by rw [← norm_mul, key, norm_mul]; simp
  nlinarith [norm_nonneg (w - 1), norm_nonneg X]

lemma localCoordAtOne_two_add_div_two_sub {X : ℂ} (hX : 2 - X ≠ 0) : localCoordAtOne ((2 + X) / (2 - X)) = X := by
  unfold localCoordAtOne
  have : (2 + X) / (2 - X) + 1 = 4 / (2 - X) := by field_simp; ring
  rw [this]; field_simp; ring

lemma tubeRadius_mul_lt_cutoffRadius (g : GluingData) (hP : g.CutoffProfileProperties) : 1000 * tubeRadius g.params < g.params.cutoffRadius := by
  obtain ⟨h1, h2, h3, -⟩ := hP.tubeRadius_bounds
  have : g.params.cutoffRadius ^ 4 ≤ g.params.cutoffRadius := pow_le_of_le_one h2.le (by linarith) (by norm_num)
  linarith

lemma expNegDepth_pos (g : GluingData) : 0 < g.expNegDepth := Real.exp_pos _

lemma scaledLogNorm_lt_of_mem_horizontalNegDeck (g : GluingData) (hP : g.CutoffProfileProperties) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalNegDeck) : g.scaledLogNorm p.1 < 1000 := by
  have hd : g.fromNormalized .horizontalNegDeck p ∈ horizontalTubeDomain g.params := hp.2.2
  obtain ⟨h1, h2, -, -⟩ := hd
  have hL := depth_pos g hP
  have hc := tubeRadius_mul_lt_cutoffRadius g hP
  have hc1 := hP.tubeRadius_bounds.2.2.1
  have hdp : 0 < tubeRadius g.params := Real.exp_pos _
  simp only [GluingData.fromNormalized] at h1 h2
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (expNegDepth_pos g).le] at h2
  have hp1 : p.1 ≠ 0 := left_ne_zero_of_mul h1
  have hpos : 0 < ‖p.1‖ := norm_pos_iff.2 hp1
  have hlt : ‖p.1‖ * g.expNegDepth < 1 := by
    calc ‖p.1‖ * g.expNegDepth ≤ ‖p.1‖ * g.expNegDepth * max 1 ‖p.2‖ :=
          le_mul_of_one_le_right (by have := expNegDepth_pos g; positivity) (le_max_left _ _)
      _ < tubeRadius g.params := h2
      _ < 1 := by linarith
  have hexp : ‖p.1‖ < Real.exp g.depth := by
    have e : ‖p.1‖ = ‖p.1‖ * g.expNegDepth * Real.exp g.depth := by
      rw [GluingData.expNegDepth, mul_assoc, ← Real.exp_add]; simp
    rw [e]
    calc ‖p.1‖ * g.expNegDepth * Real.exp g.depth < 1 * Real.exp g.depth :=
          mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
      _ = Real.exp g.depth := one_mul _
  have hlg : logNorm p.1 < g.depth := by
    unfold logNorm; rwa [Real.log_lt_iff_lt_exp hpos]
  rw [scaledLogNorm_eq, div_lt_iff₀ hL]; linarith

lemma exists_horizontalNeg_chart_eq_of_neighborOffset_lt (g : GluingData) (hP : g.CutoffProfileProperties) (hR : g.FromNormalizedProperties) (hK : TubeAtlas g.params) (p : ComplexTwoSpace)
    (hp : p ∈ g.normalizedTubeDomain .horizontalNegDeck) (he : g.neighborOffset .horizontalNegDeck 2 p.2 < 999) :
    ∃ p' ∈ g.normalizedTubeDomain .horizontalNeg, g.normalizedTubeChart .horizontalNeg p' = g.normalizedTubeChart .horizontalNegDeck p := by
  set P := g.fromNormalized .horizontalNegDeck p with hPdef
  have hPd : P ∈ horizontalTubeDomain g.params := hp.2.2
  obtain ⟨a1, a2, a3, a4⟩ := hPd
  have hsnd : P.2 = p.2 := rfl
  have hL := depth_pos g hP
  have hL' := hP.depth_ge
  obtain ⟨d1, c0, c1, d2⟩ := hP.tubeRadius_bounds
  have hcb := tubeRadius_mul_lt_cutoffRadius g hP
  have hdp : 0 < tubeRadius g.params := Real.exp_pos _
  have hP1 : ‖P.1‖ < tubeRadius g.params :=
    lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _)) a2
  have he' : g.scaledLogNorm (localCoordAtOne P.2) < -1001 := by
    rw [hsnd]; simp [GluingData.neighborOffset] at he; linarith
  have hX0 : localCoordAtOne P.2 ≠ 0 := by
    intro h; rw [h, scaledLogNorm_eq] at he'; simp [logNorm] at he'; linarith
  have hXs : ‖localCoordAtOne P.2‖ < Real.exp (-g.depth / 1000 - g.depth) := by
    have : logNorm (localCoordAtOne P.2) < -g.depth / 1000 - g.depth := by
      rw [scaledLogNorm_eq, div_lt_iff₀ hL] at he'; linarith
    unfold logNorm at this; rwa [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hX0)] at this
  have hE1 : Real.exp (-g.depth / 1000 - g.depth) ≤ Real.exp (-g.depth / 1000) / 100 := by
    rw [Real.exp_sub]
    have hexp_ge : (100 : ℝ) ≤ Real.exp g.depth := by linarith [Real.add_one_le_exp g.depth]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hexp_ge
  have hXd : ‖localCoordAtOne P.2‖ < tubeRadius g.params / 100 := by linarith
  have h2 : (2 : ℂ) - -P.1 ≠ 0 := by
    intro e
    have : P.1 = -2 := by linear_combination e
    rw [this] at hP1; norm_num at hP1; linarith
  have hXX := localCoordAtOne_two_add_div_two_sub h2
  set w' := (2 + -P.1) / (2 - -P.1) with hw'
  have hw1 : ‖w' - 1‖ ≤ 2 * tubeRadius g.params := by
    have := norm_sub_one_le_of_norm_localCoordAtOne_le (w := w') (by rw [hXX]; exact neg_ne_zero.mpr a1) (by rw [hXX, norm_neg]; linarith)
    rw [hXX, norm_neg] at this; linarith
  have hf1 : ‖P.2 - 1‖ ≤ 2 * ‖localCoordAtOne P.2‖ := norm_sub_one_le_of_norm_localCoordAtOne_le hX0 (by linarith)
  have hP' : (-localCoordAtOne P.2, w') ∈ horizontalTubeDomain g.params := by
    refine ⟨neg_ne_zero.mpr hX0, ?_, ?_, ?_⟩
    · simp only
      have : ‖w'‖ ≤ 2 := by
        have := norm_add_le (w' - 1) 1; simp at this; linarith
      have hm : max 1 ‖w'‖ ≤ 2 := max_le (by norm_num) this
      rw [norm_neg]
      calc ‖localCoordAtOne P.2‖ * max 1 ‖w'‖ ≤ ‖localCoordAtOne P.2‖ * 2 := by gcongr
        _ < tubeRadius g.params := by linarith
    · simp only; intro e; rw [e] at hw1; simp at hw1; linarith
    · simp only; intro e; rw [e] at hXX; unfold localCoordAtOne at hXX; simp at hXX; exact a1 hXX
  have hN : IsNodeCorner g.params P (-localCoordAtOne P.2, w') := ⟨by linarith, by linarith, by simp only; rw [hXX, neg_neg], rfl⟩
  have heq : tubeChart g.params .horizontalNegDeck P = tubeChart g.params .horizontalNeg (-localCoordAtOne P.2, w') :=
    (hK.tubeOverlapsAtCorners .horizontalNegDeck .horizontalNeg (by decide) P hp.2.2 _ hP').2 (Or.inl hN)
  obtain ⟨p', hp', hnp'⟩ := hR.exists_fromNormalized_eq .horizontalNeg _ hP'
  exact ⟨p', hp', by unfold GluingData.normalizedTubeChart; rw [hnp']; exact heq.symm⟩

end MonopoleEquations.MiddleDomainCharacterization
