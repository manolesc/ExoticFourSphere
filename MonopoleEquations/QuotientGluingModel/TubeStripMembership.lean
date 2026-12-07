import MonopoleEquations.QuotientGluingModel.TubeChartNormBounds
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartGluing
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

lemma exp_le_one_div_of_le_neg {x n : ℝ} (hn : 0 ≤ n) (hx : x ≤ -n) : Real.exp x ≤ 1 / (1 + n) := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have hp := Real.exp_pos x
  rw [le_div_iff₀ (by linarith)]
  have : (1 + n) ≤ (Real.exp x)⁻¹ := by linarith
  calc Real.exp x * (1 + n) ≤ Real.exp x * (Real.exp x)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hp.ne'

lemma mem_tubeStrip_fifty_of_mem_tubeStrip_one {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) : p ∈ g.tubeStrip D 50 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  exact ⟨h1, h2, h3, h4, by linarith, h6⟩

lemma mem_domain_and_middleDomain_of_mem_tubeStrip (hM : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain :=
  (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith [hp.2.2.2.2.1])).2 (mem_tubeStrip_fifty_of_mem_tubeStrip_one g hp)

lemma neighborOffset_horizontalNegDeck_conj (j : Fin 3) (w : ℂ) : g.neighborOffset .horizontalNegDeck j (conj w) = g.neighborOffset .horizontal j w := by
  fin_cases j <;> simp [GluingData.neighborOffset, scaledLogNorm_conj, localCoordAtOne_conj]

lemma horizontalGluingMap_mem_normalizedTubeDomain (hB : g.TubeNeighborProperties) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontal 1) : horizontalGluingMap p ∈ g.normalizedTubeDomain .horizontalNegDeck := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  apply hB.mem_normalizedTubeDomain_of_bounds .horizontalNegDeck (horizontalGluingMap p)
  · simp [horizontalGluingMap, h1]
  · simp [horizontalGluingMap, h2]
  · simp only [horizontalGluingMap]; intro h; apply h3
    have := congrArg conj h; simpa using this
  · simp only [horizontalGluingMap]; rw [scaledLogNorm_neg_inv_conj, abs_neg, abs_lt]; constructor <;> linarith
  · intro j
    simp only [horizontalGluingMap]; rw [neighborOffset_horizontalNegDeck_conj]
    have := (h6 j).1
    fin_cases j <;> simp [neighborLogRadius] at this ⊢ <;> linarith

lemma norm_fst_bounds_of_mem_tubeStrip (hA : g.CutoffProfileProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    Real.exp (-g.heightUnit) < ‖p.1‖ ∧ ‖p.1‖ < Real.exp g.heightUnit := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have a := exp_lt_norm_of_lt_scaledLogNorm g hA h1 h4
  have b := norm_lt_exp_of_scaledLogNorm_lt g hA h1 h5
  simp at a b
  exact ⟨a, b⟩

lemma expNegDepth_pos : 0 < g.expNegDepth := Real.exp_pos _

lemma expNegDepth_mul_norm_le_and_div_le_of_mem_tubeStrip (hA : g.CutoffProfileProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    g.expNegDepth * ‖p.1‖ ≤ 1 / 1000 ∧ g.expNegDepth / ‖p.1‖ ≤ 1 / 1000 := by
  obtain ⟨a, b⟩ := norm_fst_bounds_of_mem_tubeStrip g hA hp
  have hL := hA.depth_ge
  have hq : g.expNegDepth = Real.exp (-g.depth) := rfl
  have hr : g.heightUnit = g.depth / 1000 := rfl
  have hpos : 0 < ‖p.1‖ := lt_trans (Real.exp_pos _) a
  constructor
  · calc g.expNegDepth * ‖p.1‖ ≤ Real.exp (-g.depth) * Real.exp g.heightUnit := by rw [hq]; gcongr
      _ = Real.exp (-g.depth + g.heightUnit) := (Real.exp_add _ _).symm
      _ ≤ 1 / (1 + 999) := exp_le_one_div_of_le_neg (by norm_num) (by rw [hr]; linarith)
      _ = 1 / 1000 := by norm_num
  · rw [div_le_iff₀ hpos]
    calc g.expNegDepth = Real.exp (-g.depth + g.heightUnit) * Real.exp (-g.heightUnit) := by
            rw [← Real.exp_add, hq]; ring_nf
      _ ≤ 1 / 1000 * ‖p.1‖ := by
            gcongr
            calc Real.exp (-g.depth + g.heightUnit) ≤ 1 / (1 + 999) := exp_le_one_div_of_le_neg (by norm_num) (by rw [hr]; linarith)
              _ = 1 / 1000 := by norm_num

end MonopoleEquations.TubeChartGluing
