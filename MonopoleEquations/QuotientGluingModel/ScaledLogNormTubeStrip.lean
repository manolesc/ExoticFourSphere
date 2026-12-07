import MonopoleEquations.QuotientGluingModel.CoverCoordinatesAndCollar
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledLogNormIdentities
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

theorem logNorm_exp (z : ℂ) : logNorm (exp z) = z.re := by simp [logNorm, Complex.norm_exp]

theorem scaledLogNorm_eq_of_norm_eq {z w : ℂ} (h : ‖z‖ = ‖w‖) : g.scaledLogNorm z = g.scaledLogNorm w := by simp [GluingData.scaledLogNorm, logNorm, h]

theorem expNegDepth_pos : 0 < g.expNegDepth := Real.exp_pos _

theorem mem_tubeStrip_fifty_of_mem_one {D : TubeFace} {p : ComplexTwoSpace} (h : p ∈ g.tubeStrip D 1) : p ∈ g.tubeStrip D 50 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by linarith [h.2.2.2.2.1], h.2.2.2.2.2⟩

theorem mem_tubeStrip_one_of_scaledLogNorm_lt_one {D : TubeFace} {p : ComplexTwoSpace} (h : p ∈ g.tubeStrip D 50) (h' : g.scaledLogNorm p.1 < 1) : p ∈ g.tubeStrip D 1 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h', h.2.2.2.2.2⟩

theorem mem_middleDomain_of_mem_tubeStrip (hM : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain :=
  (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith [hp.2.2.2.2.1])).2 (mem_tubeStrip_fifty_of_mem_one g hp)

theorem thirty_lt_norm_of_thirty_lt_abs_fst {a b : ℝ} (h : 30 < |a|) : 30 < ‖((a, b) : ℝ × ℝ)‖ := by
  rw [Prod.norm_mk, Real.norm_eq_abs]; exact lt_max_of_lt_left h

theorem mem_tubeStrip_horizontalDeck_iff {p : ComplexTwoSpace} : p ∈ g.tubeStrip .horizontalDeck 1 ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ -1 < g.scaledLogNorm p.1 ∧
    g.scaledLogNorm p.1 < 1 ∧ -501 < g.scaledLogNorm p.2 ∧ g.scaledLogNorm p.2 < 501 ∧ -1 < g.scaledLogNorm (localCoordAtOne p.2) + 1000 := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have a0 := (h6 0).1
    have a1 := (h6 1).1
    have a2 := (h6 2).1
    simp [neighborLogRadius, GluingData.neighborOffset] at a0 a1 a2
    exact ⟨h1, h2, h3, h4, h5, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨h1, h2, h3, h4, h5, fun j => ⟨?_, ?_⟩⟩
    · fin_cases j <;> simp [neighborLogRadius, GluingData.neighborOffset] <;> linarith
    · simp only [logCellCoords]; exact thirty_lt_norm_of_thirty_lt_abs_fst (by norm_num)

theorem neg_one_lt_scaledLogNorm_localCoordAtOne_add {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontalNeg 1) : -1 < g.scaledLogNorm (localCoordAtOne p.2) + 1000 := by
  have a2 := (hp.2.2.2.2.2 2).1
  simpa [neighborLogRadius, GluingData.neighborOffset] using a2

theorem mem_tubeStrip_horizontalNeg_of_bounds {p : ComplexTwoSpace} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) (h3 : p.2 ≠ 1) (h4 : -1 < g.scaledLogNorm p.1)
    (h5 : g.scaledLogNorm p.1 < 1) (h6 : |g.scaledLogNorm p.2| < 250) (h8 : -1 < g.scaledLogNorm (localCoordAtOne p.2) + 1000) :
    p ∈ g.tubeStrip .horizontalNeg 1 := by
  obtain ⟨h6a, h6b⟩ := abs_lt.mp h6
  refine ⟨h1, h2, h3, h4, h5, fun j => ⟨?_, ?_⟩⟩
  · fin_cases j <;> simp [neighborLogRadius, GluingData.neighborOffset] <;> linarith
  · fin_cases j
    · simp only [logCellCoords]; exact thirty_lt_norm_of_thirty_lt_abs_fst (by simp [GluingData.neighborOffset]; exact lt_abs.mpr (Or.inr (by linarith)))
    · simp only [logCellCoords]; exact thirty_lt_norm_of_thirty_lt_abs_fst (by simp [GluingData.neighborOffset]; exact lt_abs.mpr (Or.inr (by linarith)))
    · simp only [logCellCoords]; exact thirty_lt_norm_of_thirty_lt_abs_fst (by norm_num)

end MonopoleEquations.ScaledLogNormIdentities
