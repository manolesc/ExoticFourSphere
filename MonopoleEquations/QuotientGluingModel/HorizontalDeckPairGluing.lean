import MonopoleEquations.QuotientGluingModel.CoverCoordsExistence
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledLogNormIdentities
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

theorem neighborOffset_horizontalDeck_one (w : ℂ) : g.neighborOffset .horizontalDeck 1 w = 500 - g.scaledLogNorm w := by simp [GluingData.neighborOffset]
theorem neighborOffset_horizontalDeck_two (w : ℂ) : g.neighborOffset .horizontalDeck 2 w = g.scaledLogNorm (localCoordAtOne w) + 1000 := by simp [GluingData.neighborOffset]

theorem scaledLogNorm_expNegDepth_mul (hL : g.depth ≠ 0) {z : ℂ} (hz : z ≠ 0) : g.scaledLogNorm ((g.expNegDepth : ℂ) * z) = g.scaledLogNorm z - 1000 := by
  rw [scaledLogNorm_eq, scaledLogNorm_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (expNegDepth_pos g),
    Real.log_mul (expNegDepth_pos g).ne' (norm_ne_zero_iff.mpr hz), GluingData.expNegDepth, Real.log_exp]
  field_simp; ring

theorem pairGluingSymm_horizontalDeckPeriodMap (hP : g.CutoffProfileProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties)
    (hW : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap ∧ g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap) (hJ : TubeChartsCompatibleAtCrossings) (hg : g.IsAdmissible)
    {p p' : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontalDeck 1) (hp' : p' ∈ g.tubeStrip .horizontalDeck 1) (he : p' = g.horizontalDeckPeriodMap p) (b : Bool) :
    g.PairGluingSymm ((.middle, b), g.normalizedTubeChart .horizontalDeck p) ((.middle, b), g.normalizedTubeChart .horizontalDeck p') := by
  have hL0 : g.depth ≠ 0 := by linarith [hP.depth_ge]
  obtain ⟨-, -, -, -, -, h6, h7, -⟩ := (mem_tubeStrip_horizontalDeck_iff g).mp hp
  obtain ⟨-, -, -, -, -, h6', -, -⟩ := (mem_tubeStrip_horizontalDeck_iff g).mp hp'
  rw [he] at h6'
  simp only [GluingData.horizontalDeckPeriodMap] at h6'
  rw [scaledLogNorm_expNegDepth_mul g hL0 hp.2.1] at h6'
  obtain ⟨hpd, hpM⟩ := mem_middleDomain_of_mem_tubeStrip g hM hp
  have hlt : g.neighborOffset .horizontalDeck 1 p.2 < 100 := by rw [neighborOffset_horizontalDeck_one]; linarith
  obtain ⟨r, hr, hre⟩ := hN.exists_normalizedTubeChart_neighbor_eq .horizontalDeck 1 p hpd hlt
  change r ∈ g.normalizedTubeDomain .verticalInvDeck at hr
  change g.normalizedTubeChart .verticalInvDeck r = g.normalizedTubeChart .horizontalDeck p at hre
  obtain ⟨j, hj, hlr, -⟩ := hN.neighbor_of_normalizedTubeChart_eq .horizontalDeck .verticalInvDeck (by decide) p hpd r hr hre.symm
  have hj1 : j = 1 := by fin_cases j <;> simp [neighbor] at hj ⊢
  subst hj1
  have hlr' : g.scaledLogNorm r.1 = 500 - g.scaledLogNorm p.2 := by rw [hlr]; simp [neighborLogRadius, GluingData.neighborOffset]
  have hrS : r ∈ g.tubeStrip .verticalInvDeck 1 :=
    mem_tubeStrip_one_of_scaledLogNorm_lt_one g ((hM.mem_middleDomain_iff_mem_tubeStrip .verticalInvDeck r (by linarith)).1 ⟨hr, hre ▸ hpM⟩) (by linarith)
  obtain ⟨-, hJ3⟩ := (hJ g hg).2.2 r hrS p hpd hre
  have hmS : verticalGluingMap r ∈ g.tubeStrip .vertical 1 := hW.2.1.1 hrS
  have hmd := (mem_middleDomain_of_mem_tubeStrip g hM hmS).1
  obtain ⟨hp'd, hp'M⟩ := mem_middleDomain_of_mem_tubeStrip g hM hp'
  left; right
  refine ⟨rfl, rfl, by simp, hpM, hp'M, r, hr, verticalGluingMap r, hmd, hre, ?_, by linarith, rfl⟩
  rw [hJ3, he]

theorem pairGluingSymm_horizontalDeck_horizontalNeg (hP : g.CutoffProfileProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties)
    (hW : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap ∧ g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap) (hJ : TubeChartsCompatibleAtCrossings) (hg : g.IsAdmissible)
    {p p' : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontalDeck 1) (hp' : p' ∈ g.tubeStrip .horizontalNeg 1) (h1 : p'.1 = conj p.1)
    (hX0 : localCoordAtOne p.2 ≠ 0) (h2 : localCoordAtOne p'.2 = -(g.expNegDepth : ℂ) ^ 2 / conj (localCoordAtOne p.2)) :
    g.PairGluingSymm ((.middle, true), g.normalizedTubeChart .horizontalDeck p) ((.middle, false), g.normalizedTubeChart .horizontalNeg p') := by
  have hL0 : g.depth ≠ 0 := by linarith [hP.depth_ge]
  obtain ⟨-, -, -, -, hp5, -, -, h8⟩ := (mem_tubeStrip_horizontalDeck_iff g).mp hp
  have h13 := neg_one_lt_scaledLogNorm_localCoordAtOne_add g hp'
  rw [h2, scaledLogNorm_neg_expNegDepth_sq_div g hL0 (by simpa using hX0), scaledLogNorm_conj] at h13
  obtain ⟨hpd, hpM⟩ := mem_middleDomain_of_mem_tubeStrip g hM hp
  have hlt : g.neighborOffset .horizontalDeck 2 p.2 < 100 := by rw [neighborOffset_horizontalDeck_two]; linarith
  obtain ⟨r, hr, hre⟩ := hN.exists_normalizedTubeChart_neighbor_eq .horizontalDeck 2 p hpd hlt
  change r ∈ g.normalizedTubeDomain .horizontal at hr
  change g.normalizedTubeChart .horizontal r = g.normalizedTubeChart .horizontalDeck p at hre
  obtain ⟨j, hj, hlr, -⟩ := hN.neighbor_of_normalizedTubeChart_eq .horizontalDeck .horizontal (by decide) p hpd r hr hre.symm
  have hj1 : j = 2 := by fin_cases j <;> simp [neighbor] at hj ⊢
  subst hj1
  have hlr' : g.scaledLogNorm r.1 = g.scaledLogNorm (localCoordAtOne p.2) + 1000 := by rw [hlr]; simp [neighborLogRadius, GluingData.neighborOffset]
  have hrS : r ∈ g.tubeStrip .horizontal 1 :=
    mem_tubeStrip_one_of_scaledLogNorm_lt_one g ((hM.mem_middleDomain_iff_mem_tubeStrip .horizontal r (by linarith)).1 ⟨hr, hre ▸ hpM⟩) (by linarith)
  obtain ⟨r13, -, hJ2, hr1, hr2⟩ := (hJ g hg).2.1 r hrS p hpd hre (by linarith)
  have hr13 : r13 = p' := by
    refine Prod.ext (hr1.trans h1.symm) (eq_of_localCoordAtOne_eq (hr2.trans h2.symm) ?_)
    rw [hr2]
    exact div_ne_zero (neg_ne_zero.mpr (expNegDepth_sq_ne_zero g)) (by simpa using hX0)
  subst hr13
  have hmS : horizontalGluingMap r ∈ g.tubeStrip .horizontalNegDeck 1 := hW.1.1.1 hrS
  have hmd := (mem_middleDomain_of_mem_tubeStrip g hM hmS).1
  obtain ⟨-, hp'M⟩ := mem_middleDomain_of_mem_tubeStrip g hM hp'
  left; left
  exact ⟨rfl, rfl, rfl, hpM, hp'M, r, hr, horizontalGluingMap r, hmd, hre, hJ2, by linarith, rfl⟩

end MonopoleEquations.ScaledLogNormIdentities
