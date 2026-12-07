import MonopoleEquations.QuotientGluingModel.SectorPathCellSlice
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SectorPaths
open MonopoleEquations.BubbleGluing

theorem eq_one_of_mul_ofReal_eq_ofReal_of_norm_eq_one {z : ℂ} {a c : ℝ} (hc : 0 < c) (ha : 0 < a) (h : z * (c : ℂ) = (a : ℂ))
    (hn : ‖z‖ = 1) : z = 1 := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hz : z = ((a / c : ℝ) : ℂ) := by push_cast; field_simp; exact h
  rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos ha hc)] at hn
  rw [hz, hn]; simp

theorem eq_twoSubDivTwoAdd_of_localCoordAtOne_eq_neg {w : ℂ} {a : ℝ} (ha : 0 < a) (h : localCoordAtOne w = -(a : ℂ)) : w = (twoSubDivTwoAdd a : ℂ) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h1 : w + 1 ≠ 0 := by
    intro h0; unfold localCoordAtOne at h; rw [h0, div_zero] at h
    exact ha' (by linear_combination h)
  have h2 : (2 : ℂ) + a ≠ 0 := by exact_mod_cast (show (2 : ℝ) + a ≠ 0 by linarith)
  unfold localCoordAtOne at h; unfold twoSubDivTwoAdd
  rw [div_eq_iff h1] at h
  push_cast; field_simp; linear_combination h

theorem localCoordAtOne_ne_zero_of_scaledLogNorm_eq {g : GluingData} {w : ℂ} {x : ℝ} (hx : x ≠ 0) (h : g.scaledLogNorm (localCoordAtOne w) = x) : localCoordAtOne w ≠ 0 := by
  intro h0; rw [h0] at h; simp [GluingData.scaledLogNorm, logNorm] at h; exact hx h.symm

section
variable {g : GluingData} (hg : g.IsAdmissible) [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold]
include hg

theorem exists_verticalDeck_preimage_sectorInFaceCoords_one (hd : sectorInFaceCoords g 1 ∈ g.normalizedTubeDomain .vertical) : ∃ p' ∈ g.normalizedTubeDomain .verticalDeck,
    g.normalizedTubeChart .verticalDeck p' = g.normalizedTubeChart .vertical (sectorInFaceCoords g 1) ∧ p' = (1, (twoSubDivTwoAdd (expMulHeightUnit g (72 - 2000 / 3)) : ℂ)) := by
  have hP : g.CutoffProfileProperties := (Fact.out : BubbleGluing.ParameterBoundsHold) g hg
  have hN : g.TubeNeighborProperties := (Fact.out : BubbleGluing.NeighborPropertiesHold) g hg
  obtain ⟨e0, e1, e2⟩ := neighborOffset_sectorInFaceCoords_snd hP (s := 1) zero_le_one le_rfl
  have hl := scaledLogNorm_sectorInFaceCoords_fst hP (g := g) 1
  obtain ⟨p', hp', he⟩ := hN.exists_normalizedTubeChart_neighbor_eq .vertical 2 (sectorInFaceCoords g 1) hd (by rw [e2]; linarith)
  change p' ∈ g.normalizedTubeDomain .verticalDeck at hp'
  change g.normalizedTubeChart .verticalDeck p' = _ at he
  refine ⟨p', hp', he, ?_⟩
  have hT : g.normalizedTubeChart .vertical (sectorInFaceCoords g 1) ∈ tube g.params .verticalDeck := he ▸ normalizedTubeChart_mem_tube hg hp'
  have hs := inSector_normalizedTubeChart hg 3 hd hT
  obtain ⟨j, hj, hlr, hk⟩ := hN.neighbor_of_normalizedTubeChart_eq .vertical .verticalDeck (by decide) (sectorInFaceCoords g 1) hd p' hp' he.symm
  obtain rfl : j = 2 := by revert hj; fin_cases j <;> simp [neighbor]
  obtain ⟨-, -, hkm⟩ := hk 3 _ hs
  rw [hl, e2] at hkm hlr
  simp [logCellCoords] at hkm
  simp [neighborLogRadius] at hlr
  obtain ⟨j', hj', -, hk'⟩ := hN.neighbor_of_normalizedTubeChart_eq .verticalDeck .vertical (by decide) p' hp' (sectorInFaceCoords g 1) hd he
  obtain rfl : j' = 2 := by revert hj'; fin_cases j' <;> simp [neighbor]
  have hs' : g.InSector 3 (g.normalizedTubeChart .verticalDeck p') ((g.sectors 3).chart (g.fromNormalized (g.sectors 3).chartFace (sectorInFaceCoords g 1))) := by
    rw [he]; exact hs
  obtain ⟨-, -, hkm'⟩ := hk' 3 _ hs'
  rw [hlr] at hkm'
  simp [logCellCoords, hkm.1, hkm.2] at hkm'
  have hX : g.scaledLogNorm (localCoordAtOne p'.2) = 72 - 2000 / 3 := by
    have : g.neighborOffset .verticalDeck 2 p'.2 = 72 := by linarith [hkm'.1]
    simp only [GluingData.neighborOffset] at this; simp at this; linarith
  have hXn := norm_eq_expMulHeightUnit_of_scaledLogNorm_eq hP (localCoordAtOne_ne_zero_of_scaledLogNorm_eq (by norm_num) hX) hX
  have h1ne : p'.1 ≠ 0 := by
    have := hp'.2.2.1; intro h; apply this; simp [GluingData.fromNormalized, h]
  have hn1 : ‖p'.1‖ = 1 := norm_eq_one_of_scaledLogNorm_eq_zero hP h1ne (by linarith)
  have hC := ((hg.1.tubeOverlapsAtCorners .vertical .verticalDeck (by decide) _ hd.2.2 _ hp'.2.2).mp he.symm)
  rcases hC with hC | hC
  swap; · exact hC.elim
  obtain ⟨-, -, hC1, hC2⟩ := hC
  simp only [GluingData.fromNormalized] at hC1 hC2
  have hc1 := Real.exp_pos (-g.depth / 2 - neckProfileAtZero (sectorInFaceCoords g 1).2)
  have hc2 := Real.exp_pos (-g.depth / 2 - neckProfileAtZero p'.2)
  have hA := (expMulHeightUnit_sectorInFaceCoords_bounds hP (s := 1) zero_le_one le_rfl).1
  have hp1 : p'.1 = 1 := by
    apply eq_one_of_mul_ofReal_eq_ofReal_of_norm_eq_one hc2 (mul_pos (expMulHeightUnit_pos (g := g) (27 * 1)) hc1) _ hn1
    rw [← hC1]; simp only [sectorInFaceCoords]; push_cast; ring
  refine Prod.ext hp1 ?_
  apply eq_twoSubDivTwoAdd_of_localCoordAtOne_eq_neg (expMulHeightUnit_pos _)
  rw [show (sectorInFaceCoords g 1).2 = (twoSubDivTwoAdd (expMulHeightUnit g (36 - 72 * 1 - 2000 / 3)) : ℂ) from rfl, localCoordAtOne_twoSubDivTwoAdd hA] at hC2
  have hA' : (expMulHeightUnit g (36 - 72 * 1 - 2000 / 3) : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  set ν : ℝ := expMulHeightUnit g (27 * 1) * Real.exp (-g.depth / 2 - neckProfileAtZero (twoSubDivTwoAdd (expMulHeightUnit g (36 - 72 * 1 - 2000 / 3)) : ℂ))
  have hν : (sectorInFaceCoords g 1).1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero (twoSubDivTwoAdd (expMulHeightUnit g (36 - 72 * 1 - 2000 / 3)) : ℂ)) : ℝ) : ℂ)
      = (ν : ℂ) := by simp only [sectorInFaceCoords, ν]; push_cast; ring
  rw [hν] at hC2
  have hXr : localCoordAtOne p'.2 = ((-(ν ^ 2 / expMulHeightUnit g (36 - 72 * 1 - 2000 / 3)) : ℝ) : ℂ) := by
    have h3 : localCoordAtOne p'.2 = -(ν : ℂ) ^ 2 / (expMulHeightUnit g (36 - 72 * 1 - 2000 / 3) : ℂ) := by
      rw [eq_div_iff hA']; linear_combination -hC2
    rw [h3]; push_cast; ring
  have hpos : 0 < ν ^ 2 / expMulHeightUnit g (36 - 72 * 1 - 2000 / 3) := by
    have : 0 < ν := mul_pos (expMulHeightUnit_pos _) (Real.exp_pos _)
    positivity
  rw [hXr, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hpos] at hXn
  rw [hXr, hXn]; push_cast; ring
end
end MonopoleEquations.SectorPaths
