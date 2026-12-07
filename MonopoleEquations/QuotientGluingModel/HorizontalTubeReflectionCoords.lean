import MonopoleEquations.QuotientGluingModel.ReflectionFoldIdentities
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HorizontalTubeLocalCharts
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

theorem inv_conj_of_mul_exp_eq_zpow_mul (P : ℂ) (B A : ℝ) (i : ℤ) :
    (conj (P * exp (π * B * I)))⁻¹ =
      (-1) ^ i * exp (-π * (A - B) * I) / conj P * exp (π * (A + i) * I) := by
  rw [map_mul, ← exp_conj, show conj (π * B * I : ℂ) = -(π * B) * I by simp]
  exact inv_conj_mul_exp_neg_eq_zpow_mul P B A i

theorem exists_hasCoverCoords_reflection_of_horizontalDeck (hM : g.MiddleDomainProperties) (hmap : ∀ p ∈ g.tubeStrip .horizontalDeck 1, ∃ p' ∈ g.tubeStrip .horizontalDeck 1, g.HorizontalDeckFoldRel p p')
    (y : ComplexTwoSpace) (a : LabeledPiece × ComplexTwoSpace) (ha1 : a.1 = (.middle, true)) (p : ComplexTwoSpace) (hp : p ∈ g.tubeStrip .horizontalDeck 1) (j : ℤ)
    (ha2 : g.normalizedTubeChart .horizontalDeck p = a.2) (hp2 : p.2 = exp (y.2 - j * g.depth))
    (hy1 : y.1 = p.1 * exp (π * g.twists.areaTwist (g.areaCoord (logNorm p.2)) * I)) (z' : ℂ) (hz : g.IsReflection y.2 z') :
    ∃ a', g.HasCoverCoords ((conj y.1)⁻¹, z') a' ∧ g.RelAfterFolds (swapLabel a.1, a.2) a' := by
  obtain ⟨p', hp', s, s', θ, i, hps, hp's, hSs, hp'1⟩ := hmap p hp
  obtain ⟨hzim, hzre⟩ := hz
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (hps.symm.trans hp2)
  have hs : s = y.2.re - j * g.depth := by have := congrArg re hm; simp at this; linarith
  have hθ : θ = y.2.im + m * (2 * π) := by have := congrArg im hm; simp at this; linarith
  have hSs1 : g.areaCoord s = g.areaCoord y.2.re - j := by
    rw [hs, show y.2.re - j * g.depth = y.2.re + ((-j : ℤ) : ℝ) * g.depth by push_cast; ring, areaCoord_add_int_mul_depth]
    push_cast; ring
  have hgθ : g.twists.angularTwist θ = g.twists.angularTwist y.2.im + m := by rw [hθ, angularTwist_add_int_mul_two_pi]
  have hs' : s' = z'.re + ((j - m + i : ℤ) : ℝ) * g.depth :=
    (strictMono_areaCoord g).injective (by rw [areaCoord_add_int_mul_depth, hSs, hSs1, hgθ, hzre]; push_cast; ring)
  have hlg' : logNorm p'.2 = s' := by rw [hp's, logNorm_exp]; simp
  have hlg : logNorm p.2 = s := by rw [hps, logNorm_exp]; simp
  have hmt := mem_middleDomain_of_mem_tubeStrip hM hp
  have hmt' := mem_middleDomain_of_mem_tubeStrip hM hp'
  refine ⟨((.middle, true), g.normalizedTubeChart .horizontalDeck p'), Or.inl ⟨rfl, p', hp', -(j - m + i), rfl, ?_, ?_⟩, ?_⟩
  · rw [hp's]
    refine exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
    apply Complex.ext
    · simp [hs']; ring
    · simp [hθ, hzim]
  · rw [hlg', hSs, areaTwist_add_int, hp'1, hy1, hlg]
    have key := inv_conj_of_mul_exp_eq_zpow_mul p.1 (g.twists.areaTwist (g.areaCoord s)) (g.twists.areaTwist (-g.areaCoord s - g.twists.angularTwist θ)) i
    push_cast at key ⊢
    exact key
  · rw [ha1]
    have hmem : a.2 ∈ g.middleDomain := ha2 ▸ hmt.2
    exact relAfterFolds_of_foldGluing (a := ((.middle, false), a.2)) hmem hmt'.2
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hmem, hmt'.2, p, hmt.1, p', hmt'.1, ha2, rfl,
        hp.2.2.2.2.1, ⟨s, s', θ, i, hps, hp's, hSs, hp'1⟩⟩)))

theorem exists_hasCoverCoords_reflection_of_horizontalNeg (hM : g.MiddleDomainProperties) (hF : g.IsStripGluingMap .horizontalNeg .horizontalNeg horizontalNegFoldingMap) (y : ComplexTwoSpace) (a : LabeledPiece × ComplexTwoSpace)
    (ha1 : a.1 = (.middle, false)) (p : ComplexTwoSpace) (hp : p ∈ g.tubeStrip .horizontalNeg 1) (j k : ℤ)
    (ha2 : g.normalizedTubeChart .horizontalNeg p = a.2) (hn : ‖y.2 - g.torusLattice j k‖ < 1)
    (hp2 : p.2 = g.horizontalNegBaseCoord (localCoordAtOne (exp (y.2 - g.torusLattice j k)))) (hy1 : y.1 = conj p.1) (z' : ℂ)
    (hz : g.IsReflection y.2 z') : ∃ a', g.HasCoverCoords ((conj y.1)⁻¹, z') a' ∧ g.RelAfterFolds (swapLabel a.1, a.2) a' := by
  obtain ⟨hzim, hzre⟩ := hz
  obtain ⟨z0, hz0⟩ : ∃ z0, z0 = y.2 - g.torusLattice j k := ⟨_, rfl⟩
  rw [← hz0] at hn hp2
  have hlre : (g.torusLattice j k).re = j * g.depth := by simp [GluingData.torusLattice]
  have hlim : (g.torusLattice j k).im = k * (2 * π) := by simp [GluingData.torusLattice]
  have hy2re : y.2.re = z0.re + j * g.depth := by rw [hz0, sub_re, hlre]; ring
  have hy2im : y.2.im = z0.im + k * (2 * π) := by rw [hz0, sub_im, hlim]; ring
  have hz0im : |z0.im| < 1 := lt_of_le_of_lt (abs_im_le_norm _) hn
  have hpi := Real.pi_gt_three
  have hgam : g.twists.angularTwist y.2.im = k := by
    rw [abs_lt] at hz0im
    rw [hy2im, angularTwist_add_int_mul_two_pi, g.twists.angularTwist_eq_zero z0.im (by linarith) (by linarith), zero_add]
  have hSy : g.areaCoord y.2.re = g.areaCoord z0.re + j := by rw [hy2re, areaCoord_add_int_mul_depth]
  have hre' : z'.re = -z0.re + ((-j - k : ℤ) : ℝ) * g.depth :=
    (strictMono_areaCoord g).injective (by rw [hzre, areaCoord_add_int_mul_depth, g.areaCoord_neg, hSy, hgam]; push_cast; ring)
  have hz'eq : z' - g.torusLattice (-j - k) k = -conj z0 := by
    apply Complex.ext
    · simp [GluingData.torusLattice, hre']
    · simp [GluingData.torusLattice, hzim, hy2im]
  have hmem : horizontalNegFoldingMap p ∈ g.tubeStrip .horizontalNeg 1 := hF.1.mapsTo hp
  have hmt := mem_middleDomain_of_mem_tubeStrip hM hp
  have hmt' := mem_middleDomain_of_mem_tubeStrip hM hmem
  refine ⟨((.middle, false), g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap p)),
    Or.inr ⟨rfl, horizontalNegFoldingMap p, hmem, -j - k, k, rfl, ?_, ?_, ?_⟩, ?_⟩
  · rw [hz'eq]; simpa using hn
  · show (conj p.2)⁻¹ = _
    rw [hz'eq, localCoordAtOne_exp_neg_conj z0 (exp_add_one_ne_zero_of_norm_lt_one hn), horizontalNegBaseCoord_neg_conj, hp2]
  · simp [horizontalNegFoldingMap, hy1]
  · rw [ha1]
    have hmem2 : a.2 ∈ g.middleDomain := ha2 ▸ hmt.2
    exact relAfterFolds_of_foldGluing (a := ((.middle, true), a.2)) hmem2 hmt'.2
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hmem2, hmt'.2, p, hmt.1, horizontalNegFoldingMap p, hmt'.1, ha2, rfl,
        hp.2.2.2.2.1, rfl⟩)))

end MonopoleEquations.HorizontalTubeLocalCharts
