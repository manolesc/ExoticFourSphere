import MonopoleEquations.QuotientGluingModel.ExtendedCoverHorizontalGluing
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ExtendedCoverCharts
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

theorem pairGluingSymm_horizontalDeck_horizontalNeg (hX : MemMiddleDomainIffTubeCoords) (hP : g.CutoffProfileProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hNr : g.FromNormalizedProperties)
    (hW : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap ∧ g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap) (hg : g.IsAdmissible)
    {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (hpM : g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain) (hp' : p' ∈ g.normalizedTubeDomain .horizontalNeg)
    (hp'M : g.normalizedTubeChart .horizontalNeg p' ∈ g.middleDomain) (h1 : p'.1 = conj p.1)
    (hX0 : localCoordAtOne p.2 ≠ 0) (h2 : localCoordAtOne p'.2 = -(g.expNegDepth : ℂ) ^ 2 / conj (localCoordAtOne p.2)) :
    g.PairGluingSymm ((.middle, true), g.normalizedTubeChart .horizontalDeck p) ((.middle, false), g.normalizedTubeChart .horizontalNeg p') := by
  have hL0 : g.depth ≠ 0 := by linarith [hP.depth_ge]
  obtain ⟨-, -, -, h8⟩ := scaledLogNorm_bounds_of_mem_middleDomain_horizontalDeck g hX hg hp hpM
  have h13 := (scaledLogNorm_bounds_of_mem_middleDomain_horizontalNeg g hX hg hp' hp'M).2
  rw [h2, scaledLogNorm_neg_expNegDepth_sq_div g hL0 (by simpa using hX0), scaledLogNorm_conj] at h13
  have hlt : g.neighborOffset .horizontalDeck 2 p.2 < 100 := by rw [neighborOffset_horizontalDeck_two]; linarith
  obtain ⟨r, hr, hre⟩ := hN.exists_normalizedTubeChart_neighbor_eq .horizontalDeck 2 p hp hlt
  change r ∈ g.normalizedTubeDomain .horizontal at hr
  change g.normalizedTubeChart .horizontal r = g.normalizedTubeChart .horizontalDeck p at hre
  obtain ⟨j, hj, hlr, -⟩ := hN.neighbor_of_normalizedTubeChart_eq .horizontalDeck .horizontal (by decide) p hp r hr hre.symm
  have hj1 : j = 2 := by fin_cases j <;> simp [neighbor] at hj ⊢
  subst hj1
  have hlr' : g.scaledLogNorm r.1 = g.scaledLogNorm (localCoordAtOne p.2) + 1000 := by rw [hlr]; simp [neighborLogRadius, GluingData.neighborOffset]
  have hrS : r ∈ g.tubeStrip .horizontal 1 :=
    mem_tubeStrip_one_of_scaledLogNorm_lt_one g ((hM.mem_middleDomain_iff_mem_tubeStrip .horizontal r (by linarith)).1 ⟨hr, hre ▸ hpM⟩) (by linarith)
  have hmS : horizontalGluingMap r ∈ g.tubeStrip .horizontalNegDeck 1 := hW.1.1.1 hrS
  have hmd := (mem_middleDomain_of_mem_tubeStrip g hM hmS).1
  have hJ2 := normalizedTubeChart_horizontalGluingMap_eq g hP hNr hg hp hp' hr hmd (by linarith) hre h1 h2
  left; left
  exact ⟨rfl, rfl, rfl, hpM, hp'M, r, hr, horizontalGluingMap r, hmd, hre, hJ2, by linarith, rfl⟩

theorem relAfterWalls_refl {b : Bool} {u : ComplexTwoSpace} (h : u ∈ g.middleDomain) : g.RelAfterWalls ((.middle, b), u) ((.middle, b), u) := by
  unfold GluingData.RelAfterWalls FoldedRel IdentityRel; exact Or.inl ⟨h, rfl⟩

theorem relAfterWalls_of_pairGluingSymm {b b' : Bool} {u u' : ComplexTwoSpace} (hab : g.PairGluingSymm ((.middle, b), u) ((.middle, b'), u')) (hu : u ∈ g.middleDomain)
    (hu' : u' ∈ g.middleDomain) : g.RelAfterWalls ((.middle, b), u) ((.middle, b'), u') := by
  unfold GluingData.RelAfterWalls FoldedRel IdentityRel; exact Or.inr ⟨_, _, ⟨hu, rfl⟩, hab, ⟨hu', rfl⟩⟩

theorem pairGluingSymm_symm {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : g.PairGluingSymm b a := Or.symm h

theorem exp_sub_torusLattice (y : ℂ) (j k : ℤ) : exp (y - g.torusLattice j k) = exp (y - j * g.depth) := by
  simp only [GluingData.torusLattice]
  rw [show y - (↑j * ↑g.depth + ↑k * (2 * ↑π * I)) = (y - ↑j * ↑g.depth) + ↑(-k) * (2 * ↑π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem abs_re_sub_lt_one_of_norm_sub_torusLattice_lt {y : ℂ} {j k : ℤ} (h : ‖y - g.torusLattice j k‖ < 1) : |y.re - j * g.depth| < 1 := by
  have := Complex.abs_re_le_norm (y - g.torusLattice j k)
  have e : (y - g.torusLattice j k).re = y.re - j * g.depth := by simp [GluingData.torusLattice]
  rw [e] at this; linarith

theorem int_eq_of_abs_mul_sub_mul_lt {j j' : ℤ} {L : ℝ} (hL : 0 < L) (h : |(j : ℝ) * L - j' * L| < L) : j = j' := by
  rw [← sub_mul, abs_mul, abs_of_pos hL] at h
  have h1 : |(j : ℝ) - j'| * L < 1 * L := by linarith
  have h2 := abs_lt.mp (lt_of_mul_lt_mul_right h1 hL.le)
  have a : j - j' < 1 := by exact_mod_cast (by push_cast; linarith : ((j - j' : ℤ) : ℝ) < 1)
  have b : -1 < j - j' := by exact_mod_cast (by push_cast; linarith : (-1 : ℝ) < ((j - j' : ℤ) : ℝ))
  omega

theorem abs_re_sub_mul_depth_lt_of_mem_middleDomain (hX : MemMiddleDomainIffTubeCoords) (hg : g.IsAdmissible) (hL : 0 < g.depth) {y p : ComplexTwoSpace} {j : ℤ} (hp : p ∈ g.normalizedTubeDomain .horizontalDeck)
    (hm : g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain) (hp2 : p.2 = exp (y.2 - j * g.depth)) :
    -(501 / 1000 * g.depth) < y.2.re - j * g.depth ∧ y.2.re - j * g.depth < 501 / 1000 * g.depth := by
  obtain ⟨-, h6, h7, -⟩ := scaledLogNorm_bounds_of_mem_middleDomain_horizontalDeck g hX hg hp hm
  have e : g.scaledLogNorm p.2 = (y.2.re - j * g.depth) / (g.depth / 1000) := by rw [hp2, scaledLogNorm_exp]; simp
  rw [e] at h6 h7
  rw [lt_div_iff₀ (by positivity)] at h6
  rw [div_lt_iff₀ (by positivity)] at h7
  constructor <;> linarith

theorem eq_horizontalDeckPeriodMap_of_twisted_eq {y p p' : ComplexTwoSpace} {j : ℤ} (hp2 : p.2 = exp (y.2 - j * g.depth))
    (hp'2 : p'.2 = exp (y.2 - (j + 1 : ℤ) * g.depth))
    (hy : p.1 * exp (π * g.twists.areaTwist (g.areaCoord (logNorm p.2)) * I) = p'.1 * exp (π * g.twists.areaTwist (g.areaCoord (logNorm p'.2)) * I)) :
    p' = g.horizontalDeckPeriodMap p := by
  have e2 : p'.2 = g.expNegDepth * p.2 := by
    rw [hp'2, hp2, GluingData.expNegDepth, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have elg : logNorm p'.2 = logNorm p.2 - g.depth := by rw [hp'2, hp2, logNorm_exp, logNorm_exp]; simp; ring
  have eS : g.areaCoord (logNorm p'.2) = g.areaCoord (logNorm p.2) - 1 := by
    rw [elg]; have := g.areaCoord_add_depth (logNorm p.2 - g.depth); rw [sub_add_cancel] at this; linarith
  have eb : g.twists.areaTwist (g.areaCoord (logNorm p'.2)) = g.twists.areaTwist (g.areaCoord (logNorm p.2)) - 1 := by
    rw [eS]; have := g.twists.areaTwist_add_one (g.areaCoord (logNorm p.2) - 1); rw [sub_add_cancel] at this; linarith
  rw [eb] at hy
  set b := g.twists.areaTwist (g.areaCoord (logNorm p.2))
  have ee : exp (↑π * ↑(b - 1) * I) = -exp (↑π * ↑b * I) := by
    push_cast
    rw [show ↑π * (↑b - 1) * I = ↑π * ↑b * I - ↑π * I by ring, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  rw [ee] at hy
  have h1 : p'.1 = -p.1 := by
    apply mul_right_cancel₀ (Complex.exp_ne_zero (↑π * ↑b * I))
    linear_combination hy
  exact Prod.ext (by simp [GluingData.horizontalDeckPeriodMap, h1]) (by simp [GluingData.horizontalDeckPeriodMap, e2])

theorem pairGluingSymm_of_torusLattice_coords (hX : MemMiddleDomainIffTubeCoords) (hP : g.CutoffProfileProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hNr : g.FromNormalizedProperties)
    (hW : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap ∧ g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap) (hg : g.IsAdmissible)
    {y p p' : ComplexTwoSpace} {j j' k' : ℤ} (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (hpM : g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain)
    (hp2 : p.2 = exp (y.2 - j * g.depth))
    (hy : y.1 = p.1 * exp (π * g.twists.areaTwist (g.areaCoord (logNorm p.2)) * I)) (hp' : p' ∈ g.normalizedTubeDomain .horizontalNeg)
    (hp'M : g.normalizedTubeChart .horizontalNeg p' ∈ g.middleDomain)
    (hn : ‖y.2 - g.torusLattice j' k'‖ < 1) (hp'2 : p'.2 = g.horizontalNegBaseCoord (localCoordAtOne (exp (y.2 - g.torusLattice j' k'))))
    (hy' : y.1 = conj p'.1) :
    g.PairGluingSymm ((.middle, true), g.normalizedTubeChart .horizontalDeck p) ((.middle, false), g.normalizedTubeChart .horizontalNeg p') := by
  have hL := hP.depth_ge
  have hL0 : 0 < g.depth := by linarith
  have hre' := abs_re_sub_lt_one_of_norm_sub_torusLattice_lt g hn
  obtain ⟨b1, b2⟩ := abs_re_sub_mul_depth_lt_of_mem_middleDomain g hX hg hL0 hp hpM hp2
  have hjj : j' = j := int_eq_of_abs_mul_sub_mul_lt hL0 (by rw [abs_lt] at hre' ⊢; constructor <;> linarith)
  subst hjj
  have hw : exp (y.2 - g.torusLattice j' k') = p.2 := by rw [exp_sub_torusLattice, hp2]
  have hlg : |logNorm p.2| ≤ 1 := by
    rw [hp2, logNorm_exp]; simp only [Complex.sub_re, Complex.mul_re]; simp
    exact (abs_lt.mp hre') |> fun h => abs_le.mpr ⟨by linarith, by linarith⟩
  have hbe : g.twists.areaTwist (g.areaCoord (logNorm p.2)) = 0 := g.twists.areaTwist_eq_zero _ (g.abs_areaCoord_le_of_abs_le_one _ hlg)
  have hy1 : y.1 = p.1 := by rw [hy, hbe]; simp
  have hX0 : localCoordAtOne p.2 ≠ 0 := by
    intro e
    unfold localCoordAtOne at e
    rw [div_eq_zero_iff] at e
    rcases e with e | e
    · exact hp.2.1 (by linear_combination e / 2)
    · have hm : p.2 = -1 := by linear_combination e
      have := Complex.norm_exp_sub_one_le hn.le
      rw [hw, hm] at this
      norm_num at this
      linarith
  rw [hw] at hp'2
  have hd : 2 * conj (localCoordAtOne p.2) + (g.expNegDepth : ℂ) ^ 2 ≠ 0 := by
    intro e; apply hp'.1; rw [hp'2, GluingData.horizontalNegBaseCoord, e, div_zero]
  exact pairGluingSymm_horizontalDeck_horizontalNeg g hX hP hM hN hNr hW hg hp hpM hp' hp'M (by rw [← hy1, hy', Complex.conj_conj]) hX0
    (by rw [hp'2]; exact localCoordAtOne_horizontalNegBaseCoord g hX0 hd)

theorem relAfterWalls_of_hasExtendedCoverCoords (hX : MemMiddleDomainIffTubeCoords) (hP : g.CutoffProfileProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hNr : g.FromNormalizedProperties)
    (hW : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap ∧ g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap) (hJ : TubeChartsCompatibleAtCrossings) (hg : g.IsAdmissible)
    {y : ComplexTwoSpace} {a a' : LabeledPiece × ComplexTwoSpace} (h : g.HasExtendedCoverCoords y a) (h' : g.HasExtendedCoverCoords y a') : g.RelAfterWalls a a' := by
  have hL := hP.depth_ge
  have hL0 : 0 < g.depth := by linarith
  obtain ⟨i, u⟩ := a
  obtain ⟨i', u'⟩ := a'
  obtain ⟨hMt, h⟩ := h
  obtain ⟨hMt', h'⟩ := h'
  simp only at hMt hMt'
  rcases h with ⟨hi, p, hp, j, ht, hp2, hy⟩ | ⟨hi, p, hp, j, k, ht, hn, hp2, hy⟩ <;>
    rcases h' with ⟨hi', p', hp', j', ht', hp'2, hy'⟩ | ⟨hi', p', hp', j', k', ht', hn', hp'2, hy'⟩ <;>
    simp only at hi hi' ht ht' <;> subst hi hi' ht ht'
  · obtain ⟨b1, b2⟩ := abs_re_sub_mul_depth_lt_of_mem_middleDomain g hX hg hL0 hp hMt hp2
    obtain ⟨b1', b2'⟩ := abs_re_sub_mul_depth_lt_of_mem_middleDomain g hX hg hL0 hp' hMt' hp'2
    have hjj : j' = j ∨ j' = j + 1 ∨ j = j' + 1 := by
      have u1 : ((j' - j : ℤ) : ℝ) * g.depth < 2 * g.depth := by push_cast; linarith
      have u2 : -2 * g.depth < ((j' - j : ℤ) : ℝ) * g.depth := by push_cast; linarith
      have hlt₂ : ((j' - j : ℤ) : ℝ) < 2 := lt_of_mul_lt_mul_right u1 hL0.le
      have hgt₂ : ((-2 : ℤ) : ℝ) < ((j' - j : ℤ) : ℝ) := by
        push_cast; exact lt_of_mul_lt_mul_right (by linarith) hL0.le
      have w1 : j' - j < 2 := by exact_mod_cast hlt₂
      have w2 : -2 < j' - j := by exact_mod_cast hgt₂
      omega
    rcases hjj with rfl | rfl | rfl
    · have e2 : p.2 = p'.2 := hp2.trans hp'2.symm
      have e1 : p.1 = p'.1 := by
        have := hy.symm.trans hy'
        rw [← e2] at this
        exact mul_right_cancel₀ (Complex.exp_ne_zero _) this
      have : p = p' := Prod.ext e1 e2
      subst this
      exact relAfterWalls_refl g hMt
    · exact relAfterWalls_of_pairGluingSymm g (pairGluingSymm_horizontalDeckPeriodMap g hX hM hN hW hJ hg hL0.ne' hp hMt hp' hMt'
        (eq_horizontalDeckPeriodMap_of_twisted_eq g hp2 hp'2 (hy.symm.trans hy')) true) hMt hMt'
    · exact relAfterWalls_of_pairGluingSymm g (pairGluingSymm_symm g (pairGluingSymm_horizontalDeckPeriodMap g hX hM hN hW hJ hg hL0.ne' hp' hMt' hp hMt
        (eq_horizontalDeckPeriodMap_of_twisted_eq g hp'2 hp2 (hy'.symm.trans hy)) true)) hMt hMt'
  · exact relAfterWalls_of_pairGluingSymm g (pairGluingSymm_of_torusLattice_coords g hX hP hM hN hNr hW hg hp hMt hp2 hy hp' hMt' hn' hp'2 hy') hMt hMt'
  · exact relAfterWalls_of_pairGluingSymm g (pairGluingSymm_symm g (pairGluingSymm_of_torusLattice_coords g hX hP hM hN hNr hW hg hp' hMt' hp'2 hy' hp hMt hn hp2 hy))
      hMt hMt'
  · have r1 := abs_re_sub_lt_one_of_norm_sub_torusLattice_lt g hn
    have r2 := abs_re_sub_lt_one_of_norm_sub_torusLattice_lt g hn'
    have hjj : j = j' := int_eq_of_abs_mul_sub_mul_lt hL0 (by rw [abs_lt] at r1 r2 ⊢; constructor <;> linarith)
    subst hjj
    have e2 : p.2 = p'.2 := by rw [hp2, hp'2, exp_sub_torusLattice, exp_sub_torusLattice]
    have e1 : p.1 = p'.1 := by simpa using congrArg conj (hy.symm.trans hy')
    have : p = p' := Prod.ext e1 e2
    subst this
    exact relAfterWalls_refl g hMt

end MonopoleEquations.ExtendedCoverCharts
