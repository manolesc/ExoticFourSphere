import MonopoleEquations.QuotientGluingModel.CollarMapImaginaryPart
open scoped ComplexConjugate Real Topology
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleCollarCurves
open MonopoleEquations.BubbleGluing

section
variable {g : GluingData}

theorem heightUnit_pos (hP : g.CutoffProfileProperties) : 0 < g.heightUnit := by unfold GluingData.heightUnit; have := hP.depth_ge; positivity

theorem expNegDepth_lt_one (hP : g.CutoffProfileProperties) : g.expNegDepth < 1 := by
  unfold GluingData.expNegDepth; have := hP.depth_ge; calc Real.exp (-g.depth) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    _ = 1 := Real.exp_zero

theorem scaledLogNorm_expNegDepth (hP : g.CutoffProfileProperties) : g.scaledLogNorm (g.expNegDepth : ℂ) = -1000 := by
  have := hP.depth_ge
  unfold GluingData.scaledLogNorm logNorm GluingData.heightUnit GluingData.expNegDepth
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]
  field_simp

theorem scaledLogNorm_exp (a θ : ℝ) : g.scaledLogNorm (exp ((a : ℂ) + (θ : ℂ) * I)) = a / g.heightUnit := by
  unfold GluingData.scaledLogNorm logNorm
  rw [Complex.norm_exp]; simp

theorem scaledLogNorm_zero : g.scaledLogNorm 0 = 0 := by unfold GluingData.scaledLogNorm logNorm; simp

theorem neg_thousand_le_scaledLogNorm (hP : g.CutoffProfileProperties) {x : ℂ} (h : x = 0 ∨ g.expNegDepth ≤ ‖x‖) : -1000 ≤ g.scaledLogNorm x := by
  rcases h with h | h
  · rw [h, scaledLogNorm_zero]; norm_num
  · have hq := expNegDepth_pos g
    have h1 : Real.log g.expNegDepth ≤ Real.log ‖x‖ := Real.log_le_log hq h
    have h2 : Real.log g.expNegDepth = -g.depth := by unfold GluingData.expNegDepth; rw [Real.log_exp]
    have hr := heightUnit_pos hP
    unfold GluingData.scaledLogNorm logNorm
    rw [le_div_iff₀ hr]
    unfold GluingData.heightUnit at *; linarith

theorem angleExpNegDepth_lt_one (hP : g.CutoffProfileProperties) : angleExpNegDepth g < 1 := by
  have hq := expNegDepth_lt_one hP; have hq0 := expNegDepth_pos g
  have h1 : (1 : ℝ) / 2 < Real.tan (1 / 2) := Real.lt_tan (by norm_num) (by linarith [Real.pi_gt_three])
  have h2 : Real.arctan (g.expNegDepth / 2) < Real.arctan (Real.tan (1 / 2)) :=
    Real.arctan_strictMono (by linarith)
  rw [Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at h2
  unfold angleExpNegDepth; linarith

theorem collarMapReAlongCurve_eq_of_areaCoord {C : FixedCurveCollar g} {v x : ℝ} (h : 2 * g.areaCoord x = -g.twists.angularTwist v) : collarMapReAlongCurve C v = x := by
  apply (strictMono_areaCoord g).injective; have := two_mul_areaCoord_collarMapReAlongCurve C v; linarith

theorem collarMapReAlongCurve_le_of_areaCoord {C : FixedCurveCollar g} {v x : ℝ} (h : -g.twists.angularTwist v ≤ 2 * g.areaCoord x) : collarMapReAlongCurve C v ≤ x := by
  apply (strictMono_areaCoord g).le_iff_le.1; have := two_mul_areaCoord_collarMapReAlongCurve C v; linarith

theorem le_collarMapReAlongCurve_of_areaCoord {C : FixedCurveCollar g} {v x : ℝ} (h : 2 * g.areaCoord x ≤ -g.twists.angularTwist v) : x ≤ collarMapReAlongCurve C v := by
  apply (strictMono_areaCoord g).le_iff_le.1; have := two_mul_areaCoord_collarMapReAlongCurve C v; linarith
end

section
variable {g : GluingData} (C : FixedCurveCollar g)

def halfI : ℂ := I / 2
def expCollarHeightHalf : ℂ := ((Real.exp (C.heightFunction (1 / 2)) : ℝ) : ℂ)

theorem halfI_re : halfI.re = 0 := by simp [halfI]
theorem halfI_im : halfI.im = 1 / 2 := by simp [halfI]
theorem norm_halfI : ‖halfI‖ = 1 / 2 := by simp [halfI]
theorem halfI_ne_zero : halfI ≠ 0 := by simp [halfI, I_ne_zero]

theorem coverCoords_one_halfI (θ : ℝ) : C.coverCoords 1 θ halfI = (expCollarHeightHalf C, C.collarMap (θ, 0)) := by
  unfold FixedCurveCollar.coverCoords expCollarHeightHalf; rw [halfI_re, halfI_im]; simp

theorem expCollarHeightHalf_ne_zero : expCollarHeightHalf C ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'

theorem norm_expCollarHeightHalf : ‖expCollarHeightHalf C‖ = Real.exp (C.heightFunction (1 / 2)) := by
  unfold expCollarHeightHalf; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem scaledLogNorm_expCollarHeightHalf : g.scaledLogNorm (expCollarHeightHalf C) = C.heightFunction (1 / 2) / g.heightUnit := by
  unfold GluingData.scaledLogNorm logNorm; rw [norm_expCollarHeightHalf, Real.log_exp]

theorem scaledLogNorm_expCollarHeightHalf_pos_and_lt_one (hP : g.CutoffProfileProperties) : 0 < g.scaledLogNorm (expCollarHeightHalf C) ∧ g.scaledLogNorm (expCollarHeightHalf C) < 1 := by
  rw [scaledLogNorm_expCollarHeightHalf]; have h := heightFunction_half_mem_Ioo g C; have hr := heightUnit_pos hP
  exact ⟨div_pos h.1 hr, (div_lt_one hr).2 h.2⟩

theorem conj_expCollarHeightHalf : conj (expCollarHeightHalf C) = expCollarHeightHalf C := by unfold expCollarHeightHalf; rw [conj_ofReal]

def horizontalDeckPoint (v : ℝ) (j : ℤ) : ComplexTwoSpace :=
  (expCollarHeightHalf C * exp (((-(π * g.twists.areaTwist (g.areaCoord (collarMapReAlongCurve C v - j * g.depth))) : ℝ) : ℂ) * I),
    exp (((collarMapReAlongCurve C v - j * g.depth : ℝ) : ℂ) + (v : ℂ) * I))

def bubbleFacePoint (t : ℝ) : ComplexTwoSpace := (expCollarHeightHalf C, g.horizontalNegBaseCoord (t * I))

theorem norm_horizontalDeckPoint_fst (v : ℝ) (j : ℤ) : ‖(horizontalDeckPoint C v j).1‖ = ‖expCollarHeightHalf C‖ := by
  unfold horizontalDeckPoint; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem scaledLogNorm_horizontalDeckPoint_fst (v : ℝ) (j : ℤ) : g.scaledLogNorm (horizontalDeckPoint C v j).1 = g.scaledLogNorm (expCollarHeightHalf C) := by
  unfold GluingData.scaledLogNorm logNorm; rw [norm_horizontalDeckPoint_fst]

theorem horizontalDeckPoint_fst_ne_zero_and_snd_ne_zero (v : ℝ) (j : ℤ) : (horizontalDeckPoint C v j).1 ≠ 0 ∧ (horizontalDeckPoint C v j).2 ≠ 0 := by
  refine ⟨fun h => ?_, Complex.exp_ne_zero _⟩
  have := norm_horizontalDeckPoint_fst C v j; rw [h, norm_zero, norm_expCollarHeightHalf] at this
  exact (Real.exp_pos _).ne' this.symm

theorem scaledLogNorm_horizontalDeckPoint_snd (v : ℝ) (j : ℤ) : g.scaledLogNorm (horizontalDeckPoint C v j).2 = (collarMapReAlongCurve C v - j * g.depth) / g.heightUnit := scaledLogNorm_exp _ _

theorem mem_tubeStrip_horizontalDeck_of_scaledLogNorm_eq (hP : g.CutoffProfileProperties) {p : ComplexTwoSpace} (hp0 : p.1 ≠ 0) (hp2 : p.2 ≠ 0) (hp1 : p.2 ≠ 1)
    (hlr : g.scaledLogNorm p.1 = g.scaledLogNorm (expCollarHeightHalf C)) (her : ∀ j, 0 ≤ g.neighborOffset .horizontalDeck j p.2) : p ∈ g.tubeStrip .horizontalDeck 1 := by
  have hb := scaledLogNorm_expCollarHeightHalf_pos_and_lt_one C hP
  refine ⟨hp0, hp2, hp1, by linarith, by linarith, fun j => ⟨?_, ?_⟩⟩
  · simp only [neighborLogRadius]; linarith [her j]
  · simp only [logCellCoords]; norm_num [Prod.norm_def]

theorem tubeChart_horizontalDeck_mem_middlePieceAwayFromCorners [Fact TubeCoordMembership] (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) {p : ComplexTwoSpace} (hp0 : p.1 ≠ 0) (hp2 : p.2 ≠ 0) (hp1 : p.2 ≠ 1)
    (hlr : g.scaledLogNorm p.1 = g.scaledLogNorm (expCollarHeightHalf C)) (her : ∀ j, 0 ≤ g.neighborOffset .horizontalDeck j p.2) :
    p ∈ g.normalizedTubeDomain .horizontalDeck ∧ g.normalizedTubeChart .horizontalDeck p ∈ g.middlePieceAwayFromCorners := by
  have hb := scaledLogNorm_expCollarHeightHalf_pos_and_lt_one C hP
  refine ((Fact.out : TubeCoordMembership) g hg .horizontalDeck p hp0 hp2 hp1).2.2 (by linarith) (by linarith)
    (fun j => by simp only [neighborLogRadius]; exact her j) (fun j => Or.inl ?_)
  fin_cases j <;> rfl

theorem hasCoverCoords_horizontalDeckPoint {v : ℝ} {j : ℤ} (hs : horizontalDeckPoint C v j ∈ g.tubeStrip .horizontalDeck 1) :
    g.HasCoverCoords (C.coverCoords 1 (angleOfCollarMapIm C v) halfI) ((.middle, true), g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C v j)) := by
  refine Or.inl ⟨rfl, horizontalDeckPoint C v j, hs, j, rfl, ?_, ?_⟩
  · rw [coverCoords_one_halfI, collarMap_angleOfCollarMapIm]; show exp _ = exp _; congr 1; push_cast; ring
  · rw [coverCoords_one_halfI]
    show expCollarHeightHalf C = (horizontalDeckPoint C v j).1 * _
    have hl : logNorm (horizontalDeckPoint C v j).2 = collarMapReAlongCurve C v - j * g.depth := by
      unfold horizontalDeckPoint logNorm; rw [Complex.norm_exp]; simp
    rw [hl]; unfold horizontalDeckPoint
    rw [mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
    simp
end

section
variable {g : GluingData} (C : FixedCurveCollar g)

theorem scaledLogNorm_horizontalNegBaseCoord_mul_I (t : ℝ) : g.scaledLogNorm (g.horizontalNegBaseCoord (t * I)) = 0 := by
  unfold GluingData.scaledLogNorm logNorm; rw [norm_horizontalNegBaseCoord_ofReal_mul_I]; simp

theorem neg_thousand_le_scaledLogNorm_localCoordAtOne (hP : g.CutoffProfileProperties) {t : ℝ} (ht : |t| ≤ g.expNegDepth) : -1000 ≤ g.scaledLogNorm (localCoordAtOne (g.horizontalNegBaseCoord (t * I))) := by
  apply neg_thousand_le_scaledLogNorm hP
  by_cases h0 : t = 0
  · left; subst h0; exact localCoordAtOne_horizontalNegBaseCoord_zero g
  · right
    have hq := expNegDepth_pos g
    have ha : 0 < |t| := abs_pos.2 h0
    rw [norm_localCoordAtOne_horizontalNegBaseCoord g h0, le_div_iff₀ ha]
    nlinarith

theorem neighborOffset_horizontalNegBaseCoord (hP : g.CutoffProfileProperties) {t : ℝ} (ht : |t| ≤ g.expNegDepth) :
    g.neighborOffset .horizontalNeg 0 (g.horizontalNegBaseCoord (t * I)) = 1000 / 3 ∧ g.neighborOffset .horizontalNeg 1 (g.horizontalNegBaseCoord (t * I)) = 1000 / 3 ∧
    0 ≤ g.neighborOffset .horizontalNeg 2 (g.horizontalNegBaseCoord (t * I)) := by
  have h := neg_thousand_le_scaledLogNorm_localCoordAtOne hP ht
  simp only [GluingData.neighborOffset, scaledLogNorm_horizontalNegBaseCoord_mul_I]
  refine ⟨by norm_num, by norm_num, ?_⟩
  simp; linarith

theorem bubbleFacePoint_mem_strip (hP : g.CutoffProfileProperties) {t : ℝ} (ht : |t| ≤ g.expNegDepth) : bubbleFacePoint C t ∈ g.tubeStrip .horizontalNeg 1 := by
  have hb := scaledLogNorm_expCollarHeightHalf_pos_and_lt_one C hP
  obtain ⟨e0, e1, e2⟩ := neighborOffset_horizontalNegBaseCoord hP ht
  refine ⟨expCollarHeightHalf_ne_zero C, horizontalNegBaseCoord_ofReal_mul_I_ne_zero g t, horizontalNegBaseCoord_ofReal_mul_I_ne_one g t, by simp only [bubbleFacePoint]; linarith,
    by simp only [bubbleFacePoint]; linarith, fun j => ?_⟩
  simp only [bubbleFacePoint]
  fin_cases j
  · simp only [neighborLogRadius, logCellCoords, Fin.zero_eta, Matrix.cons_val_zero] at e0 ⊢
    rw [e0]; refine ⟨by linarith, ?_⟩
    rw [Prod.norm_def]; simp only [Real.norm_eq_abs]
    refine lt_of_lt_of_le ?_ (le_max_left _ _); rw [abs_neg, abs_of_pos (by norm_num)]; norm_num
  · simp only [neighborLogRadius, logCellCoords, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at e1 ⊢
    rw [e1]; refine ⟨by linarith, ?_⟩
    rw [Prod.norm_def]; simp only [Real.norm_eq_abs]
    refine lt_of_lt_of_le ?_ (le_max_left _ _); rw [abs_neg, abs_of_pos (by norm_num)]; norm_num
  · simp only [neighborLogRadius, logCellCoords] at e2 ⊢
    simp only [Fin.reduceFinMk, Matrix.cons_val] at e2 ⊢
    refine ⟨by linarith, ?_⟩
    norm_num [Prod.norm_def]

theorem tubeChart_bubbleFacePoint_mem_middlePieceAwayFromCorners [Fact TubeCoordMembership] (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) {t : ℝ} (ht : |t| ≤ g.expNegDepth) :
    bubbleFacePoint C t ∈ g.normalizedTubeDomain .horizontalNeg ∧ g.normalizedTubeChart .horizontalNeg (bubbleFacePoint C t) ∈ g.middlePieceAwayFromCorners := by
  have hb := scaledLogNorm_expCollarHeightHalf_pos_and_lt_one C hP
  obtain ⟨e0, e1, e2⟩ := neighborOffset_horizontalNegBaseCoord hP ht
  refine ((Fact.out : TubeCoordMembership) g hg .horizontalNeg (bubbleFacePoint C t) (expCollarHeightHalf_ne_zero C) (horizontalNegBaseCoord_ofReal_mul_I_ne_zero g t) (horizontalNegBaseCoord_ofReal_mul_I_ne_one g t)).2.2
    (by simp only [bubbleFacePoint]; linarith) (by simp only [bubbleFacePoint]; linarith) (fun j => ?_) (fun j => ?_)
  · simp only [bubbleFacePoint]
    fin_cases j
    · simp only [neighborLogRadius, Fin.zero_eta, Matrix.cons_val_zero]; rw [e0]; linarith
    · simp only [neighborLogRadius, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [e1]; linarith
    · simp only [neighborLogRadius]; simp only [Fin.reduceFinMk, Matrix.cons_val]; exact e2
  · simp only [bubbleFacePoint]
    fin_cases j
    · right; simp only [Fin.zero_eta]; rw [e0]; norm_num
    · right; simp only [Fin.mk_one]; rw [e1]; norm_num
    · left; rfl

theorem hasCoverCoords_bubbleFacePoint {v t : ℝ} (hsg : collarMapReAlongCurve C v = 0) (he : exp ((v : ℂ) * I) = (2 + t * I) / (2 - t * I))
    (hv : |v| < 1) (hs : bubbleFacePoint C t ∈ g.tubeStrip .horizontalNeg 1) :
    g.HasCoverCoords (C.coverCoords 1 (angleOfCollarMapIm C v) halfI) ((.middle, false), g.normalizedTubeChart .horizontalNeg (bubbleFacePoint C t)) := by
  have hl : g.torusLattice 0 0 = 0 := by simp [GluingData.torusLattice]
  have hD : (C.coverCoords 1 (angleOfCollarMapIm C v) halfI).2 = (v : ℂ) * I := by rw [coverCoords_one_halfI, collarMap_angleOfCollarMapIm, hsg]; simp
  refine Or.inr ⟨rfl, bubbleFacePoint C t, hs, 0, 0, rfl, ?_, ?_, ?_⟩
  · rw [hl, sub_zero, hD, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hv
  · rw [hl, sub_zero, hD, he, localCoordAtOne_two_add_div_two_sub]; rfl
  · rw [coverCoords_one_halfI]; show expCollarHeightHalf C = conj (expCollarHeightHalf C); rw [conj_expCollarHeightHalf]
end

end MonopoleEquations.BubbleCollarCurves
