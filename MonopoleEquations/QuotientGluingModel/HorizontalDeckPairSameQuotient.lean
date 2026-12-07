import MonopoleEquations.QuotientGluingModel.HorizontalDeckPairFamily
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace HorizontalDeckPairFamily
open BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma admissibleParams_iff_isFamilyParam (hg : g.IsAdmissible) (hMem : TubeCoordMembership) (hOff : OffFixedPieceCharacterization) (hL : 1 ≤ g.depth) [ClosedFourManifold X]
    (M : QuotientModel g C X) {x : ℂ × ℝ × ℝ} (hN : ‖x.1‖ = 1) :
    AdmissibleParams M x ↔ IsFamilyParam g (x.2.1, x.2.2) := by
  obtain ⟨N, s, θ⟩ := x
  simp only at hN
  simp only [AdmissibleParams, IsFamilyParam]
  have hoff := (hOff g hg C X M).2.2.2 N s θ hN
  constructor
  · rintro ⟨-, h1, h2, h3, hd, hY⟩
    have hb1 : -1 < g.twists.angularTwist θ := by linarith
    have hb2 : g.twists.angularTwist θ < 1 := by linarith
    have hw1 := cexp_ne_one_of_areaCoord_gt hb1 hb2 h1
    have hpc := (mem_middlePieceAwayFromCorners_iff hg hMem (by linarith) hN hw1).mp ⟨hd, hY.1⟩
    have hY' : g.normalizedTubeChart .horizontalDeck (N, exp (s + θ * I)) ∈ M.offFixedPiece := ⟨hY.1.1, hY.2⟩
    have hn := (hoff hd hY.1).mp hY'
    refine ⟨h1, h2, h3, ?_, hpc.2.2⟩
    have hne : 2 * g.areaCoord s + g.twists.angularTwist θ ≠ 1 := fun h => hn ⟨1, by rw [h]; simp⟩
    have hle : 2 * g.areaCoord s + g.twists.angularTwist θ ≤ 1 := by
      rcases le_total 0 (g.twists.angularTwist θ) with h | h <;> linarith
    exact lt_of_le_of_ne hle hne
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hb1 : -1 < g.twists.angularTwist θ := by linarith
    have hb2 : g.twists.angularTwist θ < 1 := by linarith
    have hw1 := cexp_ne_one_of_areaCoord_gt hb1 hb2 h1
    have hsb := mem_Icc_depth_of_areaCoord_mem_Icc (g := g) (s := s) (by linarith) h2
    obtain ⟨hd, hpc⟩ := (mem_middlePieceAwayFromCorners_iff hg hMem (by linarith) hN hw1).mpr ⟨hsb.1, hsb.2, h5⟩
    refine ⟨hN, h1, h2, h3, hd, hpc, ?_⟩
    have hY : g.normalizedTubeChart .horizontalDeck (N, exp (s + θ * I)) ∈ M.offFixedPiece := by
      rw [hoff hd hpc]
      rintro ⟨j, hj⟩
      have hp : 0 < 2 * g.areaCoord s + g.twists.angularTwist θ := by linarith
      have a : (0 : ℝ) < j := by rw [← hj]; exact hp
      have b : (j : ℝ) < 1 := by rw [← hj]; exact h4
      have a' : 0 < j := by exact_mod_cast a
      have b' : j < 1 := by exact_mod_cast b
      omega
    exact hY.2

lemma cexp_neg_add_eq_inv_conj (s θ : ℝ) : exp (((-s : ℝ) : ℂ) + θ * I) = (conj (exp (s + θ * I)))⁻¹ := by
  rw [← Complex.exp_conj, ← Complex.exp_neg]; congr 1; apply Complex.ext <;> simp

lemma partnerParam_eq_neg_of_angularTwist_eq_zero {s θ : ℝ} (h0 : g.twists.angularTwist θ = 0) : partnerParam g (s, θ) = -s := by
  unfold partnerParam; simp only [h0, sub_zero]; rw [← g.areaCoord_neg, areaCoordInv_areaCoord]

lemma shiftedThirdNeighborOffset_partnerParam_nonneg (hL : 1 ≤ g.depth) {s θ : ℝ} (hb1 : -1 < g.twists.angularTwist θ) (hb2 : g.twists.angularTwist θ < 1)
    (he : 0 ≤ shiftedThirdNeighborOffset g s θ) : 0 ≤ shiftedThirdNeighborOffset g (partnerParam g (s, θ)) θ := by
  by_cases h0 : g.twists.angularTwist θ = 0
  · rw [partnerParam_eq_neg_of_angularTwist_eq_zero h0]
    unfold shiftedThirdNeighborOffset at he ⊢
    rw [cexp_neg_add_eq_inv_conj]; unfold logNorm
    rw [LocalCoordAtOneNorm.norm_localCoordAtOne_conj_inv (exp_ne_zero _)]; exact he
  · exact shiftedThirdNeighborOffset_nonneg_of_cos_nonpos hL (cos_neg_of_angularTwist_mem_Ioo_of_ne_zero hb1 hb2 h0).le

lemma mem_middleDomain_of_admissibleParams (hg : g.IsAdmissible) (hMem : TubeCoordMembership) (hOff : OffFixedPieceCharacterization) (hIM : ClosedPieceMapCompatible) (hA : BasicCutoffProperties)
    (hL : 1 ≤ g.depth) [ClosedFourManifold X] (M : QuotientModel g C X) {x : ℂ × ℝ × ℝ} (hx : AdmissibleParams M x) :
    firstPoint x ∈ g.normalizedTubeDomain .horizontalDeck ∧ partnerPoint g x ∈ g.normalizedTubeDomain .horizontalDeck ∧ g.normalizedTubeChart .horizontalDeck (firstPoint x) ∈ g.middleDomain ∧
    g.normalizedTubeChart .horizontalDeck (partnerPoint g x) ∈ g.middleDomain ∧ g.normalizedTubeChart .horizontalDeck (partnerPoint g x) ∈ g.setOfLogRadiusGe 0 ∧
    (g.normalizedTubeChart .horizontalDeck (partnerPoint g x)).1 / (g.normalizedTubeChart .horizontalDeck (firstPoint x)).1 ∈ slitPlane ∧ x.1 ≠ 0 ∧
    (g.normalizedTubeChart .horizontalDeck (firstPoint x)).1 ≠ 0 ∧ (g.normalizedTubeChart .horizontalDeck (partnerPoint g x)).1 ≠ 0 := by
  obtain ⟨N, s, θ⟩ := x
  have hg' := (admissibleParams_iff_isFamilyParam hg hMem hOff hL M hx.1).mp hx
  obtain ⟨hN, h1, h2, h3, hd, hY⟩ := hx
  simp only at hN h1 h2 h3 hd hY hg'
  have hb1 : -1 < g.twists.angularTwist θ := by linarith
  have hb2 : g.twists.angularTwist θ < 1 := by linarith
  have hPcMt := (hIM g hg C X M).2.1
  have hSb := areaCoord_partnerParam (g := g) (s, θ)
  simp only at hSb
  set s' := partnerParam g (s, θ) with hs'
  have hN' : ‖(partnerPoint g (N, s, θ)).1‖ = 1 := by
    simp only [partnerPoint, norm_div, Complex.norm_conj, hN, div_one]
    rw [Complex.norm_exp]; simp
  have hw1' : exp (s' + θ * I) ≠ 1 := by
    intro h
    obtain ⟨e1, e2⟩ := eq_zero_and_eq_zero_of_exp_eq_one hb1 hb2 h
    rw [e2, angularTwist_zero] at hSb; rw [e1, areaCoord_zero] at hSb
    rw [e2, angularTwist_zero] at h1; linarith
  have hsb' := mem_Icc_depth_of_areaCoord_mem_Icc (g := g) (s := s') (by rw [hSb]; linarith) (by rw [hSb]; linarith)
  have he' := shiftedThirdNeighborOffset_partnerParam_nonneg hL hb1 hb2 hg'.2.2.2.2
  obtain ⟨hd', hpc'⟩ := (mem_middlePieceAwayFromCorners_iff hg hMem (by linarith) hN' hw1').mpr ⟨hsb'.1, hsb'.2, he'⟩
  have hn := norm_normalizedTubeChart_fst_sub_le hg.1 hA hd
  have hn' := norm_normalizedTubeChart_fst_sub_le hg.1 hA hd'
  have hw0 : exp (s + θ * I) ≠ 0 := exp_ne_zero _
  have hw0' : exp (s' + θ * I) ≠ 0 := exp_ne_zero _
  refine ⟨hd, hd', hPcMt hY.1, hPcMt hpc', hpc'.1, ?_, ?_, ne_zero_of_norm_sub_le_norm_div_four hn hw0, ne_zero_of_norm_sub_le_norm_div_four hn' hw0'⟩
  · exact div_mem_slitPlane_of_norm_sub_le hn hn' hw0 hw0' (re_exp_mul_conj_exp_eq_norm_mul_norm _ _ θ)
  · show N ≠ 0; intro h; rw [h, norm_zero] at hN; norm_num at hN

lemma sameQuotient_firstPoint_partnerPoint (hg : g.IsAdmissible) (hMem : TubeCoordMembership) (hOff : OffFixedPieceCharacterization) (hIM : ClosedPieceMapCompatible) (hA : BasicCutoffProperties)
    (hL : 1 ≤ g.depth) [ClosedFourManifold X] (M : QuotientModel g C X) {x : ℂ × ℝ × ℝ} (hx : AdmissibleParams M x) :
    g.normalizedTubeChart .horizontalDeck (firstPoint x) ∈ M.offFixedPiece ∧ g.normalizedTubeChart .horizontalDeck (partnerPoint g x) ∈ M.offFixedPiece ∧
      M.SameQuotient (g.normalizedTubeChart .horizontalDeck (firstPoint x)) (g.normalizedTubeChart .horizontalDeck (partnerPoint g x)) := by
  obtain ⟨hd, hd', hu, hu', hpp, -⟩ := mem_middleDomain_of_admissibleParams hg hMem hOff hIM hA hL M hx
  have hYc : g.normalizedTubeChart .horizontalDeck (firstPoint x) ∈ M.offFixedPieceAwayFromCorners := hx.2.2.2.2.2
  obtain ⟨N, s, θ⟩ := x
  have hN : ‖N‖ = 1 := hx.1
  have hphi : g.FoldGluing ((.middle, true), g.normalizedTubeChart .horizontalDeck (firstPoint (N, s, θ)))
      ((.middle, false), g.normalizedTubeChart .horizontalDeck (partnerPoint g (N, s, θ))) := by
    right; right; right
    refine ⟨rfl, rfl, rfl, hu, hu', firstPoint (N, s, θ), hd, partnerPoint g (N, s, θ), hd', rfl, rfl, ?_, ?_⟩
    · show logNorm N / g.heightUnit < 1; unfold logNorm; rw [hN, Real.log_one, zero_div]; norm_num
    · refine ⟨s, partnerParam g (s, θ), θ, 0, rfl, rfl, ?_, ?_⟩
      · rw [areaCoord_partnerParam]; simp
      · simp only [partnerPoint, firstPoint, areaCoord_partnerParam]; simp
  have hR3 : g.RelAfterSectors ((.middle, true), g.normalizedTubeChart .horizontalDeck (firstPoint (N, s, θ)))
      ((.middle, false), g.normalizedTubeChart .horizontalDeck (partnerPoint g (N, s, θ))) :=
    Or.inl (Or.inr ⟨_, _, Or.inl ⟨hu, rfl⟩, hphi, Or.inl ⟨hu', rfl⟩⟩)
  have heq := (M.isQuotientPresentation.eq_iff_rel (.middle, true) (.middle, false) _ hu _ hu').mpr hR3
  have hτ := M.involution_pieceMap (.middle, false) _ hu'
  have hm : M.closedPieceMap (g.normalizedTubeChart .horizontalDeck (firstPoint (N, s, θ))) = M.pieceMap (.middle, true) (g.normalizedTubeChart .horizontalDeck (firstPoint (N, s, θ))) := by
    unfold QuotientModel.closedPieceMap; rw [if_pos hu]
  have hm' : M.closedPieceMap (g.normalizedTubeChart .horizontalDeck (partnerPoint g (N, s, θ))) =
      M.pieceMap (.middle, true) (g.normalizedTubeChart .horizontalDeck (partnerPoint g (N, s, θ))) := by
    unfold QuotientModel.closedPieceMap; rw [if_pos hu']
  have key : M.closedPieceMap (g.normalizedTubeChart .horizontalDeck (partnerPoint g (N, s, θ))) = M.tubularInvolution.involution (M.closedPieceMap (g.normalizedTubeChart .horizontalDeck (firstPoint (N, s, θ)))) := by
    rw [hm', hm, heq, hτ]; rfl
  refine ⟨⟨hYc.1.1, hYc.2⟩, ⟨hpp, ?_⟩, Or.inr key⟩
  rw [key, M.tubularInvolution.involution_involution]
  intro h; exact hYc.2 h.symm

end HorizontalDeckPairFamily
end MonopoleEquations
