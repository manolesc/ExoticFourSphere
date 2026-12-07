import MonopoleEquations.QuotientGluingModel.HorizontalNegMovedPointParams
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HorizontalNegFoldConnectivity
open MonopoleEquations.BubbleGluing

lemma fst_normalizedTubeChart (hS : IsOrderFourSymmetry) (g : GluingData) (P : ComplexTwoSpace) :
    (g.normalizedTubeChart .horizontalNeg P).1 = -((g.fromNormalized .horizontalNeg P).2 * (1 - horizontalFirstCoordCorrection g.params (g.fromNormalized .horizontalNeg P)))⁻¹ := by
  show (negInversionSymmetry (deckInvolution (horizontalTubeChart g.params (g.fromNormalized .horizontalNeg P)))).1 = _
  rw [(hS.fst_apply _).1, (hS.fst_apply _).2, horizontalTubeChart_fst]

lemma snd_fromNormalized (g : GluingData) (N w : ℂ) :
    (g.fromNormalized .horizontalNeg (N, w)).2 = w * exp (((-g.twists.radialTwist (logNorm w) : ℝ) : ℂ) * I) := by
  simp only [GluingData.fromNormalized, Complex.ofReal_neg]

lemma logNorm_inv_conj (w : ℂ) : logNorm (conj w)⁻¹ = -logNorm w := by
  unfold logNorm; rw [norm_inv, Complex.norm_conj, Real.log_inv]

lemma snd_fromNormalized_foldingMap (g : GluingData) (N w : ℂ) :
    (g.fromNormalized .horizontalNeg (horizontalNegFoldingMap (N, w))).2 = (conj w)⁻¹ * exp (((g.twists.radialTwist (logNorm w) : ℝ) : ℂ) * I) := by
  show (g.fromNormalized .horizontalNeg ((conj N)⁻¹, (conj w)⁻¹)).2 = _
  rw [snd_fromNormalized, logNorm_inv_conj, g.twists.radialTwist_neg, neg_neg]

lemma fromNormalized_mem_horizontalTubeDomain {g : GluingData} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) : g.fromNormalized .horizontalNeg p ∈ horizontalTubeDomain g.params := hp.2.2

lemma norm_localCoordAtOne_inv_conj (w : ℂ) (hw0 : w ≠ 0) : ‖localCoordAtOne (conj w)⁻¹‖ = ‖localCoordAtOne w‖ := by
  rw [norm_localCoordAtOne, norm_localCoordAtOne]
  have hc : conj w ≠ 0 := by simpa using hw0
  have e1 : (conj w)⁻¹ + 1 = conj (w + 1) / conj w := by
    rw [map_add, map_one]; field_simp; ring
  have e2 : (conj w)⁻¹ - 1 = -conj (w - 1) / conj w := by
    rw [map_sub, map_one]; field_simp; ring
  have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  rw [e1, e2, norm_div, norm_div, norm_neg, Complex.norm_conj, Complex.norm_conj, Complex.norm_conj]
  by_cases h : ‖w + 1‖ = 0
  · rw [h]; simp
  · field_simp

lemma neighborOffset_inv_conj (g : GluingData) (w : ℂ) (hw0 : w ≠ 0) :
    g.neighborOffset .horizontalNeg 0 (conj w)⁻¹ = g.neighborOffset .horizontalNeg 1 w ∧ g.neighborOffset .horizontalNeg 1 (conj w)⁻¹ = g.neighborOffset .horizontalNeg 0 w ∧
      g.neighborOffset .horizontalNeg 2 (conj w)⁻¹ = g.neighborOffset .horizontalNeg 2 w := by
  have hlr : g.scaledLogNorm (conj w)⁻¹ = -g.scaledLogNorm w := by unfold GluingData.scaledLogNorm; rw [logNorm_inv_conj]; ring
  have hX : g.scaledLogNorm (localCoordAtOne (conj w)⁻¹) = g.scaledLogNorm (localCoordAtOne w) := by unfold GluingData.scaledLogNorm logNorm; rw [norm_localCoordAtOne_inv_conj w hw0]
  refine ⟨?_, ?_, ?_⟩
  · show g.scaledLogNorm (conj w)⁻¹ + 1000 / 3 = 1000 / 3 - g.scaledLogNorm w
    rw [hlr]; ring
  · show 1000 / 3 - g.scaledLogNorm (conj w)⁻¹ = g.scaledLogNorm w + 1000 / 3
    rw [hlr]; ring
  · show g.scaledLogNorm (localCoordAtOne (conj w)⁻¹) + 1000 = g.scaledLogNorm (localCoordAtOne w) + 1000
    rw [hX]

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma closedPieceMap_foldingMap_eq_involution (M : QuotientModel g C X) {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hp' : p' ∈ g.normalizedTubeDomain .horizontalNeg)
    (hlr : g.scaledLogNorm p.1 < 1) (he : p' = horizontalNegFoldingMap p) (hMt : g.normalizedTubeChart .horizontalNeg p ∈ g.middleDomain)
    (hMt' : g.normalizedTubeChart .horizontalNeg p' ∈ g.middleDomain) : M.closedPieceMap (g.normalizedTubeChart .horizontalNeg p') = M.tubularInvolution.involution (M.closedPieceMap (g.normalizedTubeChart .horizontalNeg p)) := by
  have hm : ∀ u ∈ g.middleDomain, M.closedPieceMap u = M.pieceMap (.middle, true) u := fun u hu => by
    unfold QuotientModel.closedPieceMap; rw [if_pos hu]
  rw [hm _ hMt', hm _ hMt, M.involution_pieceMap (.middle, true) _ hMt]
  have hR : g.RelAfterSectors ((.middle, false), g.normalizedTubeChart .horizontalNeg p) ((.middle, true), g.normalizedTubeChart .horizontalNeg p') :=
    Or.inl (Or.inr ⟨(((.middle, false) : LabeledPiece), g.normalizedTubeChart .horizontalNeg p), (((.middle, true) : LabeledPiece), g.normalizedTubeChart .horizontalNeg p'),
      Or.inl ⟨hMt, rfl⟩,
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hMt, hMt', p, hp, p', hp', rfl, rfl, hlr, he⟩)),
      Or.inl ⟨hMt', rfl⟩⟩)
  exact ((M.isQuotientPresentation.eq_iff_rel (.middle, false) (.middle, true) _ hMt _ hMt').2 hR).symm

lemma continuousAt_logNorm {z : ℂ} (h : z ≠ 0) : ContinuousAt logNorm z := by
  show ContinuousAt (fun z : ℂ => Real.log ‖z‖) z
  exact (Real.continuousAt_log (norm_ne_zero_iff.2 h)).comp continuous_norm.continuousAt

lemma continuousAt_horizontalNegFoldingMap {q : ComplexTwoSpace} (h1 : q.1 ≠ 0) (h2 : q.2 ≠ 0) : ContinuousAt horizontalNegFoldingMap q := by
  unfold horizontalNegFoldingMap
  refine ContinuousAt.prodMk ?_ ?_
  · exact ((Complex.continuous_conj.comp continuous_fst).continuousAt).inv₀ (by simpa using h1)
  · exact ((Complex.continuous_conj.comp continuous_snd).continuousAt).inv₀ (by simpa using h2)

end MonopoleEquations.HorizontalNegFoldConnectivity
