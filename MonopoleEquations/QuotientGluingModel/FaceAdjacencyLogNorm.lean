import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeighborTubeCompatibility
open MonopoleEquations.BubbleGluing

def faceAdjacent : TubeFace → TubeFace → Bool
  | .horizontal, .verticalDeck | .horizontalNegDeck, .verticalInv | .horizontalDeck, .vertical | .horizontalNeg, .verticalInvDeck => true
  | .horizontal, .verticalInv | .horizontalNegDeck, .vertical | .horizontalDeck, .verticalInvDeck | .horizontalNeg, .verticalDeck => true
  | .vertical, .verticalDeck | .verticalInvDeck, .verticalInv | .horizontal, .horizontalDeck | .horizontalNegDeck, .horizontalNeg => true
  | .verticalDeck, .horizontal | .verticalInv, .horizontalNegDeck | .vertical, .horizontalDeck | .verticalInvDeck, .horizontalNeg => true
  | .verticalInv, .horizontal | .vertical, .horizontalNegDeck | .verticalInvDeck, .horizontalDeck | .verticalDeck, .horizontalNeg => true
  | .verticalDeck, .vertical | .verticalInv, .verticalInvDeck | .horizontalDeck, .horizontal | .horizontalNeg, .horizontalNegDeck => true
  | _, _ => false

lemma faceAdjacent_of_isCornerGluing {k : Parameters} {D D' : TubeFace} {p p' : ComplexTwoSpace} (h : IsCornerGluing k D D' p p') : faceAdjacent D D' = true := by
  revert h; cases D <;> cases D' <;> simp [IsCornerGluing, faceAdjacent]

lemma faceAdjacent_comm (D D' : TubeFace) : faceAdjacent D D' = faceAdjacent D' D := by
  cases D <;> cases D' <;> rfl

lemma faceAdjacent_of_mem_tube_of_mem_tube {k : Parameters} (hc : TubeOverlapsAtCorners k) {D D' : TubeFace} (hne : D ≠ D') {u : ComplexTwoSpace}
    (h1 : u ∈ tube k D) (h2 : u ∈ tube k D') : faceAdjacent D D' = true := by
  obtain ⟨p, hp, rfl⟩ := h1
  obtain ⟨p', hp', he⟩ := h2
  rcases (hc D D' hne p hp p' hp').mp he.symm with h | h
  · exact faceAdjacent_of_isCornerGluing h
  · rw [faceAdjacent_comm]; exact faceAdjacent_of_isCornerGluing h

lemma faceAdjacent_triangle_free : ∀ D D' D'' : TubeFace, D ≠ D' → D ≠ D'' → D' ≠ D'' → faceAdjacent D D' = true →
    faceAdjacent D D'' = true → faceAdjacent D' D'' = true → False := by decide

lemma eq_or_eq_or_eq_of_mem_tube_of_tubeOverlapsAtCorners {k : Parameters} (hc : TubeOverlapsAtCorners k) (D D' D'' : TubeFace) (u : ComplexTwoSpace) (h1 : u ∈ tube k D)
    (h2 : u ∈ tube k D') (h3 : u ∈ tube k D'') : D = D' ∨ D = D'' ∨ D' = D'' := by
  by_contra hne
  push Not at hne
  obtain ⟨a, b, c⟩ := hne
  exact faceAdjacent_triangle_free D D' D'' a b c (faceAdjacent_of_mem_tube_of_mem_tube hc a h1 h2) (faceAdjacent_of_mem_tube_of_mem_tube hc b h1 h3) (faceAdjacent_of_mem_tube_of_mem_tube hc c h2 h3)

lemma logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  unfold logNorm; rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
lemma logNorm_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a / b) = logNorm a - logNorm b := by
  unfold logNorm; rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
lemma logNorm_inv (a : ℂ) : logNorm a⁻¹ = -logNorm a := by unfold logNorm; rw [norm_inv, Real.log_inv]
lemma logNorm_neg (a : ℂ) : logNorm (-a) = logNorm a := by unfold logNorm; rw [norm_neg]
lemma logNorm_conj (a : ℂ) : logNorm (conj a) = logNorm a := by unfold logNorm; rw [RCLike.norm_conj]
lemma logNorm_ofReal_exp (x : ℝ) : logNorm ((Real.exp x : ℝ) : ℂ) = x := by
  unfold logNorm; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x), Real.log_exp]
lemma logNorm_lt_of_norm_lt_exp {z : ℂ} {a : ℝ} (hz : z ≠ 0) (h : ‖z‖ < Real.exp a) : logNorm z < a := by
  unfold logNorm; rwa [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz)]
lemma norm_lt_exp_of_logNorm_lt {z : ℂ} {a : ℝ} (hz : z ≠ 0) (h : logNorm z < a) : ‖z‖ < Real.exp a := by
  unfold logNorm at h; rwa [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz)] at h
lemma logNorm_nonneg_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) : 0 ≤ logNorm z := Real.log_nonneg h

end MonopoleEquations.NeighborTubeCompatibility
