import MonopoleEquations.QuotientGluingModel.TubeDomainCornerExistence
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeighborTubeCompatibility
open MonopoleEquations.BubbleGluing

variable {g : GluingData}
namespace StandingAssumptions
variable (E : StandingAssumptions g)
include E

lemma exists_normalizedTubeChart_eq_of_isCornerGluing {D D' : TubeFace} (hne : D ≠ D') {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) {P' : ComplexTwoSpace} (hP' : P' ∈ tubeDomain g.params D')
    (hc : IsCornerGluing g.params D D' (g.fromNormalized D p) P' ∨ IsCornerGluing g.params D' D P' (g.fromNormalized D p)) :
    ∃ p' ∈ g.normalizedTubeDomain D', g.normalizedTubeChart D' p' = g.normalizedTubeChart D p := by
  obtain ⟨p', hp', he⟩ := E.from_normalized.exists_fromNormalized_eq D' P' hP'
  refine ⟨p', hp', ?_⟩
  show tubeChart g.params D' (g.fromNormalized D' p') = tubeChart g.params D (g.fromNormalized D p)
  rw [he]
  exact ((E.tube_atlas.tubeOverlapsAtCorners D D' hne _ hp.2.2 _ hP').mpr hc).symm

lemma norm_lt_exp_neg_depth_div_five_of_ne_zero {z : ℂ} (hz : z ≠ 0) (h : g.scaledLogNorm z < -200) : ‖z‖ < Real.exp (-g.depth / 5) := by
  have := E.norm_lt_exp_of_scaledLogNorm_lt hz h
  rwa [show -200 * g.depth / 1000 = -g.depth / 5 by ring] at this

lemma ne_zero_and_norm_lt_exp_neg_depth_div_five {z : ℂ} (h : g.scaledLogNorm z < -200) : z ≠ 0 ∧ ‖z‖ < Real.exp (-g.depth / 5) :=
  ⟨E.ne_zero_of_scaledLogNorm_lt (by norm_num) h, E.norm_lt_exp_neg_depth_div_five_of_ne_zero (E.ne_zero_of_scaledLogNorm_lt (by norm_num) h) h⟩

lemma ne_zero_and_norm_lt_exp_neg_depth_div_two {z : ℂ} (h : g.scaledLogNorm z < -500) : z ≠ 0 ∧ ‖z‖ < Real.exp (-g.depth / 2) := by
  have hz := E.ne_zero_of_scaledLogNorm_lt (by norm_num) h
  refine ⟨hz, ?_⟩
  have := E.norm_lt_exp_of_scaledLogNorm_lt hz h
  rwa [show -500 * g.depth / 1000 = -g.depth / 2 by ring] at this

lemma norm_inv_lt_exp_neg_depth_div_five {z : ℂ} (hz : z ≠ 0) (h : 200 < g.scaledLogNorm z) : ‖z⁻¹‖ < Real.exp (-g.depth / 5) := by
  apply E.norm_lt_exp_neg_depth_div_five_of_ne_zero (inv_ne_zero hz)
  have e : g.scaledLogNorm z⁻¹ = -g.scaledLogNorm z := by rw [E.scaledLogNorm_eq, E.scaledLogNorm_eq, logNorm_inv]; ring
  rw [e]; linarith

lemma norm_sub_one_lt_of_norm_localCoordAtOne_lt {w : ℂ} (h0 : localCoordAtOne w ≠ 0) (hs : ‖localCoordAtOne w‖ < Real.exp (-g.depth / 2)) : ‖w - 1‖ < 1 / 1000 := by
  have h1 := E.exp_neg_depth_div_two_lt_tubeRadius_sq
  have h2 := E.tubeRadius_lt_inv_ten_pow_twelve
  have h3 := E.tubeRadius_pos
  have : tubeRadius g.params ^ 2 < 1 / 10 ^ 12 := by nlinarith
  have := norm_sub_one_le_of_norm_localCoordAtOne_le h0 (by linarith)
  linarith

lemma fromNormalized_horizontalNeg_snd {p : ComplexTwoSpace} (hp : p.1 ≠ 0) (h0 : p.2 ≠ 0) (h1 : p.2 ≠ 1) (h : ‖p.2 - 1‖ < 1 / 1000) :
    (g.fromNormalized .horizontalNeg p).2 = p.2 := by
  have a := abs_norm_sub_norm_le p.2 1
  simp at a
  have ab : |‖p.2‖ - 1| < 1 / 1000 := by linarith
  rw [abs_lt] at ab
  have hx : 0 < ‖p.2‖ := by linarith
  have l1 := Real.log_le_sub_one_of_pos hx
  have l2 := Real.one_sub_inv_le_log_of_pos hx
  have l3 : ‖p.2‖⁻¹ < 2 := by rw [inv_lt_comm₀ hx (by norm_num)]; linarith
  have hb : |logNorm p.2| ≤ 1 := by unfold logNorm; rw [abs_le]; constructor <;> linarith
  show p.2 * exp (-((g.twists.radialTwist (logNorm p.2) : ℝ) : ℂ) * I) = p.2
  rw [g.twists.radialTwist_eq_zero _ hb]; simp

lemma exists_verticalDeck_eq_horizontal_of_scaledLogNorm_lt {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontal) (h : g.scaledLogNorm p.2 + 500 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .verticalDeck, g.normalizedTubeChart .verticalDeck p' = g.normalizedTubeChart .horizontal p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.norm_lt_exp_neg_depth_div_five_of_ne_zero m0 (by linarith)
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerZeroInfinity_of_mem_horizontalTubeDomain (P := g.fromNormalized .horizontal p) hp.2.2 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inl hc)

lemma exists_verticalInv_eq_horizontalNegDeck_of_scaledLogNorm_lt {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNegDeck) (h : g.scaledLogNorm p.2 + 500 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .verticalInv, g.normalizedTubeChart .verticalInv p' = g.normalizedTubeChart .horizontalNegDeck p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.norm_lt_exp_neg_depth_div_five_of_ne_zero m0 (by linarith)
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerZeroInfinity_of_mem_horizontalTubeDomain (P := g.fromNormalized .horizontalNegDeck p) hp.2.2 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inl hc)

lemma exists_vertical_eq_horizontalDeck_of_scaledLogNorm_lt {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (h : g.scaledLogNorm p.2 + 500 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .vertical, g.normalizedTubeChart .vertical p' = g.normalizedTubeChart .horizontalDeck p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.norm_lt_exp_neg_depth_div_five_of_ne_zero m0 (by linarith)
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerZeroInfinity_of_mem_horizontalTubeDomain (P := g.fromNormalized .horizontalDeck p) hp.2.2 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inl hc)

lemma exists_verticalInvDeck_eq_horizontalNeg_of_scaledLogNorm_lt {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (h : g.scaledLogNorm p.2 + 1000 / 3 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .verticalInvDeck, g.normalizedTubeChart .verticalInvDeck p' = g.normalizedTubeChart .horizontalNeg p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.norm_lt_exp_neg_depth_div_five_of_ne_zero m0 (by linarith)
  rw [← (logNorm_fst_fromNormalized_horizontalNeg_and_norm_snd E n1 m0 m1).2.1] at hs
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerZeroInfinity_of_mem_horizontalTubeDomain (P := g.fromNormalized .horizontalNeg p) hp.2.2 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inl hc)

lemma exists_tubeChart_verticalInv_eq_horizontal {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontal) (h : 1000 / 3 - g.scaledLogNorm p.2 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .verticalInv, g.normalizedTubeChart .verticalInv p' = g.normalizedTubeChart .horizontal p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.norm_inv_lt_exp_neg_depth_div_five m0 (by linarith)
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerInfinityZero_of_mem_horizontalTubeDomain (P := g.fromNormalized .horizontal p) hp.2.2 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inl hc)

lemma exists_tubeChart_vertical_eq_horizontalNegDeck {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNegDeck) (h : 1000 / 3 - g.scaledLogNorm p.2 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .vertical, g.normalizedTubeChart .vertical p' = g.normalizedTubeChart .horizontalNegDeck p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.norm_inv_lt_exp_neg_depth_div_five m0 (by linarith)
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerInfinityZero_of_mem_horizontalTubeDomain (P := g.fromNormalized .horizontalNegDeck p) hp.2.2 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inl hc)

lemma exists_tubeChart_verticalInvDeck_eq_horizontalDeck {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (h : 500 - g.scaledLogNorm p.2 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .verticalInvDeck, g.normalizedTubeChart .verticalInvDeck p' = g.normalizedTubeChart .horizontalDeck p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.norm_inv_lt_exp_neg_depth_div_five m0 (by linarith)
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerInfinityZero_of_mem_horizontalTubeDomain (P := g.fromNormalized .horizontalDeck p) hp.2.2 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inl hc)

lemma exists_tubeChart_verticalDeck_eq_horizontalNeg {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (h : 1000 / 3 - g.scaledLogNorm p.2 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .verticalDeck, g.normalizedTubeChart .verticalDeck p' = g.normalizedTubeChart .horizontalNeg p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.norm_inv_lt_exp_neg_depth_div_five m0 (by linarith)
  rw [norm_inv, ← (logNorm_fst_fromNormalized_horizontalNeg_and_norm_snd E n1 m0 m1).2.1, ← norm_inv] at hs
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerInfinityZero_of_mem_horizontalTubeDomain (P := g.fromNormalized .horizontalNeg p) hp.2.2 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inl hc)

lemma exists_tubeChart_horizontalDeck_eq_horizontal {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontal) (h : g.scaledLogNorm (localCoordAtOne p.2) + 2000 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .horizontalDeck, g.normalizedTubeChart .horizontalDeck p' = g.normalizedTubeChart .horizontal p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  obtain ⟨x0, hs⟩ := E.ne_zero_and_norm_lt_exp_neg_depth_div_two (by linarith)
  obtain ⟨P', hP', hc, -⟩ := E.exists_isNodeCorner_of_mem_horizontalTubeDomain (P := g.fromNormalized .horizontal p) hp.2.2 x0 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inl hc)

lemma exists_tubeChart_horizontalNeg_eq_horizontalNegDeck {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNegDeck) (h : g.scaledLogNorm (localCoordAtOne p.2) + 2000 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .horizontalNeg, g.normalizedTubeChart .horizontalNeg p' = g.normalizedTubeChart .horizontalNegDeck p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  obtain ⟨x0, hs⟩ := E.ne_zero_and_norm_lt_exp_neg_depth_div_two (by linarith)
  obtain ⟨P', hP', hc, -⟩ := E.exists_isNodeCorner_of_mem_horizontalTubeDomain (P := g.fromNormalized .horizontalNegDeck p) hp.2.2 x0 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inl hc)

lemma exists_tubeChart_horizontal_eq_horizontalDeck {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (h : g.scaledLogNorm (localCoordAtOne p.2) + 1000 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .horizontal, g.normalizedTubeChart .horizontal p' = g.normalizedTubeChart .horizontalDeck p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  obtain ⟨x0, hs⟩ := E.ne_zero_and_norm_lt_exp_neg_depth_div_two (by linarith)
  obtain ⟨P', hP', -, hc⟩ := E.exists_isNodeCorner_of_mem_horizontalTubeDomain (P := g.fromNormalized .horizontalDeck p) hp.2.2 x0 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inr hc)

lemma exists_tubeChart_horizontalNegDeck_eq_horizontalNeg {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (h : g.scaledLogNorm (localCoordAtOne p.2) + 1000 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .horizontalNegDeck, g.normalizedTubeChart .horizontalNegDeck p' = g.normalizedTubeChart .horizontalNeg p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  obtain ⟨x0, hs⟩ := E.ne_zero_and_norm_lt_exp_neg_depth_div_two (by linarith)
  have hw : (g.fromNormalized .horizontalNeg p).2 = p.2 := E.fromNormalized_horizontalNeg_snd n1 m0 m1 (E.norm_sub_one_lt_of_norm_localCoordAtOne_lt x0 hs)
  rw [← hw] at x0 hs
  obtain ⟨P', hP', -, hc⟩ := E.exists_isNodeCorner_of_mem_horizontalTubeDomain (P := g.fromNormalized .horizontalNeg p) hp.2.2 x0 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inr hc)

lemma exists_tubeChart_horizontalNegDeck_eq_vertical {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .vertical) (h : g.scaledLogNorm (transitionAtZero p.2) + 2000 / 3 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .horizontalNegDeck, g.normalizedTubeChart .horizontalNegDeck p' = g.normalizedTubeChart .vertical p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.ne_zero_and_norm_lt_exp_neg_depth_div_five (by linarith)
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerInfinityZero_of_mem_verticalTubeDomain (P := g.fromNormalized .vertical p) hp.2.2 hs.1 hs.2
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inr hc)

lemma exists_tubeChart_horizontalNeg_eq_verticalDeck {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalDeck) (h : g.scaledLogNorm (transitionAtZero p.2) + 2000 / 3 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .horizontalNeg, g.normalizedTubeChart .horizontalNeg p' = g.normalizedTubeChart .verticalDeck p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.ne_zero_and_norm_lt_exp_neg_depth_div_five (by linarith)
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerInfinityZero_of_mem_verticalTubeDomain (P := g.fromNormalized .verticalDeck p) hp.2.2 hs.1 hs.2
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inr hc)

lemma exists_tubeChart_horizontal_eq_verticalInv {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInv) (h : g.scaledLogNorm (transitionAtZero p.2) + 2000 / 3 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .horizontal, g.normalizedTubeChart .horizontal p' = g.normalizedTubeChart .verticalInv p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.ne_zero_and_norm_lt_exp_neg_depth_div_five (by linarith)
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerInfinityZero_of_mem_verticalTubeDomain (P := g.fromNormalized .verticalInv p) hp.2.2 hs.1 hs.2
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inr hc)

lemma exists_tubeChart_horizontalDeck_eq_verticalInvDeck {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInvDeck) (h : g.scaledLogNorm (transitionAtZero p.2) + 3000 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .horizontalDeck, g.normalizedTubeChart .horizontalDeck p' = g.normalizedTubeChart .verticalInvDeck p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.ne_zero_and_norm_lt_exp_neg_depth_div_five (by linarith)
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerInfinityZero_of_mem_verticalTubeDomain (P := g.fromNormalized .verticalInvDeck p) hp.2.2 hs.1 hs.2
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inr hc)

lemma exists_tubeChart_horizontalDeck_eq_vertical {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .vertical) (h : g.scaledLogNorm (transitionAtInfinity p.2) + 3000 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .horizontalDeck, g.normalizedTubeChart .horizontalDeck p' = g.normalizedTubeChart .vertical p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.ne_zero_and_norm_lt_exp_neg_depth_div_five (by linarith)
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerZeroInfinity_of_mem_verticalTubeDomain (P := g.fromNormalized .vertical p) hp.2.2 hs.1 hs.2
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inr hc)

lemma exists_tubeChart_horizontal_eq_verticalDeck {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalDeck) (h : g.scaledLogNorm (transitionAtInfinity p.2) + 1000 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .horizontal, g.normalizedTubeChart .horizontal p' = g.normalizedTubeChart .verticalDeck p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.ne_zero_and_norm_lt_exp_neg_depth_div_five (by linarith)
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerZeroInfinity_of_mem_verticalTubeDomain (P := g.fromNormalized .verticalDeck p) hp.2.2 hs.1 hs.2
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inr hc)

lemma exists_tubeChart_horizontalNegDeck_eq_verticalInv {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInv) (h : g.scaledLogNorm (transitionAtInfinity p.2) + 1000 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .horizontalNegDeck, g.normalizedTubeChart .horizontalNegDeck p' = g.normalizedTubeChart .verticalInv p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.ne_zero_and_norm_lt_exp_neg_depth_div_five (by linarith)
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerZeroInfinity_of_mem_verticalTubeDomain (P := g.fromNormalized .verticalInv p) hp.2.2 hs.1 hs.2
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inr hc)

lemma exists_tubeChart_horizontalNeg_eq_verticalInvDeck {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInvDeck) (h : g.scaledLogNorm (transitionAtInfinity p.2) + 2000 / 3 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .horizontalNeg, g.normalizedTubeChart .horizontalNeg p' = g.normalizedTubeChart .verticalInvDeck p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  have hs := E.ne_zero_and_norm_lt_exp_neg_depth_div_five (by linarith)
  obtain ⟨P', hP', hc⟩ := E.exists_isCornerZeroInfinity_of_mem_verticalTubeDomain (P := g.fromNormalized .verticalInvDeck p) hp.2.2 hs.1 hs.2
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inr hc)

lemma exists_tubeChart_verticalDeck_eq_vertical {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .vertical) (h : g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .verticalDeck, g.normalizedTubeChart .verticalDeck p' = g.normalizedTubeChart .vertical p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  obtain ⟨x0, hs⟩ := E.ne_zero_and_norm_lt_exp_neg_depth_div_two (by linarith)
  obtain ⟨P', hP', hc, -⟩ := E.exists_isCornerIndexTwo_of_mem_verticalTubeDomain (P := g.fromNormalized .vertical p) hp.2.2 x0 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inl hc)

lemma exists_tubeChart_vertical_eq_verticalDeck {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalDeck) (h : g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .vertical, g.normalizedTubeChart .vertical p' = g.normalizedTubeChart .verticalDeck p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  obtain ⟨x0, hs⟩ := E.ne_zero_and_norm_lt_exp_neg_depth_div_two (by linarith)
  obtain ⟨P', hP', -, hc⟩ := E.exists_isCornerIndexTwo_of_mem_verticalTubeDomain (P := g.fromNormalized .verticalDeck p) hp.2.2 x0 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inr hc)

lemma exists_tubeChart_verticalInv_eq_verticalInvDeck {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInvDeck) (h : g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .verticalInv, g.normalizedTubeChart .verticalInv p' = g.normalizedTubeChart .verticalInvDeck p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  obtain ⟨x0, hs⟩ := E.ne_zero_and_norm_lt_exp_neg_depth_div_two (by linarith)
  obtain ⟨P', hP', hc, -⟩ := E.exists_isCornerIndexTwo_of_mem_verticalTubeDomain (P := g.fromNormalized .verticalInvDeck p) hp.2.2 x0 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inl hc)

lemma exists_tubeChart_verticalInvDeck_eq_verticalInv {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInv) (h : g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3 < 100) :
    ∃ p' ∈ g.normalizedTubeDomain .verticalInvDeck, g.normalizedTubeChart .verticalInvDeck p' = g.normalizedTubeChart .verticalInv p := by
  obtain ⟨n1, m0, m1⟩ := E.ne_zero_and_ne_one_of_mem_normalizedTubeDomain hp
  obtain ⟨x0, hs⟩ := E.ne_zero_and_norm_lt_exp_neg_depth_div_two (by linarith)
  obtain ⟨P', hP', -, hc⟩ := E.exists_isCornerIndexTwo_of_mem_verticalTubeDomain (P := g.fromNormalized .verticalInv p) hp.2.2 x0 hs
  exact E.exists_normalizedTubeChart_eq_of_isCornerGluing (by decide) hp hP' (Or.inr hc)

end StandingAssumptions
end MonopoleEquations.NeighborTubeCompatibility
