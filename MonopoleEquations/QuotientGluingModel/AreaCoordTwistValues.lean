import MonopoleEquations.QuotientGluingModel.HorizontalTubeChartFirstCoord
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RealBasePointBounds
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

lemma areaCoord_zero : g.areaCoord 0 = 0 := by
  have h := g.areaCoord_neg 0
  rw [neg_zero] at h; linarith

lemma areaCoord_strictMono : StrictMono g.areaCoord := strictMono_of_deriv_pos g.deriv_areaCoord_pos

lemma areaCoord_half_depth : g.areaCoord (g.depth / 2) = 1 / 2 := by
  have h := g.areaCoord_add_depth (-(g.depth / 2))
  have h2 := g.areaCoord_neg (g.depth / 2)
  rw [show -(g.depth / 2) + g.depth = g.depth / 2 by ring] at h
  linarith

lemma areaCoord_neg_half_depth : g.areaCoord (-(g.depth / 2)) = -(1 / 2) := by rw [g.areaCoord_neg, areaCoord_half_depth]

lemma angularTwist_zero : g.twists.angularTwist 0 = 0 := g.twists.angularTwist_eq_zero 0 (by linarith [Real.pi_gt_three]) (by norm_num)

lemma areaTwist_zero : g.twists.areaTwist 0 = 0 := g.twists.areaTwist_eq_zero 0 (by norm_num)
lemma areaTwist_half : g.twists.areaTwist (1 / 2) = 1 / 2 := g.twists.areaTwist_eq_half _ (by norm_num)
lemma areaTwist_neg_half : g.twists.areaTwist (-(1 / 2)) = -(1 / 2) := by
  have h := g.twists.areaTwist_add_one (-(1 / 2))
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, areaTwist_half] at h
  linarith

lemma exists_angularTwist_eq_half : ∃ θ : ℝ, 2 ≤ θ ∧ θ ≤ 14 / 5 ∧ g.twists.angularTwist θ = 1 / 2 := by
  have hc : Continuous g.twists.angularTwist := g.twists.contDiff_angularTwist.continuous
  have h2 : g.twists.angularTwist 2 = 0 := g.twists.angularTwist_eq_zero 2 (by linarith [Real.pi_gt_three]) le_rfl
  have h3 : g.twists.angularTwist (14 / 5) = 1 := by
    have := g.twists.angularTwist_add_two_pi (14 / 5 - 2 * π)
    rw [show 14 / 5 - 2 * π + 2 * π = 14 / 5 by ring,
      g.twists.angularTwist_eq_zero _ le_rfl (by linarith [Real.pi_gt_three])] at this
    linarith
  have := intermediate_value_Icc (show (2 : ℝ) ≤ 14 / 5 by norm_num) hc.continuousOn
  rw [h2, h3] at this
  obtain ⟨θ, ⟨a, b⟩, e⟩ := this (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  exact ⟨θ, a, b, e⟩

lemma cos_lt_zero_of_two_le_of_le (θ : ℝ) (h1 : 2 ≤ θ) (h2 : θ ≤ 14 / 5) : Real.cos θ < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_four])
    (by linarith [Real.pi_gt_three])

lemma exp_add_two_pi_mul_I (z : ℂ) : exp (z + 2 * π * I) = exp z := by
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
lemma exp_sub_two_pi_mul_I (z : ℂ) : exp (z - 2 * π * I) = exp z := by
  rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

lemma norm_eq_one_of_scaledLogNorm_eq_zero (hn : NumericalBounds g) (z : ℂ) (hz : z ≠ 0) (h : g.scaledLogNorm z = 0) : ‖z‖ = 1 := by
  rw [scaledLogNorm_eq, div_eq_zero_iff] at h
  rcases h with h | h
  · rcases Real.log_eq_zero.1 h with h | h | h
    · exact absurd (norm_eq_zero.1 h) hz
    · exact h
    · linarith [norm_nonneg z]
  · linarith [heightUnit_pos hn]

variable {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma mem_offFixedPieceAwayFromCorners_of_mem (M : QuotientModel g C X) (u : ComplexTwoSpace) (hP : u ∈ g.middlePieceAwayFromCorners) (hY : u ∈ M.offFixedPiece) : u ∈ M.offFixedPieceAwayFromCorners := ⟨hP, hY.2⟩

lemma horizontalDeck_tubeChart_mem_offFixedPiece [ClosedFourManifold X] (hmem : TubeCoordMembership) (hoff : OffFixedPieceCharacterization) (hg : g.IsAdmissible) (M : QuotientModel g C X)
    (N : ℂ) (s θ : ℝ) (hN : ‖N‖ = 1) (h1 : exp (s + θ * I) ≠ 1)
    (her : ∀ j, cutLevel .horizontalDeck j ≤ g.neighborOffset .horizontalDeck j (exp (s + θ * I)))
    (hj : ¬ ∃ j : ℤ, 2 * g.areaCoord s + g.twists.angularTwist θ = j) :
    (N, exp (s + θ * I)) ∈ g.normalizedTubeDomain .horizontalDeck ∧ g.normalizedTubeChart .horizontalDeck (N, exp (s + θ * I)) ∈ M.offFixedPieceAwayFromCorners := by
  have hN0 : N ≠ 0 := by intro h; rw [h, norm_zero] at hN; norm_num at hN
  have h := ((hmem g hg .horizontalDeck (N, exp (s + θ * I)) hN0 (Complex.exp_ne_zero _) h1).2.1 hN).2 her
  have hY := ((hoff g hg C X M).2.2.2 N s θ hN h.1 h.2).2 hj
  exact ⟨h.1, mem_offFixedPieceAwayFromCorners_of_mem M _ h.2 hY⟩

lemma horizontalNeg_tubeChart_mem_offFixedPiece [ClosedFourManifold X] (hmem : TubeCoordMembership) (hoff : OffFixedPieceCharacterization) (hg : g.IsAdmissible) (M : QuotientModel g C X)
    (p : ComplexTwoSpace) (hN : ‖p.1‖ = 1) (h0 : p.2 ≠ 0) (h1 : p.2 ≠ 1) (hn1 : ‖p.2‖ ≠ 1)
    (her : ∀ j, cutLevel .horizontalNeg j ≤ g.neighborOffset .horizontalNeg j p.2) :
    p ∈ g.normalizedTubeDomain .horizontalNeg ∧ g.normalizedTubeChart .horizontalNeg p ∈ M.offFixedPieceAwayFromCorners := by
  have hN0 : p.1 ≠ 0 := by intro h; rw [h, norm_zero] at hN; norm_num at hN
  have h := ((hmem g hg .horizontalNeg p hN0 h0 h1).2.1 hN).2 her
  have hY := ((hoff g hg C X M).2.2.1 p h.1 hN h.2).2 hn1
  exact ⟨h.1, mem_offFixedPieceAwayFromCorners_of_mem M _ h.2 hY⟩

lemma middlePieceAwayFromCorners_subset_middleDomain (hM : ClosedPieceMapCompatible) (hg : g.IsAdmissible) [ClosedFourManifold X] (M : QuotientModel g C X) : g.middlePieceAwayFromCorners ⊆ g.middleDomain :=
  (hM g hg C X M).2.1

omit [TopologicalSpace X] [ChartedSpace RealFourSpace X] in
lemma exists_neighbor_tubeChart_eq_of_neighborOffset_eq_zero (hnb : NeighborPropertiesHold) (hnr : NormalizationPropertiesHold) (hn : NumericalBounds g) (hg : g.IsAdmissible) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (j : Fin 3)
    (hj : g.neighborOffset .horizontalDeck j p.2 < 100) (h0 : g.neighborOffset .horizontalDeck j p.2 = 0) :
    ∃ p' ∈ g.normalizedTubeDomain (neighbor .horizontalDeck j), g.normalizedTubeChart (neighbor .horizontalDeck j) p' = g.normalizedTubeChart .horizontalDeck p ∧ g.scaledLogNorm p'.1 = 0 ∧
      ‖p'.1‖ = 1 := by
  have hA := hnb g hg
  obtain ⟨p', hp', he⟩ := hA.exists_normalizedTubeChart_neighbor_eq .horizontalDeck j p hp hj
  have hne : TubeFace.horizontalDeck ≠ neighbor .horizontalDeck j := by fin_cases j <;> simp [neighbor]
  obtain ⟨j', hj', hl, -⟩ := hA.neighbor_of_normalizedTubeChart_eq .horizontalDeck (neighbor .horizontalDeck j) hne p hp p' hp' he.symm
  have hjj : j' = j := by
    fin_cases j <;> fin_cases j' <;> simp [neighbor] at hj' <;> rfl
  subst hjj
  have hl' : g.scaledLogNorm p'.1 = 0 := by rw [hl, ← h0]; simp [neighborLogRadius]
  exact ⟨p', hp', he, hl', norm_eq_one_of_scaledLogNorm_eq_zero hn _ ((hnr g hg).fst_ne_zero_of_mem_normalizedTubeDomain _ p' hp') hl'⟩

end MonopoleEquations.RealBasePointBounds
