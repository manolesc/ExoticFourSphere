import MonopoleEquations.CuspNeckDensities.CollarChartMapProperties
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section

namespace MonopoleEquations.LatticeCandidates
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem mem_Icc_ceil_floor_of_abs_add_mul_lt (x w ρ : ℝ) (hw : 0 < w) (n : ℤ) (h : |x + n * w| < ρ) :
    n ∈ Finset.Icc ⌈(-x - ρ) / w⌉ ⌊(-x + ρ) / w⌋ := by
  have h' := abs_lt.mp h
  rw [Finset.mem_Icc]; constructor
  · rw [Int.ceil_le, div_le_iff₀ hw]; linarith
  · rw [Int.le_floor, le_div_iff₀ hw]; linarith

theorem card_Icc_ceil_floor_le (x w ρ : ℝ) (hw : 0 < w) (hρ : 0 ≤ ρ) :
    ((Finset.Icc ⌈(-x - ρ) / w⌉ ⌊(-x + ρ) / w⌋).card : ℝ) ≤ 2 * ρ / w + 1 := by
  rw [Int.card_Icc]
  have ha := Int.le_ceil ((-x - ρ) / w)
  have hb := Int.floor_le ((-x + ρ) / w)
  have e : (-x + ρ) / w - (-x - ρ) / w = 2 * ρ / w := by field_simp; ring
  have hq : 0 ≤ 2 * ρ / w := by positivity
  rcases le_or_gt 0 (⌊(-x + ρ) / w⌋ + 1 - ⌈(-x - ρ) / w⌉) with hn | hn
  · have key : (((⌊(-x + ρ) / w⌋ + 1 - ⌈(-x - ρ) / w⌉).toNat : ℕ) : ℝ) =
        (((⌊(-x + ρ) / w⌋ + 1 - ⌈(-x - ρ) / w⌉ : ℤ)) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
    rw [key]; push_cast; linarith
  · rw [Int.toNat_eq_zero.mpr hn.le]; simp; linarith

def latticeCandidates (A : ℂ) (l ρ : ℝ) : Finset ℂ :=
  ((Finset.Icc ⌈(-A.re - ρ) / l⌉ ⌊(-A.re + ρ) / l⌋) ×ˢ
    (Finset.Icc ⌈(-A.im - ρ) / (2 * π)⌉ ⌊(-A.im + ρ) / (2 * π)⌋)).image
    (fun p : ℤ × ℤ => (A + rectangularLatticePoint l p.1 p.2) / (ρ : ℂ))

theorem card_latticeCandidates_le (A : ℂ) (l ρ : ℝ) (hl : 2300 ≤ l) (hρ : 0 < ρ) (hρl : ρ ≤ l / 200) :
    ((latticeCandidates A l ρ).card : ℝ) ≤ l := by
  unfold latticeCandidates
  refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
  rw [Finset.card_product, Nat.cast_mul]
  have hw : (0 : ℝ) < 2 * π := by positivity
  have c1 := card_Icc_ceil_floor_le A.re l ρ (by linarith) hρ.le
  have c2 := card_Icc_ceil_floor_le A.im (2 * π) ρ hw hρ.le
  have u1 : 2 * ρ / l ≤ 1 / 100 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hρle : 2 * ρ / (2 * π) ≤ l / 600 := by
    rw [div_le_iff₀ hw]; nlinarith [Real.pi_gt_three]
  have u0 : 0 ≤ 2 * ρ / l := by positivity
  have hρ₀ : 0 ≤ 2 * ρ / (2 * π) := by positivity
  calc _ ≤ (2 * ρ / l + 1) * (2 * ρ / (2 * π) + 1) := mul_le_mul c1 c2 (by positivity) (by positivity)
    _ ≤ l := by nlinarith

theorem mem_latticeCandidates_of_mul_eq_add_latticePoint (A : ℂ) (l ρ : ℝ) (hl : 0 < l) (hρ : 0 < ρ) (ξ' : ℂ) (hξ : ‖ξ'‖ < 1) (j k : ℤ)
    (e : (ρ : ℂ) * ξ' = A + rectangularLatticePoint l j k) : ξ' ∈ latticeCandidates A l ρ := by
  unfold latticeCandidates
  rw [Finset.mem_image]
  have hre : ρ * ξ'.re = A.re + j * l := by
    have := congrArg Complex.re e; simp [rectangularLatticePoint] at this; linarith
  have him : ρ * ξ'.im = A.im + k * (2 * π) := by
    have := congrArg Complex.im e; simp [rectangularLatticePoint] at this; linarith
  have r1 : ρ * |ξ'.re| < ρ := mul_lt_of_lt_one_right hρ (lt_of_le_of_lt (abs_re_le_norm _) hξ)
  have r2 : ρ * |ξ'.im| < ρ := mul_lt_of_lt_one_right hρ (lt_of_le_of_lt (abs_im_le_norm _) hξ)
  refine ⟨(j, k), ?_, ?_⟩
  · rw [Finset.mem_product]; constructor
    · apply mem_Icc_ceil_floor_of_abs_add_mul_lt _ _ _ hl
      rw [← hre, abs_mul, abs_of_pos hρ]; exact r1
    · apply mem_Icc_ceil_floor_of_abs_add_mul_lt _ _ _ (by positivity)
      rw [← him, abs_mul, abs_of_pos hρ]; exact r2
  · show (A + rectangularLatticePoint l j k) / (ρ : ℂ) = ξ'
    rw [div_eq_iff (ofReal_ne_zero.mpr hρ.ne'), ← e]; ring

end MonopoleEquations.LatticeCandidates

namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem exists_finset_of_chartMap_eq_add_latticePoint [Fact NeckRescalingFamilyProperties] [Fact NeckRescaleProperties] [Fact PunctureEstimatesHold] {P : LengthIndependentData} {τ₀ : ℝ} {x₀ : ℂ} (h : ChartHypotheses P τ₀ x₀) (ξ : ℂ) :
    ∃ T : Finset ℂ, (T.card : ℝ) ≤ chartModulus P τ₀ ∧
      ∀ ξ' ∈ ball (0 : ℂ) 1, (∃ j k, chartMap P τ₀ x₀ ξ' = ξ + rectangularLatticePoint P.baseModulus j k) → ξ' ∈ T := by
  have hb := thickRadius_bounds h; have hl := baseModulus_le_chartModulus h; have hd := chartDepth_bounds h
  have hρ0 : 0 < baseChartRadius P τ₀ x₀ := by unfold baseChartRadius; linarith
  have hρl : baseChartRadius P τ₀ x₀ ≤ chartModulus P τ₀ / 200 := by unfold baseChartRadius; linarith
  refine ⟨LatticeCandidates.latticeCandidates (P.modulusChange P.baseModulus (chartModulus P τ₀) ξ - chartCentre P τ₀ x₀) (chartModulus P τ₀) (baseChartRadius P τ₀ x₀),
    LatticeCandidates.card_latticeCandidates_le _ _ _ (by linarith) hρ0 hρl, ?_⟩
  rintro ξ' hξ' ⟨j, k, hjk⟩
  have hξ1 : ‖ξ'‖ < 1 := mem_ball_zero_iff.mp hξ'
  apply LatticeCandidates.mem_latticeCandidates_of_mul_eq_add_latticePoint _ _ _ (by linarith) hρ0 ξ' hξ1 j k
  have g := h.standardHypotheses.modulusChangeSpec.modulusChange_comp (chartModulus P τ₀) P.baseModulus (chartModulus P τ₀) (by linarith) (by linarith) (by linarith)
    (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * ξ')
  have d := h.standardHypotheses.modulusChangeSpec.map_add_latticePoint P.baseModulus (chartModulus P τ₀) (by linarith) (by linarith) ξ j k
  have key : chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * ξ' = P.modulusChange P.baseModulus (chartModulus P τ₀) ξ + rectangularLatticePoint (chartModulus P τ₀) j k := by
    rw [← d, ← hjk, chartMap, g.1, g.2]
  linear_combination key

end MonopoleEquations.NeckCollarCharts
