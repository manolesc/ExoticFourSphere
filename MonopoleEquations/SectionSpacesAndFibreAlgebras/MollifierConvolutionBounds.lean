import MonopoleEquations.SectionSpacesAndFibreAlgebras.IntegralJetNormSq
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace JetNormCompactness

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem compactNesting_cthickening {K' : Set RealFourSpace} (hK' : IsCompact K') :
    CompactNesting (Metric.cthickening 1 K') (Metric.cthickening 2 K') Set.univ where
  isCompact_inner := hK'.cthickening
  isCompact_outer := hK'.cthickening
  isOpen := isOpen_univ
  subset_interior := (Metric.cthickening_subset_thickening' (δ₂ := 2) (by norm_num) (by norm_num) K').trans
    (interior_maximal (Metric.thickening_subset_cthickening 2 K') Metric.isOpen_thickening)
  subset_open := Set.subset_univ _

theorem tsupport_subset_cthickening_one {K' : Set RealFourSpace} (m : ℕ) {g : RealFourSpace → W}
    (h : tsupport g ⊆ Metric.cthickening (1 / ((m : ℝ) + 1)) K') :
    tsupport g ⊆ Metric.cthickening 1 K' := by
  refine h.trans (Metric.cthickening_mono ?_ K')
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem exists_bound_convolve_and_fderiv [hc : Fact MollifierConvolutionEstimates] [h0 : Fact FlatPointwiseJetBound] {ρ : RealFourSpace → ℝ} (hρ : IsMollifierProfile ρ)
    {K' : Set RealFourSpace} (hK' : IsCompact K') (B : ℝ) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : RealFourSpace → W, ContDiff ℝ ∞ u → tsupport u ⊆ K' → integralJetNormSq K' 1 u ≤ B →
      ∀ x, ‖convolve (rescaledMollifier ρ m) u x‖ ≤ M ∧ ‖fderiv ℝ (convolve (rescaledMollifier ρ m) u) x‖ ≤ M := by
  obtain ⟨h1, -, h3, -, -⟩ := hc.out W ρ K' hρ hK'
  obtain ⟨C, hC⟩ := h3 m 5
  obtain ⟨D, hD⟩ := h0.out W _ _ _ 1 (compactNesting_cthickening hK')
  set Q := max D 0 * (max C 0 * max B 0) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨Real.sqrt Q, Real.sqrt_nonneg _, ?_⟩
  intro u hu hsu hB
  obtain ⟨hs, hts⟩ := h1 m u hu hsu
  have hts' := tsupport_subset_cthickening_one m hts
  have key : ∀ x, jetNormSq 1 (convolve (rescaledMollifier ρ m) u) x ≤ Q := by
    intro x
    by_cases hx : x ∈ Metric.cthickening 1 K'
    · have e1 := hD (convolve (rescaledMollifier ρ m) u) hs.contDiffOn x hx
      have e2 : integralJetNormSq (Metric.cthickening 2 K') (1 + 4) (convolve (rescaledMollifier ρ m) u) ≤
          integralJetNormSq Set.univ 5 (convolve (rescaledMollifier ρ m) u) :=
        integralJetNormSq_le_univ hs (hasCompactSupport_of_tsupport_subset hK'.cthickening hts') _ _
      have e3 := hC u hu hsu
      have e4 : integralJetNormSq K' 0 u ≤ B := (integralJetNormSq_mono_order hK' hu (by norm_num)).trans hB
      have f0 := integralJetNormSq_nonneg (Metric.cthickening 2 K') (1 + 4) (convolve (rescaledMollifier ρ m) u)
      have f1 := integralJetNormSq_nonneg K' 0 u
      have f2 := integralJetNormSq_nonneg Set.univ 5 (convolve (rescaledMollifier ρ m) u)
      calc jetNormSq 1 (convolve (rescaledMollifier ρ m) u) x ≤ D * integralJetNormSq (Metric.cthickening 2 K') (1 + 4) (convolve (rescaledMollifier ρ m) u) := e1
        _ ≤ max D 0 * integralJetNormSq (Metric.cthickening 2 K') (1 + 4) (convolve (rescaledMollifier ρ m) u) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) f0
        _ ≤ max D 0 * (max C 0 * max B 0) := by
          apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
          calc integralJetNormSq (Metric.cthickening 2 K') (1 + 4) (convolve (rescaledMollifier ρ m) u) ≤ integralJetNormSq Set.univ 5 (convolve (rescaledMollifier ρ m) u) := e2
            _ ≤ C * integralJetNormSq K' 0 u := e3
            _ ≤ max C 0 * integralJetNormSq K' 0 u := mul_le_mul_of_nonneg_right (le_max_left _ _) f1
            _ ≤ max C 0 * max B 0 := mul_le_mul_of_nonneg_left (e4.trans (le_max_left _ _)) (le_max_right _ _)
    · rw [jetNormSq_eq_zero_of_not_mem_tsupport 1 (fun h => hx (hts' h))]
      exact hQ0
  intro x
  have k := key x
  rw [jetNormSq_one] at k
  constructor
  · have := Real.abs_le_sqrt (show ‖convolve (rescaledMollifier ρ m) u x‖ ^ 2 ≤ Q by nlinarith [sq_nonneg ‖fderiv ℝ (convolve (rescaledMollifier ρ m) u) x‖])
    rwa [abs_norm] at this
  · have := Real.abs_le_sqrt (show ‖fderiv ℝ (convolve (rescaledMollifier ρ m) u) x‖ ^ 2 ≤ Q by nlinarith [sq_nonneg ‖convolve (rescaledMollifier ρ m) u x‖])
    rwa [abs_norm] at this

end JetNormCompactness
end MonopoleEquations
