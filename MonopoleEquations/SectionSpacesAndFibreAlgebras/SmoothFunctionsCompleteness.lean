import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothLimitOfJetConvergence
open scoped Topology ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace SmoothLimitOfJetConvergence

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_contDiffOn_limit_of_jetNormSq_sub_lt {U : Set RealFourSpace} (hU : IsOpen U) {f : ℕ → RealFourSpace → W} (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (h : ∀ K k, IsCompact K → K ⊆ U → ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ K,
      jetNormSq k (f m - f n) x < ε) :
    ∃ g, ContDiffOn ℝ ∞ g U ∧ ∀ K k, IsCompact K → K ⊆ U → ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ K,
      jetNormSq k (f n - g) x < ε := by
  refine ⟨limitFunction f, contDiffOn_limitFunction hU hf h, fun K k hK hKU ε hε => ?_⟩
  set δ : ℝ := min 1 (ε / (k + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hev : ∀ j ∈ Finset.range (k + 1), ∀ᶠ n in atTop, ∀ x ∈ K,
      dist (limIteratedFDeriv f j x) (iteratedFDeriv ℝ j (f n) x) < δ := fun j _ =>
    Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 (tendstoLocallyUniformlyOn_iteratedFDeriv hU hf h j) K hKU hK) δ hδ0
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Filter.eventually_all_finset _).2 hev)
  refine ⟨N, fun n hn x hx => ?_⟩
  have hxU := hKU hx
  unfold jetNormSq
  calc ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j (f n - limitFunction f) x‖ ^ 2
      < ∑ _j ∈ Finset.range (k + 1), ε / (k + 1) := by
        apply Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩
        intro j hj
        rw [iteratedFDeriv_sub_of_contDiffOn hU (hf n) (contDiffOn_limitFunction hU hf h) hxU, iteratedFDeriv_limitFunction hU hf h j hxU, ← dist_eq_norm,
          dist_comm]
        have h1 := hN n hn j hj x hx
        have h2 : dist (limIteratedFDeriv f j x) (iteratedFDeriv ℝ j (f n) x) < 1 := h1.trans_le (min_le_left _ _)
        calc dist (limIteratedFDeriv f j x) (iteratedFDeriv ℝ j (f n) x) ^ 2
            ≤ dist (limIteratedFDeriv f j x) (iteratedFDeriv ℝ j (f n) x) := by
              rw [sq]; exact mul_le_of_le_one_left dist_nonneg h2.le
          _ < δ := h1
          _ ≤ ε / (k + 1) := min_le_right _ _
    _ = ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp

end SmoothLimitOfJetConvergence

theorem smoothFunctionsComplete : SmoothFunctionsComplete := by
  intro W _ _ _ U f hU hf h
  exact SmoothLimitOfJetConvergence.exists_contDiffOn_limit_of_jetNormSq_sub_lt hU hf h

instance instFactSmoothFunctionsComplete : Fact SmoothFunctionsComplete := ⟨smoothFunctionsComplete⟩

end MonopoleEquations
