import MonopoleEquations.WeightedAnalysis.MollifierCommutatorL2Bound
open scoped Topology ContDiff
open Filter MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace PlanarMollifierCommutator
open WeightedPuncturedPlane

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem integral_sq_norm_iteratedFDeriv_mollifyCommutator_le (hCv : FlatConvolutionProperties) (j : ℕ) : ∀ A : ℂ → W →L[ℝ] W', ContDiff ℝ ∞ A → HasCompactSupport A →
    ∃ C, 0 ≤ C ∧ ∀ ε > (0 : ℝ), ∀ f : ℂ → W, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ z, ‖iteratedFDeriv ℝ j (mollifyCommutator ε A f) z‖ ^ 2 ≤ ε ^ 2 * C * sumSqNormIteratedFDeriv f j := by
  induction j with
  | zero =>
    intro A hAs hAc
    obtain ⟨C, hC0, hC⟩ := integral_sq_norm_mollifyCommutator_le hCv A hAs hAc
    refine ⟨C, hC0, fun ε hε f hf hc => ?_⟩
    simp only [norm_iteratedFDeriv_zero, sumSqNormIteratedFDeriv, zero_add, Finset.sum_range_one]
    exact hC ε hε f hf hc
  | succ j ih =>
    intro A hAs hAc
    obtain ⟨hA1s, hA1c⟩ := contDiff_fderiv_apply_and_hasCompactSupport A hAs hAc 1
    obtain ⟨hAIs, hAIc⟩ := contDiff_fderiv_apply_and_hasCompactSupport A hAs hAc Complex.I
    obtain ⟨C1, h10, h1⟩ := ih _ hA1s hA1c
    obtain ⟨C2, h20, h2⟩ := ih _ hAIs hAIc
    obtain ⟨C3, h30, h3⟩ := ih A hAs hAc
    refine ⟨4 * (C1 + C2 + 2 * C3), by positivity, fun ε hε f hf hc => ?_⟩
    obtain ⟨hf1s, hf1c⟩ := contDiff_fderiv_apply_and_hasCompactSupport f hf hc 1
    obtain ⟨hfIs, hfIc⟩ := contDiff_fderiv_apply_and_hasCompactSupport f hf hc Complex.I
    have hsm := contDiff_mollifyCommutator_and_hasCompactSupport hCv hε A hAs f hf hc
    have ha1 := contDiff_mollifyCommutator_and_hasCompactSupport hCv hε _ hA1s f hf hc
    have haI := contDiff_mollifyCommutator_and_hasCompactSupport hCv hε _ hAIs f hf hc
    have hb1 := contDiff_mollifyCommutator_and_hasCompactSupport hCv hε A hAs _ hf1s hf1c
    have hbI := contDiff_mollifyCommutator_and_hasCompactSupport hCv hε A hAs _ hfIs hfIc
    set a1 := mollifyCommutator ε (fun w => fderiv ℝ A w 1) f
    set aI := mollifyCommutator ε (fun w => fderiv ℝ A w Complex.I) f
    set b1 := mollifyCommutator ε A (fun w => fderiv ℝ f w 1)
    set bI := mollifyCommutator ε A (fun w => fderiv ℝ f w Complex.I)
    have e1 : (fun y => fderiv ℝ (mollifyCommutator ε A f) y 1) = a1 + b1 :=
      funext fun y => fderiv_mollifyCommutator_apply hCv hε A hAs hAc f hf hc y 1
    have eI : (fun y => fderiv ℝ (mollifyCommutator ε A f) y Complex.I) = aI + bI :=
      funext fun y => fderiv_mollifyCommutator_apply hCv hε A hAs hAc f hf hc y Complex.I
    have ptw : ∀ z, ‖iteratedFDeriv ℝ (j + 1) (mollifyCommutator ε A f) z‖ ^ 2 ≤
        4 * ‖iteratedFDeriv ℝ j a1 z‖ ^ 2 + 4 * ‖iteratedFDeriv ℝ j b1 z‖ ^ 2 +
        4 * ‖iteratedFDeriv ℝ j aI z‖ ^ 2 + 4 * ‖iteratedFDeriv ℝ j bI z‖ ^ 2 := by
      intro z
      have h0 := sq_norm_iteratedFDeriv_succ_le _ hsm.1 j z
      rw [e1, eI] at h0
      have k1 := sq_norm_iteratedFDeriv_add_le a1 b1 ha1.1 hb1.1 j z
      have k2 := sq_norm_iteratedFDeriv_add_le aI bI haI.1 hbI.1 j z
      linarith
    have i1 := (integrable_sq_norm_iteratedFDeriv a1 ha1.1 ha1.2 j).const_mul 4
    have i2 := (integrable_sq_norm_iteratedFDeriv b1 hb1.1 hb1.2 j).const_mul 4
    have i3 := (integrable_sq_norm_iteratedFDeriv aI haI.1 haI.2 j).const_mul 4
    have i4 := (integrable_sq_norm_iteratedFDeriv bI hbI.1 hbI.2 j).const_mul 4
    have hint : ∫ z, ‖iteratedFDeriv ℝ (j + 1) (mollifyCommutator ε A f) z‖ ^ 2 ≤
        4 * (∫ z, ‖iteratedFDeriv ℝ j a1 z‖ ^ 2) + 4 * (∫ z, ‖iteratedFDeriv ℝ j b1 z‖ ^ 2) +
        4 * (∫ z, ‖iteratedFDeriv ℝ j aI z‖ ^ 2) + 4 * (∫ z, ‖iteratedFDeriv ℝ j bI z‖ ^ 2) := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) (((i1.add i2).add i3).add i4)
        (ae_of_all _ ptw)).trans (le_of_eq ?_)
      rw [integral_add' ((i1.add i2).add i3) i4, integral_add' (i1.add i2) i3, integral_add' i1 i2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    have u1 : ∫ z, ‖iteratedFDeriv ℝ j a1 z‖ ^ 2 ≤ ε ^ 2 * C1 * sumSqNormIteratedFDeriv f j := h1 ε hε f hf hc
    have u2 : ∫ z, ‖iteratedFDeriv ℝ j aI z‖ ^ 2 ≤ ε ^ 2 * C2 * sumSqNormIteratedFDeriv f j := h2 ε hε f hf hc
    have u3 : ∫ z, ‖iteratedFDeriv ℝ j b1 z‖ ^ 2 ≤ ε ^ 2 * C3 * sumSqNormIteratedFDeriv (fun y => fderiv ℝ f y 1) j :=
      h3 ε hε _ hf1s hf1c
    have u4 : ∫ z, ‖iteratedFDeriv ℝ j bI z‖ ^ 2 ≤ ε ^ 2 * C3 * sumSqNormIteratedFDeriv (fun y => fderiv ℝ f y Complex.I) j :=
      h3 ε hε _ hfIs hfIc
    have s0 : sumSqNormIteratedFDeriv f j ≤ sumSqNormIteratedFDeriv f (j + 1) := sumSqNormIteratedFDeriv_mono f (Nat.le_succ j)
    have s1 : sumSqNormIteratedFDeriv (fun y => fderiv ℝ f y 1) j ≤ sumSqNormIteratedFDeriv f (j + 1) := sumSqNormIteratedFDeriv_fderiv_apply_le f hf hc 1 (by simp) j
    have s2 : sumSqNormIteratedFDeriv (fun y => fderiv ℝ f y Complex.I) j ≤ sumSqNormIteratedFDeriv f (j + 1) :=
      sumSqNormIteratedFDeriv_fderiv_apply_le f hf hc Complex.I (by simp) j
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    have hmono₁ : ε ^ 2 * C1 * sumSqNormIteratedFDeriv f j ≤ ε ^ 2 * C1 * sumSqNormIteratedFDeriv f (j + 1) :=
      mul_le_mul_of_nonneg_left s0 (mul_nonneg hε2 h10)
    have hmono₂ : ε ^ 2 * C2 * sumSqNormIteratedFDeriv f j ≤ ε ^ 2 * C2 * sumSqNormIteratedFDeriv f (j + 1) :=
      mul_le_mul_of_nonneg_left s0 (mul_nonneg hε2 h20)
    have hthird : ε ^ 2 * C3 * sumSqNormIteratedFDeriv (fun y => fderiv ℝ f y 1) j ≤ ε ^ 2 * C3 * sumSqNormIteratedFDeriv f (j + 1) :=
      mul_le_mul_of_nonneg_left s1 (mul_nonneg hε2 h30)
    have hmonoI : ε ^ 2 * C3 * sumSqNormIteratedFDeriv (fun y => fderiv ℝ f y Complex.I) j ≤ ε ^ 2 * C3 * sumSqNormIteratedFDeriv f (j + 1) :=
      mul_le_mul_of_nonneg_left s2 (mul_nonneg hε2 h30)
    calc _ ≤ 4 * (ε ^ 2 * C1 * sumSqNormIteratedFDeriv f (j + 1)) + 4 * (ε ^ 2 * C3 * sumSqNormIteratedFDeriv f (j + 1)) +
          4 * (ε ^ 2 * C2 * sumSqNormIteratedFDeriv f (j + 1)) + 4 * (ε ^ 2 * C3 * sumSqNormIteratedFDeriv f (j + 1)) := by linarith
      _ = _ := by ring

end
end PlanarMollifierCommutator
end MonopoleEquations
