import MonopoleEquations.ExponentialDecay.ExpCompositionDerivBounds
open scoped ContDiff Topology Nat Quaternion
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma ExpWeightedDerivBounds.comp_exp_leftHalfPlane {M : ℕ → ℝ} {f : ℂ → A} (h : ExpWeightedDerivBounds univ 0 M f) (s₁ R : ℝ) (hR : 0 < R) (hRs : R ≤ Real.exp s₁) :
    ExpWeightedDerivBounds (leftHalfPlane (Real.log R)) 0 (expPullbackConstant s₁ M) (fun w => f (Complex.exp w)) :=
  comp_exp_of_iteratedFDerivNorm_le f univ isOpen_univ h.contDiffOn s₁ R hR hRs (subset_univ _) M fun j z _ => by
    have := h.iteratedFDerivNorm_le j z (mem_univ z); rwa [zero_mul, Real.exp_zero, mul_one] at this

lemma exists_radialCutoff (hMZ : InterpolatedMetricFamilyProperties) : ∃ Mχ : ℕ → ℝ, ExpWeightedDerivBounds univ 0 Mχ radialCutoff := by
  obtain ⟨M, hM0, hM⟩ := exists_iteratedFDerivNorm_le_of_eq_zero_outside_ball radialCutoff hMZ.1 1 fun z hz => (hMZ.2.1 z).2.2.2.1 hz
  exact ⟨M, hMZ.1.contDiffOn, hM0, fun j z _ => by rw [zero_mul, Real.exp_zero, mul_one]; exact hM j z⟩

lemma exists_hyperbolicProductSeed (hSA : SeedReferenceProperties) : ∃ Ms : ℕ → ℝ, ExpWeightedDerivBounds univ 0 Ms hyperbolicProductSeed := by
  have h := hSA.2.1
  choose C hC using h
  exact ⟨fun j => max (C j) 0, hSA.1.contDiffOn, fun j => le_max_right _ _, fun j z _ => by
    rw [zero_mul, Real.exp_zero, mul_one]; exact (hC j z).trans (le_max_left _ _)⟩

lemma exists_referenceConfiguration_terms (hMZ : InterpolatedMetricFamilyProperties) (hSA : SeedReferenceProperties) : ∃ M : ℕ → ℝ,
    ExpWeightedDerivBounds univ 0 M (fun z => ((1 - radialCutoff z) * Real.tanh z.re / 2) • diagonalBasisSum) ∧
    ExpWeightedDerivBounds univ 0 M (fun z => ((1 - radialCutoff z) * Real.tanh z.im / 2) • diagonalBasisSum) ∧
    ExpWeightedDerivBounds univ 0 M (fun z => (1 - radialCutoff z) • basePointSpinor) ∧ ExpWeightedDerivBounds univ 0 M radialCutoff := by
  obtain ⟨Mχ, hχ⟩ := exists_radialCutoff hMZ
  obtain ⟨Ms, hs⟩ := exists_hyperbolicProductSeed hSA
  have hU := isOpen_univ (X := ℂ)
  have h1c := (expWeightedDerivBounds_const (S := univ) (1 : ℝ)).sub hU hχ
  have w1 := h1c.bilinear_comp hU (hs.continuousLinearMap_comp hU (connectionComponent 1)) (ContinuousLinearMap.lsmul ℝ ℝ)
  have w3 := h1c.bilinear_comp hU (hs.continuousLinearMap_comp hU (connectionComponent 3)) (ContinuousLinearMap.lsmul ℝ ℝ)
  have ws := h1c.bilinear_comp hU (expWeightedDerivBounds_const (S := univ) basePointSpinor) (ContinuousLinearMap.lsmul ℝ ℝ)
  refine ⟨fun j => bilinearDerivConstant ‖ContinuousLinearMap.lsmul ℝ ℝ (E := GaugeAlgebra)‖ (fun j => ‖(1 : ℝ)‖ + Mχ j)
      (fun j => ‖connectionComponent 1‖ * Ms j) j + bilinearDerivConstant ‖ContinuousLinearMap.lsmul ℝ ℝ (E := GaugeAlgebra)‖ (fun j => ‖(1 : ℝ)‖ + Mχ j)
      (fun j => ‖connectionComponent 3‖ * Ms j) j + bilinearDerivConstant ‖ContinuousLinearMap.lsmul ℝ ℝ (E := MatterSpace)‖ (fun j => ‖(1 : ℝ)‖ + Mχ j)
      (fun _ => ‖basePointSpinor‖) j + Mχ j, ?_, ?_, ?_, ?_⟩
  · refine ((w1.of_exponent_eq (b := 0) (by ring)).of_eqOn hU fun z _ => ?_).mono_bound fun j => ?_
    · simp [connectionComponent_apply, hyperbolicProductSeed]; module
    · have := w3.const_nonneg j; have := ws.const_nonneg j; have := hχ.const_nonneg j; simp only [bilinearDerivConstant] at *; linarith
  · refine ((w3.of_exponent_eq (b := 0) (by ring)).of_eqOn hU fun z _ => ?_).mono_bound fun j => ?_
    · simp [connectionComponent_apply, hyperbolicProductSeed]; module
    · have := w1.const_nonneg j; have := ws.const_nonneg j; have := hχ.const_nonneg j; simp only [bilinearDerivConstant] at *; linarith
  · refine ((ws.of_exponent_eq (b := 0) (by ring)).of_eqOn hU fun z _ => ?_).mono_bound fun j => ?_
    · simp; module
    · have := w1.const_nonneg j; have := w3.const_nonneg j; have := hχ.const_nonneg j; simp only [bilinearDerivConstant] at *; linarith
  · refine hχ.mono_bound fun j => ?_
    have := w1.const_nonneg j; have := w3.const_nonneg j; have := ws.const_nonneg j; simp only [bilinearDerivConstant] at *; linarith

end LogStripDerivativeBounds
end MonopoleEquations
