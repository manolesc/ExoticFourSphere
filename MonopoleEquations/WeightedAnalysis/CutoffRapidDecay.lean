import MonopoleEquations.WeightedAnalysis.SlowWeightCutoffFunction
open scoped Topology ContDiff
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SlowWeightCutoff
open WeightedPuncturedPlane

theorem exists_bound_scaledJetNormSq_cutoff [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] (k : ℕ) : ∃ C, ∀ n : ℕ, ∀ z ∈ originComplement, scaledJetNormSq k (exhaustionCutoff n) z ≤ C ∧
    ∀ i, scaledJetNormSq k (fun w => slowWeight w * lengthScale w * fderiv ℝ (exhaustionCutoff n) w (coordDirection i)) z ≤ C := by
  obtain ⟨C1, hC1⟩ := exists_scaledJetNormSq_comp_slowWeight_div_le k cutoffProfile isSmoothBoundedWithCompactDeriv_cutoffProfile
  obtain ⟨C3, hC3⟩ := exists_scaledJetNormSq_comp_slowWeight_div_le k cutoffDerivProfile isSmoothBoundedWithCompactDeriv_cutoffDerivProfile
  obtain ⟨D, hD⟩ := exists_scaledJetNormSq_scaledPartialSlowWeight_le k
  obtain ⟨Cp, -, hCp⟩ := exists_scaledJetNormSq_bilinear_le (A := ℝ) (A'' := ℝ) (ContinuousLinearMap.mul ℝ ℝ) k
  refine ⟨max C1 (Cp * (C3 * D)), fun n z hz => ⟨?_, fun i => ?_⟩⟩
  · rw [scaledJetNormSq_congr_of_eqOn k hz (fun w hw => cutoff_eq_cutoffProfile n hw)]
    exact (hC1 n z hz).trans (le_max_left _ _)
  · have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have heq : ∀ w ∈ originComplement, slowWeight w * lengthScale w * fderiv ℝ (exhaustionCutoff n) w (coordDirection i) =
        ContinuousLinearMap.mul ℝ ℝ (cutoffDerivProfile (slowWeight w / ((n : ℝ) + 1))) (scaledPartialSlowWeight i w) := by
      intro w hw
      have hf : fderiv ℝ (exhaustionCutoff n) w = fderiv ℝ (fun w => cutoffProfile (slowWeight w / ((n : ℝ) + 1))) w :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hw) fun v hv => cutoff_eq_cutoffProfile n hv)
      rw [hf, fderiv_comp_slowWeight_div_apply (contDiff_cutoffProfile.differentiable (by simp)) _ hw]
      simp only [cutoffDerivProfile, scaledPartialSlowWeight, ContinuousLinearMap.mul_apply', FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      field_simp
    rw [scaledJetNormSq_congr_of_eqOn k hz heq]
    exact (hCp _ _ _ _ (contDiffOn_comp_slowWeight_div isSmoothBoundedWithCompactDeriv_cutoffDerivProfile.1 _) (contDiffOn_scaledPartialSlowWeight i) z hz (hC3 n z hz) (hD i z hz)).trans
      (le_max_right _ _)

theorem cutoff_smul_mem_rapidEquivariantSubmodule [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (σ : W →L[ℝ] W) (f : ℂ → W) (hf : ContDiffOn ℝ ∞ f originComplement)
    (hσ : ∀ z ∈ originComplement, f z = σ (f (-z))) (n : ℕ) : (fun z => exhaustionCutoff n z • f z) ∈ rapidEquivariantSubmodule σ := by
  refine ⟨?_, ?_, fun z => ?_⟩
  · refine ((Fact.out : ScaledDerivBoundedCalculus) W W W).2.2.2.2.2.2.2.1 _ (2 * ((n : ℝ) + 1))
      ((contDiff_cutoff n).contDiffOn.smul hf) fun z _ hz => ?_
    simp [cutoff_eq_zero_of_le_slowWeight n hz.le]
  · simp [exhaustionCutoff]
  · by_cases hz : z = 0
    · simp [exhaustionCutoff, hz]
    · rw [map_smul, cutoff_neg, ← hσ z hz]

end SlowWeightCutoff
end MonopoleEquations
