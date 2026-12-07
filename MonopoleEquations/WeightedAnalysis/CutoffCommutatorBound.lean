import MonopoleEquations.WeightedAnalysis.ScaledCutoffDerivatives
open scoped Topology ContDiff
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WeightedIntegrabilityImprovement
open WeightedPuncturedPlane

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem scaledJetNormSq_cutoffCommutator_le [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact CutoffProperties] (γ : Fin 2 → W →L[ℝ] W') (k : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ n (f : ℂ → W), ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement,
      scaledJetNormSq k (cutoffCommutator γ f n) z ≤ K * (slowWeight z)⁻¹ ^ 2 * scaledJetNormSq k f z := by
  have hinv : IsWeight (fun z => (slowWeight z)⁻¹) := (Fact.out : WeightClassProperties).2.2.2.1 slowWeight isWeight_slowWeight
  obtain ⟨C1, hC1⟩ := ((Fact.out : ScaledJetCalculus) W' W' W' k).2.2.2.2.2.2 _ hinv
  obtain ⟨K0, hK00, hK0⟩ := scaledJetNormSq_scaledCutoffPartial_smul_le γ k 0
  obtain ⟨K1, hK10, hK1⟩ := scaledJetNormSq_scaledCutoffPartial_smul_le γ k 1
  refine ⟨max C1 0 * (2 * K0 + 2 * K1), mul_nonneg (le_max_right _ _) (by positivity),
    fun n f hf z hz => ?_⟩
  have h1 := (hC1 (scaledSymbolCutoffGradient γ f n) (contDiffOn_scaledSymbolCutoffGradient γ hf n) z hz).1
  have h2 := scaledJetNormSq_add_le (contDiffOn_scaledCutoffPartial_smul γ hf n 0) (contDiffOn_scaledCutoffPartial_smul γ hf n 1) k hz
  have h3 := hK0 n f hf z hz
  have h4 := hK1 n f hf z hz
  have hm : 0 ≤ (slowWeight z)⁻¹ ^ 2 := sq_nonneg _
  have hj : 0 ≤ scaledJetNormSq k (scaledSymbolCutoffGradient γ f n) z := scaledJetNormSq_nonneg _ _ _
  have hf0 : 0 ≤ scaledJetNormSq k f z := scaledJetNormSq_nonneg _ _ _
  have hhb : scaledJetNormSq k (scaledSymbolCutoffGradient γ f n) z ≤ (2 * K0 + 2 * K1) * scaledJetNormSq k f z := by
    unfold scaledSymbolCutoffGradient; nlinarith
  calc scaledJetNormSq k (cutoffCommutator γ f n) z ≤ C1 * (slowWeight z)⁻¹ ^ 2 * scaledJetNormSq k (scaledSymbolCutoffGradient γ f n) z := h1
    _ ≤ max C1 0 * (slowWeight z)⁻¹ ^ 2 * scaledJetNormSq k (scaledSymbolCutoffGradient γ f n) z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hm) hj
    _ ≤ max C1 0 * (slowWeight z)⁻¹ ^ 2 * ((2 * K0 + 2 * K1) * scaledJetNormSq k f z) :=
        mul_le_mul_of_nonneg_left hhb (mul_nonneg (le_max_right _ _) hm)
    _ = _ := by ring

theorem firstOrderOperator_cutoff_smul [Fact ScaleFunctionsProperties] [Fact CutoffProperties] (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') {f : ℂ → W}
    (hf : ContDiffOn ℝ ∞ f originComplement) (n : ℕ) {z : ℂ} (hz : z ∈ originComplement) :
    firstOrderOperator γ B (fun w => exhaustionCutoff n w • f w) z = exhaustionCutoff n z • firstOrderOperator γ B f z + cutoffCommutator γ f n z := by
  have hfd : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)
  have hcd : DifferentiableAt ℝ (exhaustionCutoff n) z := (contDiff_cutoff n).differentiable (by simp) z
  have hr : slowWeight z ≠ 0 := (slowWeight_pos z).ne'
  have key : ∀ d : ℝ, (slowWeight z)⁻¹ * (slowWeight z * lengthScale z * d) = lengthScale z * d := fun d => by field_simp
  unfold firstOrderOperator cutoffCommutator scaledSymbolCutoffGradient scaledCutoffPartial
  rw [show (fun w => exhaustionCutoff n w • f w) = exhaustionCutoff n • f from rfl, fderiv_smul hcd hfd]
  simp only [Pi.smul_apply', Fin.sum_univ_two, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, Pi.add_apply, smul_add, smul_smul, key]
  module

end WeightedIntegrabilityImprovement
end MonopoleEquations
