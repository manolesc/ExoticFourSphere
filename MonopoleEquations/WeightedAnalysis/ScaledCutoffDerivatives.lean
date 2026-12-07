import MonopoleEquations.WeightedAnalysis.WeightedNormIntegrand
open scoped Topology ContDiff
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WeightedIntegrabilityImprovement
open WeightedPuncturedPlane

theorem scaledJetNormSq_bilinear_le [Fact ScaledJetCalculus] {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']
    (L : A →L[ℝ] A' →L[ℝ] A'') (k : ℕ) : ∃ K, 0 ≤ K ∧ ∀ (a : ℂ → A) (f : ℂ → A') (M : ℝ),
      ContDiffOn ℝ ∞ a originComplement → ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement, scaledJetNormSq k a z ≤ M →
        scaledJetNormSq k (fun w => L (a w) (f w)) z ≤ K * M * scaledJetNormSq k f z := by
  obtain ⟨C, hC⟩ := ((Fact.out : ScaledJetCalculus) A A' A'' k).2.2.2.1 L
  refine ⟨|C| * (k + 1), by positivity, fun a f M ha hf z hz hM => ?_⟩
  have h := hC a f ha hf z hz
  have hM0 : 0 ≤ M := (scaledJetNormSq_nonneg k a z).trans hM
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i a z * scaledJetNormSq (k - i) f z :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
  have hs : ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i a z * scaledJetNormSq (k - i) f z ≤ (k + 1) * (M * scaledJetNormSq k f z) := by
    calc ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i a z * scaledJetNormSq (k - i) f z
        ≤ ∑ _i ∈ Finset.range (k + 1), M * scaledJetNormSq k f z := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          exact mul_le_mul ((scaledJetNormSq_mono hik a z).trans hM) (scaledJetNormSq_mono (Nat.sub_le k i) f z)
            (scaledJetNormSq_nonneg _ _ _) hM0
      _ = (k + 1) * (M * scaledJetNormSq k f z) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  calc scaledJetNormSq k (fun w => L (a w) (f w)) z ≤ C * _ := h
    _ ≤ |C| * _ := mul_le_mul_of_nonneg_right (le_abs_self C) hS0
    _ ≤ |C| * ((k + 1) * (M * scaledJetNormSq k f z)) := mul_le_mul_of_nonneg_left hs (abs_nonneg C)
    _ = |C| * (k + 1) * M * scaledJetNormSq k f z := by ring

theorem contDiff_cutoff [Fact CutoffProperties] (n : ℕ) : ContDiff ℝ ∞ (exhaustionCutoff n) := ((Fact.out : CutoffProperties).1 n).1

def scaledCutoffPartial (n : ℕ) (i : Fin 2) (w : ℂ) : ℝ := slowWeight w * lengthScale w * fderiv ℝ (exhaustionCutoff n) w (coordDirection i)

theorem contDiffOn_scaledCutoffPartial [Fact ScaleFunctionsProperties] [Fact CutoffProperties] (n : ℕ) (i : Fin 2) : ContDiffOn ℝ ∞ (scaledCutoffPartial n i) originComplement :=
  (isWeight_slowWeight.contDiffOn.mul isWeight_lengthScale.contDiffOn).mul
    (((contDiff_cutoff n).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contDiffOn

variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W']

def scaledSymbolCutoffGradient (γ : Fin 2 → W →L[ℝ] W') (f : ℂ → W) (n : ℕ) : ℂ → W' :=
  (fun w => scaledCutoffPartial n 0 w • γ 0 (f w)) + (fun w => scaledCutoffPartial n 1 w • γ 1 (f w))

def cutoffCommutator (γ : Fin 2 → W →L[ℝ] W') (f : ℂ → W) (n : ℕ) : ℂ → W' := fun w => (slowWeight w)⁻¹ • scaledSymbolCutoffGradient γ f n w

theorem contDiffOn_scaledCutoffPartial_smul [Fact ScaleFunctionsProperties] [Fact CutoffProperties] (γ : Fin 2 → W →L[ℝ] W') {f : ℂ → W}
    (hf : ContDiffOn ℝ ∞ f originComplement) (n : ℕ) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun w => scaledCutoffPartial n i w • γ i (f w)) originComplement :=
  (contDiffOn_scaledCutoffPartial n i).smul (hf.continuousLinearMap_comp (γ i))

theorem contDiffOn_scaledSymbolCutoffGradient [Fact ScaleFunctionsProperties] [Fact CutoffProperties] (γ : Fin 2 → W →L[ℝ] W') {f : ℂ → W}
    (hf : ContDiffOn ℝ ∞ f originComplement) (n : ℕ) : ContDiffOn ℝ ∞ (scaledSymbolCutoffGradient γ f n) originComplement :=
  (contDiffOn_scaledCutoffPartial_smul γ hf n 0).add (contDiffOn_scaledCutoffPartial_smul γ hf n 1)

theorem contDiffOn_cutoffCommutator [Fact ScaleFunctionsProperties] [Fact CutoffProperties] (γ : Fin 2 → W →L[ℝ] W') {f : ℂ → W}
    (hf : ContDiffOn ℝ ∞ f originComplement) (n : ℕ) : ContDiffOn ℝ ∞ (cutoffCommutator γ f n) originComplement :=
  (isWeight_slowWeight.contDiffOn.inv fun z _ => (slowWeight_pos z).ne').smul (contDiffOn_scaledSymbolCutoffGradient γ hf n)

theorem scaledJetNormSq_scaledCutoffPartial_smul_le [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact CutoffProperties] (γ : Fin 2 → W →L[ℝ] W') (k : ℕ) (i : Fin 2) :
    ∃ K, 0 ≤ K ∧ ∀ n (f : ℂ → W), ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement,
      scaledJetNormSq k (fun w => scaledCutoffPartial n i w • γ i (f w)) z ≤ K * scaledJetNormSq k f z := by
  obtain ⟨Mc, hMc⟩ := (Fact.out : CutoffProperties).2.1 k
  obtain ⟨K, hK0, hK⟩ := scaledJetNormSq_bilinear_le ((1 : ℝ →L[ℝ] ℝ).smulRight (γ i)) k
  refine ⟨K * max Mc 0, mul_nonneg hK0 (le_max_right _ _), fun n f hf z hz => ?_⟩
  have h := hK (scaledCutoffPartial n i) f (max Mc 0) (contDiffOn_scaledCutoffPartial n i) hf z hz ((hMc n z hz).2 i |>.trans (le_max_left _ _))
  have he : (fun w => ((1 : ℝ →L[ℝ] ℝ).smulRight (γ i)) (scaledCutoffPartial n i w) (f w)) =
      fun w => scaledCutoffPartial n i w • γ i (f w) := by
    funext w; simp
  rw [he] at h; exact h

theorem scaledJetNormSq_cutoff_smul_le [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact CutoffProperties] (k : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ n (g : ℂ → W'), ContDiffOn ℝ ∞ g originComplement → ∀ z ∈ originComplement,
      scaledJetNormSq k (fun w => exhaustionCutoff n w • g w) z ≤ K * scaledJetNormSq k g z := by
  obtain ⟨Mc, hMc⟩ := (Fact.out : CutoffProperties).2.1 k
  obtain ⟨K, hK0, hK⟩ := scaledJetNormSq_bilinear_le (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W' →L[ℝ] W') k
  refine ⟨K * max Mc 0, mul_nonneg hK0 (le_max_right _ _), fun n g hg z hz => ?_⟩
  have h := hK (exhaustionCutoff n) g (max Mc 0) (contDiff_cutoff n).contDiffOn hg z hz ((hMc n z hz).1.trans (le_max_left _ _))
  simpa using h

end WeightedIntegrabilityImprovement
end MonopoleEquations
