import MonopoleEquations.WeightedAnalysis.CutoffCommutatorBound
open scoped Topology ContDiff
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WeightedIntegrabilityImprovement
open WeightedPuncturedPlane

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem integrable_weightedNormIntegrand_of_isRapidlyDecaying [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : ℂ → A}
    (hg : IsRapidlyDecaying g) (p : ℝ) (k : ℕ) : Integrable (weightedNormIntegrand p k g) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.1 (-p - 2) g (hg _) |>.2.2.2.2 p k (by linarith)

theorem weightedNormSq_nonneg [Fact ScaleFunctionsProperties] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (p : ℝ) (k : ℕ)
    (f : ℂ → A) : 0 ≤ weightedNormSq p k f := integral_nonneg fun z => weightedNormIntegrand_nonneg p k f z

theorem weightedNormIntegrand_cutoff_smul_eventually_eq [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact CutoffProperties] (f : ℂ → W) (p : ℝ) (k : ℕ) {z : ℂ} (hz : z ∈ originComplement) :
    ∀ᶠ n : ℕ in atTop, weightedNormIntegrand p k (fun w => exhaustionCutoff n w • f w) z = weightedNormIntegrand p k f z := by
  refine eventually_atTop.2 ⟨⌈slowWeight z⌉₊, fun n hn => ?_⟩
  have hlt : slowWeight z < n + 1 := by
    have := (Nat.le_ceil (slowWeight z)).trans (Nat.cast_le.2 hn); linarith
  have hU : IsOpen (originComplement ∩ slowWeight ⁻¹' Iio ((n : ℝ) + 1)) :=
    isWeight_slowWeight.contDiffOn.continuousOn.isOpen_inter_preimage isOpen_puncturedPlane isOpen_Iio
  have hev : (fun w => exhaustionCutoff n w • f w) =ᶠ[𝓝 z] f := by
    refine eventuallyEq_of_mem (hU.mem_nhds ⟨hz, hlt⟩) fun w hw => ?_
    have h1 := ((Fact.out : CutoffProperties).1 n).2.2.2 w |>.2.2.2.1 hw.1 (le_of_lt hw.2)
    simp [h1]
  unfold weightedNormIntegrand
  rw [((Fact.out : ScaledJetCalculus) W W W k).2.1 _ _ z hev]

theorem integrable_weightedNormIntegrand_succ_of_sub_one [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact CutoffProperties] [Fact WeightedEllipticEstimate]
    {σ : W →L[ℝ] W} {γ : Fin 2 → W →L[ℝ] W'} {B : ℂ → W →L[ℝ] W'} (hC : IsOrthonormalAnticommuting γ) (hB : IsScaledDerivBounded 0 B)
    (hCo : IsGloballyCoercive σ γ B) {f : ℂ → W} (hf : ContDiffOn ℝ ∞ f originComplement) (heq : ∀ z ∈ originComplement, f z = σ (f (-z)))
    (hg : IsRapidlyDecaying (firstOrderOperator γ B f)) (p : ℝ) (k : ℕ) (hi : Integrable (weightedNormIntegrand (p - 1) k f)) :
    Integrable (weightedNormIntegrand p (k + 1) f) := by
  obtain ⟨CE, hCE⟩ := ((Fact.out : WeightedEllipticEstimate) W W' σ γ B hC hB p k).2 hCo
  obtain ⟨Ka, hKa0, hKa⟩ := scaledJetNormSq_cutoff_smul_le (W' := W') k
  obtain ⟨Ke, hKe0, hKe⟩ := scaledJetNormSq_cutoffCommutator_le γ k
  have hsec : ∀ n : ℕ, (fun z => exhaustionCutoff n z • f z) ∈ rapidEquivariantSubmodule σ := ((Fact.out : CutoffProperties).2.2 W σ f hf heq).1
  have hgsm : ContDiffOn ℝ ∞ (firstOrderOperator γ B f) originComplement := (hg 0).contDiffOn
  have hgi := integrable_weightedNormIntegrand_of_isRapidlyDecaying hg p k
  have hf0 : Integrable (weightedNormIntegrand (p - 1) 0 f) := integrable_weightedNormIntegrand_of_le le_rfl (Nat.zero_le k) hf hi
  set M := |CE| * (2 * Ka * weightedNormSq p k (firstOrderOperator γ B f) + 2 * Ke * weightedNormSq (p - 1) k f + weightedNormSq (p - 1) 0 f) with hMdef
  have hL : ∀ n : ℕ, weightedNormSq p k (firstOrderOperator γ B fun z => exhaustionCutoff n z • f z) ≤
      2 * Ka * weightedNormSq p k (firstOrderOperator γ B f) + 2 * Ke * weightedNormSq (p - 1) k f := by
    intro n
    unfold weightedNormSq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hgi.const_mul _) (hi.const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => weightedNormIntegrand_nonneg _ _ _ z)
      ((hgi.const_mul _).add (hi.const_mul _)) ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz
    have hev : firstOrderOperator γ B (fun w => exhaustionCutoff n w • f w) =ᶠ[𝓝 z]
        (fun w => exhaustionCutoff n w • firstOrderOperator γ B f w) + cutoffCommutator γ f n := by
      refine eventuallyEq_of_mem (isOpen_puncturedPlane.mem_nhds hz) fun w hw => ?_
      rw [firstOrderOperator_cutoff_smul γ B hf n hw]; rfl
    have hJ : scaledJetNormSq k (firstOrderOperator γ B fun w => exhaustionCutoff n w • f w) z ≤
        2 * Ka * scaledJetNormSq k (firstOrderOperator γ B f) z + 2 * Ke * ((slowWeight z)⁻¹ ^ 2 * scaledJetNormSq k f z) := by
      rw [((Fact.out : ScaledJetCalculus) W' W' W' k).2.1 _ _ z hev]
      have h1 : scaledJetNormSq k ((fun w => exhaustionCutoff n w • firstOrderOperator γ B f w) + cutoffCommutator γ f n) z ≤
          2 * scaledJetNormSq k (fun w => exhaustionCutoff n w • firstOrderOperator γ B f w) z + 2 * scaledJetNormSq k (cutoffCommutator γ f n) z :=
        scaledJetNormSq_add_le ((contDiff_cutoff n).contDiffOn.smul hgsm) (contDiffOn_cutoffCommutator γ hf n) k hz
      have h2 := hKa n _ hgsm z hz
      have h3 := hKe n f hf z hz
      nlinarith
    have hrw : slowWeight z ^ (2 * (p - 1)) = slowWeight z ^ (2 * p) * (slowWeight z)⁻¹ ^ 2 := by
      rw [show 2 * (p - 1) = 2 * p + (-2 : ℝ) by ring, Real.rpow_add (slowWeight_pos z),
        Real.rpow_neg (slowWeight_pos z).le, Real.rpow_two, inv_pow]
    have hpow : 0 ≤ slowWeight z ^ (2 * p) := Real.rpow_nonneg (slowWeight_pos z).le _
    unfold weightedNormIntegrand
    rw [hrw]
    calc slowWeight z ^ (2 * p) * scaledJetNormSq k (firstOrderOperator γ B fun w => exhaustionCutoff n w • f w) z / lengthScale z ^ 2
        ≤ slowWeight z ^ (2 * p) * (2 * Ka * scaledJetNormSq k (firstOrderOperator γ B f) z + 2 * Ke * ((slowWeight z)⁻¹ ^ 2 * scaledJetNormSq k f z)) /
          lengthScale z ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hpow) (sq_nonneg _)
      _ = _ := by ring
  have hlow : ∀ n : ℕ, weightedNormSq (p - 1) 0 (fun z => exhaustionCutoff n z • f z) ≤ weightedNormSq (p - 1) 0 f := by
    intro n
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => weightedNormIntegrand_nonneg _ _ _ z) hf0 ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz
    have hc := ((Fact.out : CutoffProperties).1 n).2.2.2 z
    have hsm : ContDiffOn ℝ ∞ (fun w => exhaustionCutoff n w • f w) originComplement := (contDiff_cutoff n).contDiffOn.smul hf
    unfold weightedNormIntegrand
    rw [(((Fact.out : ScaledJetCalculus) W W W 0).1 _ hsm).2 z |>.2.2, (((Fact.out : ScaledJetCalculus) W W W 0).1 f hf).2 z |>.2.2]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (slowWeight_pos z).le _))
      (sq_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1]
    exact pow_le_pow_left₀ (mul_nonneg hc.1 (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) hc.2.1) 2
  have hbd : ∀ n : ℕ, ∫ z, weightedNormIntegrand p (k + 1) (fun w => exhaustionCutoff n w • f w) z ≤ M := by
    intro n
    have h := hCE _ (hsec n)
    have ha := weightedNormSq_nonneg p k (firstOrderOperator γ B fun z => exhaustionCutoff n z • f z)
    have hb := weightedNormSq_nonneg (p - 1) 0 (fun z => exhaustionCutoff n z • f z)
    calc weightedNormSq p (k + 1) (fun z => exhaustionCutoff n z • f z)
        ≤ CE * (weightedNormSq p k (firstOrderOperator γ B fun z => exhaustionCutoff n z • f z) + weightedNormSq (p - 1) 0 fun z => exhaustionCutoff n z • f z) := h
      _ ≤ |CE| * (weightedNormSq p k (firstOrderOperator γ B fun z => exhaustionCutoff n z • f z) + weightedNormSq (p - 1) 0 fun z => exhaustionCutoff n z • f z) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ M := mul_le_mul_of_nonneg_left (by linarith [hL n, hlow n]) (abs_nonneg _)
  exact integrable_of_eventually_eq_of_integral_le (fun n => integrable_weightedNormIntegrand_of_isRapidlyDecaying (hsec n).1 p (k + 1)) (fun n z => weightedNormIntegrand_nonneg _ _ _ z) hbd
    (ae_mem_puncturedPlane.mono fun z hz => weightedNormIntegrand_cutoff_smul_eventually_eq f p (k + 1) hz)

end WeightedIntegrabilityImprovement
end MonopoleEquations
