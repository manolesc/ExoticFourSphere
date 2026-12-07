import MonopoleEquations.WeightedAnalysis.WeightedMollify
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane
namespace WeightedMollification

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {σ : W →L[ℝ] W}
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] {σ' : W' →L[ℝ] W'}

theorem tendsto_levelNorm_zero_sub_of_isWeightedMollifier [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetCalculus] [Fact CutoffProperties] [Fact FlatConvolutionProperties]
    {s : InnerProductScale (rapidEquivariantSubmodule σ)} (hs : IsStandardScale s) {ε η : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hη : ∀ n, 0 < η n)
    (h1 : ∀ n, ∀ z ∈ tsupport (exhaustionCutoff n), η n ≤ lengthScale z) (h2 : ∀ n, (ε n / η n) ^ 2 * weightedNormSq 0 0 (exhaustionCutoff n) ≤ 1 / (n + 1))
    {J : ℕ → rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ} (hJ : ∀ n, IsWeightedMollifier (J n) (exhaustionCutoff n) (exhaustionCutoff n) (ε n)) (u : rapidEquivariantSubmodule σ) :
    Tendsto (fun n => s.levelNorm 0 (J n u - u)) atTop (𝓝 0) := by
  obtain ⟨C, h0, hC⟩ := scaledJetNormSq_cutoff_smul_le W 1
  obtain ⟨D, hD⟩ := (u.2.1 0).scaledJetNormSq_le 1
  set M := √(C * |D|)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hd : ∀ n w, ‖fderiv ℝ (fun w => exhaustionCutoff n w • u.1 w) w‖ ≤ M / η n := fun n w => by
    have hg := isSmoothSupportedIn_smul (isSmoothSupportedIn_tsupport_cutoff n) (tsupport_cutoff_subset_puncturedPlane n) (contDiffOn_val u)
    by_cases hw : w ∈ tsupport (exhaustionCutoff n)
    · have hz := tsupport_cutoff_subset_puncturedPlane n hw
      have h3 := hC n _ (contDiffOn_val u) w hz
      have h4 := hD w hz
      rw [mul_zero, Real.rpow_zero, mul_one] at h4
      have h5 : (lengthScale w * ‖fderiv ℝ (fun w => exhaustionCutoff n w • u.1 w) w‖) ^ 2 ≤ C * |D| := by
        refine le_trans ?_ (h3.trans (mul_le_mul_of_nonneg_left (h4.trans (le_abs_self D)) h0))
        simp only [scaledJetNormSq, Finset.sum_range_succ, pow_one, norm_iteratedFDeriv_one]
        exact le_add_of_nonneg_left (by positivity)
      rw [le_div_iff₀ (hη n)]
      have h6 := Real.le_sqrt_of_sq_le h5
      have := mul_le_mul_of_nonneg_right (h1 n w hw) (norm_nonneg (fderiv ℝ (fun w => exhaustionCutoff n w • u.1 w) w))
      linarith
    · rw [image_eq_zero_of_notMem_tsupport fun h => hw (hg.2.2 (tsupport_fderiv_subset ℝ h)), norm_zero]
      exact div_nonneg hM (hη n).le
  have hr : ∀ n, IsRapidlyDecaying fun z => u.1 z - exhaustionCutoff n z • u.1 z := fun n =>
    (u - ⟨_, ((Fact.out : CutoffProperties).2.2 W σ u.1 (contDiffOn_val u) fun z _ => u.2.2.2 z).1 n⟩).2.1
  have hb : ∀ n, weightedNormSq 0 0 (J n u - u).1 ≤ 2 * M ^ 2 * (1 / (n + 1)) + 8 * weightedNormSq 0 0 fun z => u.1 z - exhaustionCutoff n z • u.1 z :=
    fun n => by
    have hg := isSmoothSupportedIn_smul (isSmoothSupportedIn_tsupport_cutoff n) (tsupport_cutoff_subset_puncturedPlane n) (contDiffOn_val u)
    have h3 := (((Fact.out : FlatConvolutionProperties) W _ (hε n) _).1 _ hg).2.2.2.1 _ (hd n)
    have h4 := weightedNormSq_le_add_of_scaledJetNormSq_le (f := (J n u - u).1) (isRapidlyDecaying_of_isSmoothSupportedIn (isSmoothSupportedIn_tsupport_cutoff n) (tsupport_cutoff_subset_puncturedPlane n)) (hr n) 0 (k := 0)
      (C := 2 * (ε n * (M / η n)) ^ 2) (C' := 8) fun z _ => by
        obtain ⟨c0, c1, -⟩ := ((Fact.out : CutoffProperties).1 n).2.2.2 z
        have e : (J n u - u).1 z = exhaustionCutoff n z • (mollify (ε n) (fun w => exhaustionCutoff n w • u.1 w) z - exhaustionCutoff n z • u.1 z) -
            (1 + exhaustionCutoff n z) • (u.1 z - exhaustionCutoff n z • u.1 z) := by
          rw [Submodule.coe_sub, Pi.sub_apply, hJ, weightedMollify]; module
        rw [scaledJetNormSq_zero, scaledJetNormSq_zero, scaledJetNormSq_zero, e, Real.norm_of_nonneg c0]
        have h5 := norm_sub_le (exhaustionCutoff n z • (mollify (ε n) (fun w => exhaustionCutoff n w • u.1 w) z - exhaustionCutoff n z • u.1 z))
          ((1 + exhaustionCutoff n z) • (u.1 z - exhaustionCutoff n z • u.1 z))
        rw [norm_smul, norm_smul, Real.norm_of_nonneg c0, Real.norm_of_nonneg (by linarith)] at h5
        have h6 := mul_le_mul_of_nonneg_left (h3 z) c0
        have h7 := mul_le_mul_of_nonneg_right (show 1 + exhaustionCutoff n z ≤ 2 by linarith)
          (norm_nonneg (u.1 z - exhaustionCutoff n z • u.1 z))
        refine (pow_le_pow_left₀ (norm_nonneg _) (h5.trans (add_le_add h6 h7)) 2).trans ?_
        nlinarith [sq_nonneg (exhaustionCutoff n z * (ε n * (M / η n)) - 2 * ‖u.1 z - exhaustionCutoff n z • u.1 z‖)]
    have h5 := mul_le_mul_of_nonneg_left (h2 n) (show 0 ≤ 2 * M ^ 2 by positivity)
    refine h4.trans (add_le_add (le_trans (le_of_eq ?_) h5) le_rfl)
    ring
  have ht := ((Fact.out : CutoffProperties).2.2 W σ u.1 (contDiffOn_val u) fun z _ => u.2.2.2 z).2 0 0 (integrable_weightedNormIntegrand u.2.1 0 0)
  have ht2 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * M ^ 2)).add (ht.const_mul 8)
  simp only [mul_zero, add_zero] at ht2
  have ht3 := (squeeze_zero (fun n => weightedNormSq_nonneg 0 0 (J n u - u).1) hb ht2).sqrt
  rw [Real.sqrt_zero] at ht3
  refine ht3.congr fun n => ?_
  simp only [InnerProductScale.levelNorm, hs.inner_zero_eq_integral, weightedNormSq, weightedNormIntegrand_zero_zero, real_inner_self_eq_norm_sq]

def cutoffDerivTerm (γ : Fin 2 → W →L[ℝ] W') (n : ℕ) (g : ℂ → W) (w : ℂ) : W' := ∑ i, fderiv ℝ (exhaustionCutoff n) w (coordDirection i) • γ i (g w)
theorem isWeight_slowWeight_mul_lengthScale [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] : IsWeight fun z => slowWeight z * lengthScale z :=
  (Fact.out : WeightClassProperties).2.1 _ _ (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.1 (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.1
omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem isSmoothSupportedIn_cutoffDerivTerm [Fact CutoffProperties] (γ : Fin 2 → W →L[ℝ] W') (n : ℕ) {g : ℂ → W} (hg : ContDiffOn ℝ ∞ g originComplement) :
    IsSmoothSupportedIn (tsupport (exhaustionCutoff n)) (cutoffDerivTerm γ n g) := by
  have := fun i => isSmoothSupportedIn_smul (isSmoothSupportedIn_fderiv (isSmoothSupportedIn_tsupport_cutoff n) (coordDirection i)) (tsupport_cutoff_subset_puncturedPlane n) ((γ i).contDiff.comp_contDiffOn hg)
  convert isSmoothSupportedIn_add (this 0) (this 1) using 1
  funext w; simp [cutoffDerivTerm]
omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem weightedNormSq_smul_cutoffDerivTerm_le [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetCalculus] [Fact CutoffProperties] [Fact WeightClassProperties] (γ : Fin 2 → W →L[ℝ] W')
    (p : ℝ) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) (g : ℂ → W), IsRapidlyDecaying g →
      weightedNormSq p k (fun w => (slowWeight w * lengthScale w) • cutoffDerivTerm γ n g w) ≤ C * weightedNormSq p k g := by
  obtain ⟨C, h0, hC⟩ := exists_scaledJetNormSq_smul_le W' k
  obtain ⟨D, hD⟩ := (Fact.out : CutoffProperties).2.1 k
  refine ⟨2 * (C * (|D| * ‖γ 0‖ ^ 2)) + 2 * (C * (|D| * ‖γ 1‖ ^ 2)), by positivity,
    fun n g hg => weightedNormSq_le_of_scaledJetNormSq_le hg p fun z hz => ?_⟩
  have s1 : ∀ i, ContDiffOn ℝ ∞ (fun w => slowWeight w * lengthScale w * fderiv ℝ (exhaustionCutoff n) w (coordDirection i)) originComplement := fun i =>
    isWeight_slowWeight_mul_lengthScale.contDiffOn.mul (isSmoothSupportedIn_fderiv (isSmoothSupportedIn_tsupport_cutoff n) (coordDirection i)).1.contDiffOn
  have s2 : ∀ i, ContDiffOn ℝ ∞ (fun w => γ i (g w)) originComplement := fun i => (γ i).contDiff.comp_contDiffOn (hg 0).contDiffOn
  have h1 : ∀ i, scaledJetNormSq k (fun w => (slowWeight w * lengthScale w * fderiv ℝ (exhaustionCutoff n) w (coordDirection i)) • γ i (g w)) z ≤
      C * (|D| * ‖γ i‖ ^ 2) * scaledJetNormSq k g z := fun i => by
    refine (hC _ _ (s1 i) (s2 i) z hz).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (((hD n z hz).2 i).trans (le_abs_self D))
      (((Fact.out : ScaledJetCalculus) W W' W k).2.2.2.2.1 (γ i) g (hg 0).contDiffOn z hz) (scaledJetNormSq_nonneg _ _ _) (abs_nonneg D)) h0
  have h2 := scaledJetNormSq_add_le ((s1 0).smul (s2 0)) ((s1 1).smul (s2 1)) k hz
  have e : (fun w => (slowWeight w * lengthScale w) • cutoffDerivTerm γ n g w) =
      (fun w => (slowWeight w * lengthScale w * fderiv ℝ (exhaustionCutoff n) w (coordDirection 0)) • γ 0 (g w)) +
      fun w => (slowWeight w * lengthScale w * fderiv ℝ (exhaustionCutoff n) w (coordDirection 1)) • γ 1 (g w) := by
    funext w; simp [cutoffDerivTerm, smul_smul]
  rw [e]
  have h3 := h1 0
  have h4 := h1 1
  refine h2.trans ((add_le_add (mul_le_mul_of_nonneg_left h3 zero_le_two)
    (mul_le_mul_of_nonneg_left h4 zero_le_two)).trans (le_of_eq (by ring)))
end WeightedMollification
end MonopoleEquations
