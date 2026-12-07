import MonopoleEquations.ControlledCharts.ExpChartDomains
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ExpChartDerivBounds
open MonopoleEquations.BubbleGluing

section
variable {K : Set ℂ} {β₀ δ : ℝ}

theorem comp_scaledExpChart_eq_add_sub {A : Type} [NormedAddCommGroup A] (Ψ : ComplexTwoSpace → A) (i : ExpChartParams K β₀ δ) (ξ : RealFourSpace) :
    (Ψ ∘ scaledExpChart i.1.1 i.1.2.1 i.1.2.2 ∘ realFourSpaceToComplexPair) ξ = Ψ (limitChartOnDivisor i ξ) + (Ψ (expChart i (scaleFactor i • ξ)) - Ψ (expChartOnDivisor i (scaleFactor i • ξ))) := by
  have hc : scaleFactor i ≠ 0 := by linarith [one_le_scaleFactor i]
  have h1 : scaleFactor i * (i.1.2.1 / scaleFactor i) = i.1.2.1 := by field_simp
  have h2 : scaleFactor i * (i.1.2.2 / scaleFactor i) = i.1.2.2 := by field_simp
  have h1' : i.1.2.1 / scaleFactor i * scaleFactor i = i.1.2.1 := by field_simp
  have h2' : i.1.2.2 / scaleFactor i * scaleFactor i = i.1.2.2 := by field_simp
  have e1 : expChartOnDivisor i (scaleFactor i • ξ) = limitChartOnDivisor i ξ := by
    simp only [expChartOnDivisor, limitChartOnDivisor, map_smul, smul_smul, h1, h2, h1', h2']
  have e2 : expChart i (scaleFactor i • ξ) = scaledExpChart i.1.1 i.1.2.1 i.1.2.2 (realFourSpaceToComplexPair ξ) := by
    simp only [expChart, scaledExpChart, scaledFstCLM, map_smul, ContinuousLinearMap.smul_apply, smul_smul, h1, h2, h1', h2', complexFstCLM_apply,
      complexSndCLM_apply]
    simp only [Complex.real_smul]
  rw [e1, e2]; simp

variable [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsSpecialFunctions]

theorem hasUniformDerivBounds_add_smul_complexSndCLM (hK : IsCompact K) (k : ℕ) (T : ExpChartParams K β₀ δ → Set RealFourSpace) (r : ExpChartParams K β₀ δ → ℝ) (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) (hT : ∀ i, ∀ x ∈ T i, r i * ‖x‖ ≤ 2 * i.1.2.2) :
    HasUniformDerivBounds k T 1 (fun i x => i.1.1.2 + r i • complexSndCLM x) := by
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  refine hasUniformDerivBounds_const_add_clm k T 1 (fun i => i.1.1.2) (fun i => r i • complexSndCLM) ⟨‖complexSndCLM‖ + M + 2, fun i => ⟨?_, fun x hx => ?_⟩⟩
    (fun _ => zero_le_one)
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ i.2.1)
    rw [norm_smul, Real.norm_of_nonneg (hr0 i)]
    simp only [Pi.one_apply, mul_one]
    nlinarith [norm_nonneg complexSndCLM, hr1 i, hr0 i]
  · have h1 := norm_smul_complexSndCLM_le i (r i) (hr0 i) (hT i x hx)
    have h2 := hM _ i.2.1
    rw [ContinuousLinearMap.smul_apply]
    simp only [Pi.one_apply, mul_one]
    have h3 := norm_add_le i.1.1.2 (r i • complexSndCLM x)
    nlinarith [norm_nonneg complexSndCLM, i.2.2.2.2.2.1]

theorem hasUniformDerivBounds_coeff_mul_exp (k : ℕ) : HasUniformDerivBounds k chartDomain normMulExp (fun (i : ExpChartParams K β₀ δ) x => i.1.1.1 * Complex.exp (scaledFstCLM i x)) := by
  have hd : HasUniformDerivBounds k chartDomain (fun _ => 1 + 0) (fun (i : ExpChartParams K β₀ δ) => fderiv ℝ (scaledFstCLM i)) := by
    refine hasUniformDerivBounds_congr (g := fun i _ => scaledFstCLM i) (hasUniformDerivBounds_const k chartDomain _ (fun i => scaledFstCLM i) ⟨‖complexFstCLM‖, fun i => ?_⟩
      (fun _ => by norm_num)) (fun i x _ => Filter.Eventually.of_forall fun y => (scaledFstCLM i).fderiv)
    have hc := one_le_scaleFactor i
    have ha := i.2.2.1
    simp only [scaledFstCLM, add_zero, mul_one]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg ha (by linarith))]
    have : i.1.2.1 / scaleFactor i ≤ 1 := by rw [div_le_one (by linarith)]; unfold scaleFactor; linarith
    nlinarith [norm_nonneg complexFstCLM]
  have e1 := hasUniformDerivBounds_cexp k chartDomain (fun _ => 0) (fun i => 2 * i.1.2.1) (fun i => scaledFstCLM i) (fun _ => le_rfl)
    (fun i x _ => Filter.Eventually.of_forall fun y => (scaledFstCLM i).contDiff.contDiffAt) hd (fun i x hx => re_scaledFstCLM_le_of_mem_chartDomain i hx)
  have e2 := hasUniformDerivBounds_const k chartDomain (fun i : ExpChartParams K β₀ δ => ‖i.1.1.1‖) (fun i => i.1.1.1) ⟨1, fun i => by simp⟩
    (fun _ => norm_nonneg _)
  have e3 := hasUniformDerivBounds_bilinear (ContinuousLinearMap.mul ℝ ℂ) e2 e1
  exact hasUniformDerivBounds_congr (hasUniformDerivBounds_mono e3 le_rfl (fun _ => subset_rfl) ⟨1, zero_le_one, fun i _ => by simp [normMulExp]⟩)
    (fun i x _ => Filter.Eventually.of_forall fun y => by simp)

theorem param_div_scaleFactor_le_one (i : ExpChartParams K β₀ δ) : i.1.2.2 / scaleFactor i ≤ 1 := by
  rw [div_le_one (by linarith [one_le_scaleFactor i])]; linarith [i.2.2.2.2.2.1, one_le_scaleFactor i]

theorem hasUniformDerivBounds_expChart (hK : IsCompact K) (hδ : δ ≤ 1) (k : ℕ) : HasUniformDerivBounds k chartDomain 1 (expChart (K := K) (β₀ := β₀) (δ := δ)) := by
  have := hasUniformDerivBounds_prodMk (hasUniformDerivBounds_mono (hasUniformDerivBounds_coeff_mul_exp k) le_rfl (fun _ => subset_rfl)
      ⟨1, zero_le_one, fun i _ => by simp only [Pi.one_apply, mul_one]; exact (normMulExp_le i).trans hδ⟩)
    (hasUniformDerivBounds_add_smul_complexSndCLM (β₀ := β₀) (δ := δ) hK k chartDomain (fun i => i.1.2.2 / scaleFactor i) (fun i => div_nonneg i.2.2.2.1 (by linarith [one_le_scaleFactor i])) param_div_scaleFactor_le_one
      (fun i x hx => div_scaleFactor_mul_norm_le_of_mem_chartDomain i hx))
  exact this

theorem hasUniformDerivBounds_expChartOnDivisor (hK : IsCompact K) (k : ℕ) : HasUniformDerivBounds k chartDomain 1 (expChartOnDivisor (K := K) (β₀ := β₀) (δ := δ)) := by
  have := hasUniformDerivBounds_prodMk (hasUniformDerivBounds_const (ι := ExpChartParams K β₀ δ) k chartDomain 1 (fun _ => (0 : ℂ)) ⟨0, fun _ => by simp⟩ (fun _ => zero_le_one))
    (hasUniformDerivBounds_add_smul_complexSndCLM (β₀ := β₀) (δ := δ) hK k chartDomain (fun i => i.1.2.2 / scaleFactor i) (fun i => div_nonneg i.2.2.2.1 (by linarith [one_le_scaleFactor i])) param_div_scaleFactor_le_one
      (fun i x hx => div_scaleFactor_mul_norm_le_of_mem_chartDomain i hx))
  exact this

theorem hasUniformDerivBounds_expChart_sub_expChartOnDivisor (k : ℕ) : HasUniformDerivBounds k chartDomain normMulExp (fun (i : ExpChartParams K β₀ δ) x => expChart i x - expChartOnDivisor i x) :=
  hasUniformDerivBounds_congr (hasUniformDerivBounds_prodMk (hasUniformDerivBounds_coeff_mul_exp k) (hasUniformDerivBounds_const k chartDomain normMulExp (fun _ => (0 : ℂ)) ⟨0, fun _ => by simp⟩ normMulExp_nonneg))
    (fun i x _ => Filter.Eventually.of_forall fun y => by simp [expChart, expChartOnDivisor])

theorem hasUniformDerivBounds_limitChartOnDivisor (hK : IsCompact K) (k : ℕ) : HasUniformDerivBounds k limitChartDomain 1 (limitChartOnDivisor (K := K) (β₀ := β₀) (δ := δ)) := by
  have := hasUniformDerivBounds_prodMk (hasUniformDerivBounds_const (ι := ExpChartParams K β₀ δ) k limitChartDomain 1 (fun _ => (0 : ℂ)) ⟨0, fun _ => by simp⟩ (fun _ => zero_le_one))
    (hasUniformDerivBounds_add_smul_complexSndCLM (β₀ := β₀) (δ := δ) hK k limitChartDomain (fun i => i.1.2.2) (fun i => i.2.2.2.1) (fun i => i.2.2.2.2.2.1) (fun i x hx => mul_norm_le_of_mem_limitChartDomain i hx))
  exact this
end
end MonopoleEquations.ExpChartDerivBounds
