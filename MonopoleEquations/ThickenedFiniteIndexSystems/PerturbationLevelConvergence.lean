import MonopoleEquations.ThickenedFiniteIndexSystems.KernelOperatorConvergence
import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningAugmentation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbationLevelConvergence
open InnerProductScale LevelwiseConvergence

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ} [Fact ContinuousExtensionProperties] [Fact InclusionProperties]

theorem convergesAtLevel_succ_of_perturbation_eq (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (h𝒮 : 𝒮.IsAdmissible) (Θ : ThickeningData SX SY SA SW SP N)
    (hΘ : Θ.IsAdmissible 𝒮) (σ : ℝ → SX → SY) (hσ : 𝒮.configScale.ExtendsSmoothly 𝒮.equationScale σ) (m : ℕ) (hm : 7 ≤ m) (c : SX)
    {ι : Type} {l : Filter ι} {t : ι → ℝ} {t₁ : ℝ}
    (ht : Tendsto t l (𝓝 t₁)) {u : ι → SX} {u₁ : SX} {ξ : ι → SW × RealCoordinateSpace N × RealCoordinateSpace N}
    {ξ₁ : SW × RealCoordinateSpace N × RealCoordinateSpace N}
    (hev : ∀ᶠ n in l, 𝒮.equation (t n) (u n) + σ (t n) (u n) = Θ.perturbation (t n) (u n) (ξ n) ∧
      𝒮.sliceOperator (t n) c (u n - c) = 0)
    (h1 : 𝒮.equation t₁ u₁ + σ t₁ u₁ = Θ.perturbation t₁ u₁ ξ₁) (h2 : 𝒮.sliceOperator t₁ c (u₁ - c) = 0)
    (hu : ConvergesAtLevel 𝒮.configScale l (m + 1) u u₁) (hξ : ConvergesAtLevel Θ.sectionScale l (m + 1) (fun n => (ξ n).1) ξ₁.1)
    (hξ2 : Tendsto (fun n => (ξ n).2) l (𝓝 ξ₁.2)) : ConvergesAtLevel 𝒮.configScale l (m + 2) u u₁ := by
  have hBP : ∀ s, 𝒮.configScale.IsBoundedLinear 𝒮.equationScale (m + 2) (m + 1) (𝒮.linearTerm s) := (h𝒮.smoothFirstOrder_linearEquationTerm (m + 1)).1
  have hcP : Continuous fun s => 𝒮.configScale.continuousExtension 𝒮.equationScale (m + 2) (m + 1) (𝒮.linearTerm s) := (h𝒮.smoothFirstOrder_linearEquationTerm (m + 1)).2.continuous
  have hBD : ∀ s, 𝒮.configScale.IsBoundedLinear 𝒮.infinitesimalScale (m + 2) (m + 1) (𝒮.sliceBaseOperator s) := (h𝒮.smoothFirstOrder_linearGaugeFixingTerm (m + 1)).1
  have hcD : Continuous fun s => 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (m + 2) (m + 1) (𝒮.sliceBaseOperator s) := (h𝒮.smoothFirstOrder_linearGaugeFixingTerm (m + 1)).2.continuous
  obtain ⟨C, hC, hest⟩ := exists_norm_le_mul_norm_prod_inclusion (σ := 𝒮.configScale) (σ' := 𝒮.equationScale) (τ := 𝒮.infinitesimalScale) m (𝒮.linearTerm t₁) (𝒮.sliceBaseOperator t₁)
    (hBP t₁) ((h𝒮.smoothFirstOrder_linearEquationTerm m).1 t₁) (hBD t₁) ((h𝒮.smoothFirstOrder_linearGaugeFixingTerm m).1 t₁) (injective_inclusion h𝒮.config_isAdmissible _ _ (by omega))
    (injective_inclusion h𝒮.equation_isAdmissible _ _ (by omega)) (injective_inclusion h𝒮.infinitesimalGauge_isAdmissible _ _ (by omega)) (h𝒮.regularity_of_linearization t₁ m)
  have eP : ∀ s w (ζ : SW × RealCoordinateSpace N × RealCoordinateSpace N), 𝒮.equation s w + σ s w = Θ.perturbation s w ζ →
      𝒮.linearTerm s w = Θ.sectionInclusion ζ.1 + ∑ i, ζ.2.2 i • Θ.thickeningEquationSection i s w - 𝒮.constantTerm s - 𝒮.quadraticTerm s w w - σ s w := by
    intro s w ζ h
    simp only [ScaledGaugeSystem.equation, ThickeningData.perturbation] at h
    rw [← h]; abel
  have eD : ∀ s w, 𝒮.sliceOperator s c (w - c) = 0 → 𝒮.sliceBaseOperator s w = 𝒮.sliceBaseOperator s c - 𝒮.sliceCorrection c (w - c) := by
    intro s w h
    simp only [ScaledGaugeSystem.sliceOperator, LinearMap.add_apply] at h
    exact sub_eq_zero.1 (by rw [← h, map_sub (𝒮.sliceBaseOperator s)]; abel)
  have hPc : ConvergesAtLevel 𝒮.equationScale l (m + 1) (fun n => 𝒮.linearTerm (t n) (u n)) (𝒮.linearTerm t₁ u₁) := by
    rw [eP t₁ u₁ ξ₁ h1]
    refine convergesAtLevel_congr ?_ (hev.mono fun n hn => (eP _ _ _ hn.1).symm)
    refine convergesAtLevel_sub (convergesAtLevel_sub (convergesAtLevel_sub (convergesAtLevel_add (convergesAtLevel_map_of_isBoundedLinear (hΘ.isBoundedLinear_embedding (m + 1)) hξ)
      (convergesAtLevel_sum_smul hξ2.snd_nhds fun i => convergesAtLevel_map_of_isSmoothExtension (isSmoothExtension_smoothExtension (hΘ.correction_lifts i).2 (by omega)) ht hu))
      (convergesAtLevel_comp_of_continuous (h𝒮.contDiff_constantEquationTerm (m + 1)).continuous ht)) ?_) (convergesAtLevel_map_of_isSmoothExtension (isSmoothExtension_smoothExtension hσ (by omega)) ht hu)
    exact convergesAtLevel_bilinear_of_continuous_family (fun s => (h𝒮.quadraticTerm_isTameBilinear s (m + 1) (m + 1) (by omega) le_rfl).1)
      (h𝒮.contDiff_quadraticTerm (m + 1) (m + 1) (by omega) le_rfl).continuous ht hu hu
  have hDc : ConvergesAtLevel 𝒮.infinitesimalScale l (m + 1) (fun n => 𝒮.sliceBaseOperator (t n) (u n)) (𝒮.sliceBaseOperator t₁ u₁) := by
    rw [eD t₁ u₁ h2]
    refine convergesAtLevel_congr ?_ (hev.mono fun n hn => (eD _ _ hn.2).symm)
    exact convergesAtLevel_sub (convergesAtLevel_map_of_continuous_family hBD hcD ht (convergesAtLevel_const _ _ c))
      (convergesAtLevel_bilinear_of_isBoundedBilinear (h𝒮.sliceCorrection_isTameBilinear (m + 1) (m + 1) (by omega) le_rfl).1 (convergesAtLevel_const _ _ c) (convergesAtLevel_sub hu (convergesAtLevel_const _ _ c)))
  have e1 : ∀ s w, 𝒮.configScale.continuousExtension 𝒮.equationScale (m + 2) (m + 1) (𝒮.linearTerm s) (𝒮.configScale.toCompletedLevel (m + 2) w) = 𝒮.equationScale.toCompletedLevel (m + 1) (𝒮.linearTerm s w) :=
    fun s w => continuousExtension_toCompletedLevel _ _ (hBP s) w
  have e2 : ∀ s w, 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (m + 2) (m + 1) (𝒮.sliceBaseOperator s) (𝒮.configScale.toCompletedLevel (m + 2) w) = 𝒮.infinitesimalScale.toCompletedLevel (m + 1) (𝒮.sliceBaseOperator s w) :=
    fun s w => continuousExtension_toCompletedLevel _ _ (hBD s) w
  have e3 : ∀ w, 𝒮.configScale.inclusion (m + 2) (m + 1) (𝒮.configScale.toCompletedLevel (m + 2) w) = 𝒮.configScale.toCompletedLevel (m + 1) w :=
    fun w => inclusion_toCompletedLevel _ (by omega) w
  refine tendsto_of_norm_le_mul_norm_of_tendsto_apply _ (fun n => ((𝒮.configScale.continuousExtension 𝒮.equationScale (m + 2) (m + 1) (𝒮.linearTerm (t n))).prod
      (𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (m + 2) (m + 1) (𝒮.sliceBaseOperator (t n)))).prod (𝒮.configScale.inclusion (m + 2) (m + 1))) C hC hest
    (((continuous_continuousLinearMap_prod (g := fun _ : ℝ => 𝒮.configScale.inclusion (m + 2) (m + 1)) (continuous_continuousLinearMap_prod hcP hcD) continuous_const).tendsto t₁).comp ht) _ _ ?_
  simp only [ContinuousLinearMap.prod_apply, e1, e2, e3]
  exact (hPc.prodMk_nhds hDc).prodMk_nhds hu
end
end PerturbationLevelConvergence
end MonopoleEquations
