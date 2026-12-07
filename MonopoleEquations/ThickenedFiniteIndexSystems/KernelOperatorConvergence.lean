import MonopoleEquations.ThickenedFiniteIndexSystems.LevelwiseConvergenceProduct
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LevelwiseConvergence
open InnerProductScale

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ} [Fact ContinuousExtensionProperties] [Fact InclusionProperties]

theorem injective_inclusion {S : Type} [AddCommGroup S] [Module ℝ S] {σ : InnerProductScale S} (hσ : σ.IsAdmissible) (j k : ℕ)
    (h : k ≤ j) : Function.Injective (σ.inclusion j k) :=
  ((Fact.out : InclusionProperties) S σ).1 hσ.hasInjectiveInclusion j k h

theorem convergesAtLevel_add_two_of_kernelOperator_eq_zero (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (h𝒮 : 𝒮.IsAdmissible) (Θ : ThickeningData SX SY SA SW SP N)
    (hΘ : Θ.IsAdmissible 𝒮) (m : ℕ) (hm : 7 ≤ m) {ι : Type} {l : Filter ι} {t : ι → ℝ} {t₁ : ℝ}
    (ht : Tendsto t l (𝓝 t₁)) {u : ι → SX} {u₁ : SX} {ξ : ι → SW × RealCoordinateSpace N × RealCoordinateSpace N}
    {ξ₁ : SW × RealCoordinateSpace N × RealCoordinateSpace N} (hev : ∀ᶠ n in l, Θ.kernelOperator (t n) (u n) (ξ n) = 0) (h1 : Θ.kernelOperator t₁ u₁ ξ₁ = 0)
    (hu : ConvergesAtLevel 𝒮.configScale l (m + 1) u u₁) (hξ : ConvergesAtLevel Θ.sectionScale l (m + 1) (fun n => (ξ n).1) ξ₁.1)
    (hξ2 : Tendsto (fun n => (ξ n).2) l (𝓝 ξ₁.2)) : ConvergesAtLevel Θ.sectionScale l (m + 2) (fun n => (ξ n).1) ξ₁.1 := by
  have hBP : ∀ s, Θ.sectionScale.IsBoundedLinear Θ.targetScale (m + 2) (m + 1) (Θ.operator.baseOperator s) := (hΘ.operator_isValid.1 (m + 1)).1
  have hcP : Continuous fun s => Θ.sectionScale.continuousExtension Θ.targetScale (m + 2) (m + 1) (Θ.operator.baseOperator s) :=
    (hΘ.operator_isValid.1 (m + 1)).2.continuous
  obtain ⟨C, hC, hest⟩ := exists_norm_le_mul_norm_prod_inclusion (σ := Θ.sectionScale) (σ' := Θ.targetScale) (τ := Θ.targetScale) m (Θ.operator.baseOperator t₁) (Θ.operator.baseOperator t₁)
    (hBP t₁) ((hΘ.operator_isValid.1 m).1 t₁) (hBP t₁) ((hΘ.operator_isValid.1 m).1 t₁) (injective_inclusion hΘ.domainScale_isAdmissible _ _ (by omega))
    (injective_inclusion hΘ.targetScale_isAdmissible _ _ (by omega)) (injective_inclusion hΘ.targetScale_isAdmissible _ _ (by omega))
    (fun x y _ hy _ => (hΘ.hasEllipticRegularity t₁).exists_inclusion_eq_of_extension_eq_inclusion m x y hy)
  have eP : ∀ s w (ζ : SW × RealCoordinateSpace N × RealCoordinateSpace N), Θ.kernelOperator s w ζ = 0 →
      Θ.operator.baseOperator s ζ.1 = ∑ i, ζ.2.1 i • Θ.thickeningSection i s w - Θ.operator.coupling w ζ.1 := by
    intro s w ζ h
    simp only [ThickeningData.kernelOperator, AffineFirstOrderOperator.eval, LinearMap.add_apply] at h
    exact sub_eq_zero.1 (by rw [← h]; abel)
  have hPc : ConvergesAtLevel Θ.targetScale l (m + 1) (fun n => Θ.operator.baseOperator (t n) (ξ n).1) (Θ.operator.baseOperator t₁ ξ₁.1) := by
    rw [eP t₁ u₁ ξ₁ h1]
    refine convergesAtLevel_congr ?_ (hev.mono fun n hn => (eP _ _ _ hn).symm)
    exact convergesAtLevel_sub (convergesAtLevel_sum_smul hξ2.fst_nhds fun i => convergesAtLevel_map_of_isSmoothExtension (isSmoothExtension_smoothExtension (hΘ.correction_lifts i).1 (by omega)) ht hu)
      (convergesAtLevel_bilinear_of_isBoundedBilinear (hΘ.operator_isValid.2 (m + 1) (m + 1) (by omega) le_rfl).1 hu hξ)
  have e1 : ∀ s w, Θ.sectionScale.continuousExtension Θ.targetScale (m + 2) (m + 1) (Θ.operator.baseOperator s) (Θ.sectionScale.toCompletedLevel (m + 2) w) =
      Θ.targetScale.toCompletedLevel (m + 1) (Θ.operator.baseOperator s w) := fun s w => continuousExtension_toCompletedLevel _ _ (hBP s) w
  have e3 : ∀ w, Θ.sectionScale.inclusion (m + 2) (m + 1) (Θ.sectionScale.toCompletedLevel (m + 2) w) = Θ.sectionScale.toCompletedLevel (m + 1) w :=
    fun w => inclusion_toCompletedLevel _ (by omega) w
  refine tendsto_of_norm_le_mul_norm_of_tendsto_apply _ (fun n => ((Θ.sectionScale.continuousExtension Θ.targetScale (m + 2) (m + 1) (Θ.operator.baseOperator (t n))).prod
      (Θ.sectionScale.continuousExtension Θ.targetScale (m + 2) (m + 1) (Θ.operator.baseOperator (t n)))).prod (Θ.sectionScale.inclusion (m + 2) (m + 1))) C hC hest
    (((continuous_continuousLinearMap_prod (g := fun _ : ℝ => Θ.sectionScale.inclusion (m + 2) (m + 1)) (continuous_continuousLinearMap_prod hcP hcP) continuous_const).tendsto t₁).comp ht) _ _ ?_
  simp only [ContinuousLinearMap.prod_apply, e1, e3]
  exact (hPc.prodMk_nhds hPc).prodMk_nhds hξ
end
end LevelwiseConvergence
end MonopoleEquations
