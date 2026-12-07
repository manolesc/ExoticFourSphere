import MonopoleEquations.ThickenedFiniteIndexSystems.RealizationTrivialAction
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace ThickeningRealizationConditions

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {Θ : ThickeningData SX SY SA SW SP N} {k : ℕ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
  {O₀ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))} {ε : ℝ} {r : ℕ}
  {T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)}

theorem isBoundedLinear_weight (hE : ContinuousExtensionProperties) (hΘ : Θ.IsAdmissible 𝒮) (t : ℝ) : Θ.sectionScale.IsBoundedLinear Θ.sectionScale (k + 1) 0 (Θ.weight t) := by
  obtain ⟨C, hC⟩ := (hΘ.weight_smoothPath 0).1 t
  refine ⟨max C 0, fun u => ?_⟩
  have h0 : 0 ≤ Θ.sectionScale.levelNorm 0 u := Real.sqrt_nonneg _
  have hm : Θ.sectionScale.levelNorm 0 u ≤ Θ.sectionScale.levelNorm (k + 1) u := (hE SW Θ.sectionScale SW Θ.sectionScale (k + 1) 0).2.2.2.2.1 u (by omega)
  calc Θ.sectionScale.levelNorm 0 (Θ.weight t u) ≤ C * Θ.sectionScale.levelNorm 0 u := hC u
    _ ≤ max C 0 * Θ.sectionScale.levelNorm 0 u := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max C 0 * Θ.sectionScale.levelNorm (k + 1) u := mul_le_mul_of_nonneg_left hm (le_max_right _ _)

theorem inner_continuousExtension_weight_toCompletedLevel (hE : ContinuousExtensionProperties) (hΘ : Θ.IsAdmissible 𝒮) (t : ℝ) (u v : SW) :
    ⟪Θ.sectionScale.continuousExtension Θ.sectionScale (k + 1) 0 (Θ.weight t) (Θ.sectionScale.toCompletedLevel (k + 1) u), Θ.sectionScale.inclusion (k + 1) 0 (Θ.sectionScale.toCompletedLevel (k + 1) v)⟫ =
      Θ.sectionScale.innerForm 0 (Θ.weight t u) v := by
  rw [continuousExtension_toCompletedLevel hE _ _ _ _ _ (isBoundedLinear_weight hE hΘ t), inclusion_toCompletedLevel hE _ (by omega), inner_toCompletedLevel hE]

theorem inner_continuousExtension_weight_comm (hE : ContinuousExtensionProperties) (hΘ : Θ.IsAdmissible 𝒮) (t : ℝ) (a b : Θ.sectionScale.CompletedLevel (k + 1)) :
    ⟪Θ.sectionScale.continuousExtension Θ.sectionScale (k + 1) 0 (Θ.weight t) a, Θ.sectionScale.inclusion (k + 1) 0 b⟫ =
      ⟪Θ.sectionScale.continuousExtension Θ.sectionScale (k + 1) 0 (Θ.weight t) b, Θ.sectionScale.inclusion (k + 1) 0 a⟫ := by
  refine (denseRange_toCompletedLevel hE Θ.sectionScale (k + 1)).induction_on₂ (p := fun a b =>
    ⟪Θ.sectionScale.continuousExtension Θ.sectionScale (k + 1) 0 (Θ.weight t) a, Θ.sectionScale.inclusion (k + 1) 0 b⟫ =
      ⟪Θ.sectionScale.continuousExtension Θ.sectionScale (k + 1) 0 (Θ.weight t) b, Θ.sectionScale.inclusion (k + 1) 0 a⟫) ?_ ?_ a b
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro u v
    rw [inner_continuousExtension_weight_toCompletedLevel hE hΘ, inner_continuousExtension_weight_toCompletedLevel hE hΘ, hΘ.weight_symm]

theorem exists_pos_mul_norm_sq_le_inner_weight (hE : ContinuousExtensionProperties) (hΘ : Θ.IsAdmissible 𝒮) (t : ℝ) : ∃ c > 0, ∀ a : Θ.sectionScale.CompletedLevel (k + 1),
    c * ‖Θ.sectionScale.inclusion (k + 1) 0 a‖ ^ 2 ≤ ⟪Θ.sectionScale.continuousExtension Θ.sectionScale (k + 1) 0 (Θ.weight t) a, Θ.sectionScale.inclusion (k + 1) 0 a⟫ := by
  obtain ⟨c, hc, hw⟩ := hΘ.weight_coercive t
  refine ⟨c, hc, fun a => ?_⟩
  refine (denseRange_toCompletedLevel hE Θ.sectionScale (k + 1)).induction_on (p := fun a =>
    c * ‖Θ.sectionScale.inclusion (k + 1) 0 a‖ ^ 2 ≤ ⟪Θ.sectionScale.continuousExtension Θ.sectionScale (k + 1) 0 (Θ.weight t) a, Θ.sectionScale.inclusion (k + 1) 0 a⟫) a ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro u
    rw [inner_continuousExtension_weight_toCompletedLevel hE hΘ, inclusion_toCompletedLevel hE _ (by omega), ← real_inner_self_eq_norm_sq, inner_toCompletedLevel hE]
    exact hw u

theorem innerProduct_comm (hE : ContinuousExtensionProperties) (hΘ : Θ.IsAdmissible 𝒮) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (t : ℝ)
    (ξ η : Θ.ExtendedLevel k) : T.innerProduct t ξ η = T.innerProduct t η ξ := by
  rw [hT.innerProduct_eq, hT.innerProduct_eq, inner_continuousExtension_weight_comm hE hΘ t ξ.1 η.1, real_inner_comm ξ.2.1, real_inner_comm ξ.2.2]

theorem innerProduct_self_pos (hE : ContinuousExtensionProperties) (hI : InclusionProperties) (hΘ : Θ.IsAdmissible 𝒮) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T)
    (t : ℝ) (ξ : Θ.ExtendedLevel k) (hξ : ξ ≠ 0) : 0 < T.innerProduct t ξ ξ := by
  rw [hT.innerProduct_eq]
  obtain ⟨c, hc, hw⟩ := exists_pos_mul_norm_sq_le_inner_weight hE hΘ t (k := k)
  have h1 := hw ξ.1
  have h2 : 0 ≤ ⟪ξ.2.1, ξ.2.1⟫ := real_inner_self_nonneg
  have h3 : 0 ≤ ⟪ξ.2.2, ξ.2.2⟫ := real_inner_self_nonneg
  have h0 : 0 ≤ c * ‖Θ.sectionScale.inclusion (k + 1) 0 ξ.1‖ ^ 2 := by positivity
  by_cases hz : ξ.1 = 0
  · have h2' : ξ.2 ≠ 0 := by
      intro h; apply hξ; exact Prod.ext hz h
    by_cases hz1 : ξ.2.1 = 0
    · have : ξ.2.2 ≠ 0 := by intro h; apply h2'; exact Prod.ext hz1 h
      have := real_inner_self_pos.mpr this
      linarith
    · have := real_inner_self_pos.mpr hz1
      linarith
  · have hinj := (hI SW Θ.sectionScale).1 hΘ.domainScale_isAdmissible.hasInjectiveInclusion (k + 1) 0 (by omega)
    have hne : Θ.sectionScale.inclusion (k + 1) 0 ξ.1 ≠ 0 := by
      intro h; apply hz; apply hinj; rw [h, map_zero]
    have : 0 < c * ‖Θ.sectionScale.inclusion (k + 1) 0 ξ.1‖ ^ 2 := by
      have := norm_pos_iff.mpr hne
      positivity
    linarith

end
end ThickeningRealizationConditions
end MonopoleEquations
