import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningCompletionProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.TransversalitySmoothExtension
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace CompletedThickeningTransversality
open InnerProductScale

lemma inner_toCompletedLevel [Fact ContinuousExtensionProperties] {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) (u v : S) :
    ⟪σ.toCompletedLevel k u, σ.toCompletedLevel k v⟫ = σ.innerForm k u v :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.1 u v

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {Θ : ThickeningData SX SY SA SW SP N} {k : ℕ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
  {O₀ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))} {ε : ℝ} {r : ℕ}
  {T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)}
  [Fact ContinuousExtensionProperties] [Fact SmoothLiftCalculus] [Fact InclusionProperties]

lemma isBoundedLinear_coupling (hΘ : Θ.IsAdmissible 𝒮) (j : ℕ) (u : SX) : Θ.sectionScale.IsBoundedLinear Θ.targetScale j j (Θ.operator.coupling u) :=
  isBoundedLinear_apply_of_isBoundedBilinear (hΘ.operator_isValid.2 (max 7 j) j (le_max_left _ _) (le_max_right _ _)).1 u

lemma isBoundedLinear_eval (hΘ : Θ.IsAdmissible 𝒮) (t : ℝ) (u : SX) : Θ.sectionScale.IsBoundedLinear Θ.targetScale (k + 1) k (Θ.operator.eval t u) :=
  (continuousExtension_add ((hΘ.operator_isValid.1 k).1 t) (isBoundedLinear_mono (isBoundedLinear_coupling hΘ k u) (Nat.le_succ k))).1

lemma completedOperator_toCompletedLevel (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (t : ℝ) (u : SX) :
    Θ.operator.completedOperator 𝒮.configScale Θ.sectionScale Θ.targetScale (k + 1) k t (𝒮.configScale.toCompletedLevel (k + 1) u) =
      Θ.sectionScale.continuousExtension Θ.targetScale (k + 1) k (Θ.operator.eval t u) := by
  have h2 : 𝒮.configScale.IsBoundedBilinear Θ.sectionScale Θ.targetScale (k + 1) (k + 1) k Θ.operator.coupling := isBoundedBilinear_of_isTameBilinear hΘ.operator_isValid.2 (by omega) (by omega)
  have hβ := isBoundedLinear_and_continuousExtension_eq (P := Θ.operator.coupling u)
    (𝒮.configScale.bilinearExtension Θ.sectionScale Θ.targetScale (k + 1) (k + 1) k Θ.operator.coupling (𝒮.configScale.toCompletedLevel (k + 1) u)) (fun v => bilinearExtension_toCompletedLevel h2 u v)
  unfold AffineFirstOrderOperator.completedOperator AffineFirstOrderOperator.eval
  rw [(continuousExtension_add ((hΘ.operator_isValid.1 k).1 t) hβ.1).2, hβ.2]

lemma kernelOperator_toCompletedLevel_apply (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (t : ℝ) (u : SX)
    (ζ : Θ.ExtendedLevel k) : T.kernelOperator t (𝒮.configScale.toCompletedLevel (k + 1) u) ζ = Θ.sectionScale.continuousExtension Θ.targetScale (k + 1) k (Θ.operator.eval t u) ζ.1 -
      ∑ i, ζ.2.1 i • Θ.targetScale.toCompletedLevel k (Θ.thickeningSection i t u) := by
  rw [hT.kernelOperator_eq, completedOperator_toCompletedLevel hΘ hk]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothExtension_toCompletedLevel (hΘ.correction_lifts i).1 (by omega), inclusion_toCompletedLevel _ (Nat.le_succ k)]

lemma perturbation_toCompletedLevel_apply (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (t : ℝ) (u : SX)
    (ζ : Θ.ExtendedLevel k) : T.perturbation t (𝒮.configScale.toCompletedLevel (k + 1) u) ζ = Θ.sectionScale.continuousExtension 𝒮.equationScale (k + 1) k Θ.sectionInclusion ζ.1 +
      ∑ i, ζ.2.2 i • 𝒮.equationScale.toCompletedLevel k (Θ.thickeningEquationSection i t u) := by
  rw [hT.perturbation_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothExtension_toCompletedLevel (hΘ.correction_lifts i).2 (by omega), inclusion_toCompletedLevel _ (Nat.le_succ k)]

lemma kernelOperator_toCompletedLevel_toExtendedLevel (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (t : ℝ) (u : SX)
    (ξ : SW × RealCoordinateSpace N × RealCoordinateSpace N) : T.kernelOperator t (𝒮.configScale.toCompletedLevel (k + 1) u) (Θ.toExtendedLevel k ξ) = Θ.targetScale.toCompletedLevel k (Θ.kernelOperator t u ξ) := by
  rw [kernelOperator_toCompletedLevel_apply hΘ hk hT]
  simp only [ThickeningData.toExtendedLevel, ThickeningData.kernelOperator, continuousExtension_toCompletedLevel (isBoundedLinear_eval hΘ t u), map_sub, map_sum, map_smul]

lemma perturbation_toCompletedLevel_toExtendedLevel (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (t : ℝ) (u : SX)
    (ξ : SW × RealCoordinateSpace N × RealCoordinateSpace N) : T.perturbation t (𝒮.configScale.toCompletedLevel (k + 1) u) (Θ.toExtendedLevel k ξ) = 𝒮.equationScale.toCompletedLevel k (Θ.perturbation t u ξ) := by
  rw [perturbation_toCompletedLevel_apply hΘ hk hT]
  simp only [ThickeningData.toExtendedLevel, ThickeningData.perturbation, continuousExtension_toCompletedLevel (isBoundedLinear_mono (hΘ.isBoundedLinear_embedding k) (Nat.le_succ k)), map_add, map_sum,
    map_smul]

lemma innerProduct_toExtendedLevel (hΘ : Θ.IsAdmissible 𝒮) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (t : ℝ)
    (ξ ξ' : SW × RealCoordinateSpace N × RealCoordinateSpace N) : T.innerProduct t (Θ.toExtendedLevel k ξ) (Θ.toExtendedLevel k ξ') = Θ.innerProduct t ξ ξ' := by
  rw [hT.innerProduct_eq]
  simp only [ThickeningData.toExtendedLevel, ThickeningData.innerProduct, continuousExtension_toCompletedLevel (isBoundedLinear_mono ((hΘ.weight_smoothPath 0).1 t) (Nat.zero_le (k + 1))),
    inclusion_toCompletedLevel _ (Nat.zero_le (k + 1)), inner_toCompletedLevel]

variable [Fact HypoellipticLowerOrderPerturbation] [Fact HypoellipticConsequences]

lemma hasEllipticRegularity_eval (hΘ : Θ.IsAdmissible 𝒮) (t : ℝ) (u : SX) : InnerProductScale.HasEllipticRegularity Θ.sectionScale Θ.targetScale 1 (Θ.operator.eval t u) :=
  ((Fact.out : HypoellipticLowerOrderPerturbation) SW Θ.sectionScale SP Θ.targetScale 0 (Θ.operator.baseOperator t) (Θ.operator.coupling u) hΘ.domainScale_isAdmissible hΘ.targetScale_isAdmissible (hΘ.hasEllipticRegularity t)
    (fun j => isBoundedLinear_coupling hΘ j u)).1

lemma exists_toExtendedLevel_eq_of_kernelOperator_eq (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (t : ℝ) (u : SX)
    (ζ : Θ.ExtendedLevel k) (h : SP) (hζ : T.kernelOperator t (𝒮.configScale.toCompletedLevel (k + 1) u) ζ = Θ.targetScale.toCompletedLevel k h) : ∃ ξ, Θ.toExtendedLevel k ξ = ζ := by
  rw [kernelOperator_toCompletedLevel_apply hΘ hk hT] at hζ
  have he : Θ.sectionScale.continuousExtension Θ.targetScale (k + 1) k (Θ.operator.eval t u) ζ.1 =
      Θ.targetScale.toCompletedLevel k (h + ∑ i, ζ.2.1 i • Θ.thickeningSection i t u) := by
    rw [map_add, map_sum, ← hζ]
    simp only [map_smul]
    abel
  obtain ⟨v, hv, -⟩ := ((Fact.out : HypoellipticConsequences) SW Θ.sectionScale SP Θ.targetScale 1 _ hΘ.domainScale_isAdmissible hΘ.targetScale_isAdmissible (hasEllipticRegularity_eval hΘ t u)).1
    k ζ.1 _ he
  exact ⟨(v, ζ.2), by simp only [ThickeningData.toExtendedLevel, hv]⟩

lemma surjective_kernelOperator_completion_iff (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (t : ℝ) (u : SX) :
    Function.Surjective (T.kernelOperator t (𝒮.configScale.toCompletedLevel (k + 1) u)) ↔ Function.Surjective (Θ.kernelOperator t u) := by
  constructor
  · intro hs f
    obtain ⟨ζ, hζ⟩ := hs (Θ.targetScale.toCompletedLevel k f)
    obtain ⟨ξ, rfl⟩ := exists_toExtendedLevel_eq_of_kernelOperator_eq hΘ hk hT t u ζ f hζ
    refine ⟨ξ, toCompletedLevel_injective Θ.targetScale k ?_⟩
    rw [← kernelOperator_toCompletedLevel_toExtendedLevel hΘ hk hT, hζ]
  · intro hs
    have hF := ((hasEllipticRegularity_eval hΘ t u).isFiniteIndex_and_index_eq k).1
    have := hF.finiteDimensional_cokernel
    have hle : (Θ.sectionScale.continuousExtension Θ.targetScale (k + 1) k (Θ.operator.eval t u)).range ≤
        (T.kernelOperator t (𝒮.configScale.toCompletedLevel (k + 1) u)).range := by
      rintro _ ⟨x, rfl⟩
      refine ⟨(x, 0, 0), ?_⟩
      simp only [ContinuousLinearMap.coe_coe]
      rw [kernelOperator_toCompletedLevel_apply hΘ hk hT]
      simp
    have hcl := Submodule.isClosed_mono_of_finiteDimensional_quotient hF.isClosed_range hle
    have hsub : Set.range (Θ.targetScale.toCompletedLevel k) ⊆ ((T.kernelOperator t (𝒮.configScale.toCompletedLevel (k + 1) u)).range : Set _) := by
      rintro _ ⟨f, rfl⟩
      obtain ⟨ξ, rfl⟩ := hs f
      exact ⟨Θ.toExtendedLevel k ξ, kernelOperator_toCompletedLevel_toExtendedLevel hΘ hk hT t u ξ⟩
    intro y
    have hy : y ∈ closure (Set.range (Θ.targetScale.toCompletedLevel k)) := by
      rw [(denseRange_toCompletedLevel Θ.targetScale k).closure_eq]; exact Set.mem_univ y
    exact closure_minimal hsub hcl hy

lemma extensionAction_toExtendedLevel (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (g : SA) (γ : G)
    (ξ : SW × RealCoordinateSpace N × RealCoordinateSpace N) (hg : val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g) :
    T.extensionAction γ (Θ.toExtendedLevel k ξ) = Θ.toExtendedLevel k (Θ.sectionRep g ξ.1, ξ.2) := by
  rw [hT.extensionAction_eq, hg]
  simp only [ThickeningData.toExtendedLevel, bilinearExtension_toCompletedLevel (hΘ.isTameBilinear_domainRep (k + 2) (k + 1) (by omega) (by omega)).1]

end
end CompletedThickeningTransversality
end MonopoleEquations
