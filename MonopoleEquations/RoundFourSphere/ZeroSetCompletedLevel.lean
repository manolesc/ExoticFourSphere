import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace AntiSelfDualZeroSet

variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) G} {val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)}

theorem toCompletedLevel_injective [Fact ContinuousExtensionProperties] {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) :
    Function.Injective (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.2.1

theorem continuousExtension_toCompletedLevel [Fact ContinuousExtensionProperties] {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S']
    [Module ℝ S'] (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S') (h : σ.IsBoundedLinear σ' j k P) (u : S) :
    σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

variable [Fact ContinuousExtensionProperties] [Fact LevelCompletionExtendsSmoothData] [Fact EllipticRegularityBootstrap]

theorem fieldEquation_toCompletedLevel_eq_zero_iff (hV : 𝒮.IsAdmissible) (hR : 𝒮.IsLevelCompletion 7 univ 𝒢 val) (u : SX) :
    𝒢.fieldEquation 0 (𝒮.configScale.toCompletedLevel (7 + 1) u) = 0 ↔ 𝒮.equation 0 u = 0 := by
  have hv := ((Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 hV 7 le_rfl univ G 𝒢 val hR).2.2.2.2 0 u
  rw [hv.1, ← map_zero (𝒮.equationScale.toCompletedLevel 7)]
  exact (toCompletedLevel_injective _ _).eq_iff

theorem exists_smooth_preimage_of_fieldEquation_eq_zero (hV : 𝒮.IsAdmissible) (hR : 𝒮.IsLevelCompletion 7 univ 𝒢 val) (x : 𝒮.configScale.CompletedLevel (7 + 1))
    (hF : 𝒢.fieldEquation 0 x = 0) (hδ : 𝒢.gaugeFixing 0 0 x ∈ LinearMap.range (𝒮.infinitesimalScale.toCompletedLevel 7)) : ∃ u, 𝒮.configScale.toCompletedLevel (7 + 1) u = x := by
  obtain ⟨z, hz⟩ := hδ
  have hB := ((Fact.out : EllipticRegularityBootstrap) SX SY SL SA ST 𝒮 hV 7 le_rfl univ).2.1 0 0 x (-𝒮.constantTerm 0) z
  apply hB
  · rw [hR.fieldEquation_eq] at hF
    rw [map_neg, eq_neg_iff_add_eq_zero, ← hF]; abel
  · rw [hz, hR.gaugeFixing_eq]
    simp [ScaledGaugeSystem.sliceOperator]

theorem exists_smooth_kernel_preimage_of_deriv_eq_zero (hV : 𝒮.IsAdmissible) (hR : 𝒮.IsLevelCompletion 7 univ 𝒢 val) (x : 𝒮.configScale.CompletedLevel (7 + 1))
    (hF : 𝒢.linearizedEquation 0 0 x = 0) (hδ : 𝒢.gaugeFixing 0 0 x ∈ LinearMap.range (𝒮.infinitesimalScale.toCompletedLevel 7)) :
    ∃ u, 𝒮.configScale.toCompletedLevel (7 + 1) u = x ∧ 𝒮.linearizedEquation 0 0 u = 0 := by
  obtain ⟨z, hz⟩ := hδ
  have hv := ((Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 hV 7 le_rfl univ G 𝒢 val hR).2.2.2.2 0 0
  rw [map_zero] at hv
  have hB := ((Fact.out : EllipticRegularityBootstrap) SX SY SL SA ST 𝒮 hV 7 le_rfl univ).2.2 0 0
  obtain ⟨u, hu⟩ := hB.1 x 0 z (by rw [← hv.2.2.2.2.2.1, hF, map_zero]) (by rw [← hv.2.2.2.2.2.2, ← hz])
  refine ⟨u, hu, ?_⟩
  apply toCompletedLevel_injective 𝒮.equationScale 7
  have h1 := continuousExtension_toCompletedLevel _ _ _ _ _ hv.2.2.1 u
  rw [hu, ← hv.2.2.2.2.2.1, hF] at h1
  rw [← h1, map_zero]

theorem infinitesimalAction_toCompletedLevel (hV : 𝒮.IsAdmissible) (hR : 𝒮.IsLevelCompletion 7 univ 𝒢 val) (ζ : SL) :
    𝒢.infinitesimalAction 0 0 (𝒮.infinitesimalScale.toCompletedLevel (7 + 2) ζ) = 𝒮.configScale.toCompletedLevel (7 + 1) (𝒮.infinitesimalAction 0 0 ζ) := by
  have hv := ((Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 hV 7 le_rfl univ G 𝒢 val hR).2.2.2.2 0 0
  rw [map_zero] at hv
  rw [hv.2.2.2.2.1]
  exact continuousExtension_toCompletedLevel _ _ _ _ _ hv.2.1 ζ

end AntiSelfDualZeroSet
end MonopoleEquations
