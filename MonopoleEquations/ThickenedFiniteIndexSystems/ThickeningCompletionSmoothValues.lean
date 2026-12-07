import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningCompletionProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedFieldEquationDerivative
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace CompletedThickeningTransversality
open InnerProductScale ContinuousLinearMap

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {Θ : ThickeningData SX SY SA SW SP N} {k : ℕ} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
  {O₀ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))} {ε : ℝ} {r : ℕ}
  {T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)}
  [Fact ContinuousExtensionProperties] [Fact SmoothLiftCalculus] [Fact InclusionProperties] [Fact LevelCompletionGlobalAxioms] [Fact ThickeningCompletionFiniteIndexProperties] [Fact LevelCompletionExtendsSmoothData]
  [Fact LevelCompletionFiniteIndex] [Fact IndexCalculus] [Fact IndexStability] [Fact ApproximableIsClosedIdeal]

lemma surjective_fderiv_of_transverse (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hΘ : Θ.IsAdmissible 𝒮)
    (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (t : ℝ) (u : SX) (ξ : SW × RealCoordinateSpace N × RealCoordinateSpace N)
    (htr : Θ.LinearizationSurjective 𝒮 t u ξ) :
    Function.Surjective (fderiv ℝ (T.fieldEquation 𝒢 t) (𝒮.configScale.toCompletedLevel (k + 1) u, Θ.toExtendedLevel k ξ)) := by
  have hD := hasFDerivAt_fieldEquation hV hk hR hΘ hT t (𝒮.configScale.toCompletedLevel (k + 1) u) (Θ.toExtendedLevel k ξ)
  have hSF := (Fact.out : ThickeningCompletionFiniteIndexProperties) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR SW SP N Θ hΘ O₀ ε r T hT
  have hc := hSF.2.2.2.2.1 t (𝒮.configScale.toCompletedLevel (k + 1) u) (Θ.toExtendedLevel k ξ)
  have hFT := (((Fact.out : LevelCompletionFiniteIndex) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR).1 t
    (𝒮.configScale.toCompletedLevel (k + 1) u)).1
  have hA := isFiniteIndex_prod_of_isFiniteRankLimit_perturbation (𝒢.linearizedEquation t (𝒮.configScale.toCompletedLevel (k + 1) u)) (𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (k + 1) u))
    (T.kernelOperator t (𝒮.configScale.toCompletedLevel (k + 1) u)) _ _ _ hFT (hSF.2.2.2.1 t (𝒮.configScale.toCompletedLevel (k + 1) u)).1 hc.2.1 hc.1 hc.2.2
  rw [sub_sub] at hA
  have hcl := isClosed_range_prod_of_isFiniteIndex _ _ _ hA
  rw [← hD.fderiv] at hcl
  have hsub : Set.range (Prod.map (𝒮.equationScale.toCompletedLevel k) (Θ.targetScale.toCompletedLevel k)) ⊆
      Set.range (fderiv ℝ (T.fieldEquation 𝒢 t) (𝒮.configScale.toCompletedLevel (k + 1) u, Θ.toExtendedLevel k ξ)) := by
    rintro _ ⟨⟨y, h⟩, rfl⟩
    obtain ⟨v, η, y', h', hy', hh', e1, e2⟩ := htr y h
    refine ⟨(𝒮.configScale.toCompletedLevel (k + 1) v, Θ.toExtendedLevel k η), ?_⟩
    rw [fderiv_fieldEquation_toCompletedLevel hV hk hR hΘ hT t u ξ v η y' h' hy' hh', e1, e2]
    rfl
  intro w
  have hw : w ∈ closure (Set.range (Prod.map (𝒮.equationScale.toCompletedLevel k) (Θ.targetScale.toCompletedLevel k))) := by
    rw [((denseRange_toCompletedLevel 𝒮.equationScale k).prodMap (denseRange_toCompletedLevel Θ.targetScale k)).closure_eq]
    exact Set.mem_univ w
  exact closure_minimal hsub hcl hw

end
end CompletedThickeningTransversality
open CompletedThickeningTransversality

theorem thickeningCompletionSmoothValues_holds [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SmoothLiftCalculus] [Fact HypoellipticConsequences] [Fact HypoellipticLowerOrderPerturbation]
    [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionFiniteIndex] [Fact LevelCompletionGlobalAxioms] [Fact IndexStability] [Fact IndexCalculus] [Fact ApproximableIsClosedIdeal]
    [Fact ThickeningCompletionFiniteIndexProperties] : ThickeningCompletionSmoothValues := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J G _ 𝒢 val hR SW SP _ _ _ _ N Θ hΘ O₀ ε r T hT t u
  exact ⟨fun ξ => ⟨kernelOperator_toCompletedLevel_toExtendedLevel hΘ hk hT t u ξ, perturbation_toCompletedLevel_toExtendedLevel hΘ hk hT t u ξ, fun ξ' => innerProduct_toExtendedLevel hΘ hT t ξ ξ'⟩,
    fun ζ h hζ => exists_toExtendedLevel_eq_of_kernelOperator_eq hΘ hk hT t u ζ h hζ, surjective_kernelOperator_completion_iff hΘ hk hT t u,
    fun g γ ξ hg => extensionAction_toExtendedLevel hΘ hk hT g γ ξ hg,
    fun ξ => ⟨fun v => exists_hasDirectionalDerivAtLevelZero_perturbation hV hΘ t u ξ v, fun _ htr => surjective_fderiv_of_transverse hV hk hR hΘ hT t u ξ htr⟩⟩

instance instFactThickeningCompletionSmoothValues
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SmoothLiftCalculus] [Fact HypoellipticConsequences] [Fact HypoellipticLowerOrderPerturbation]
    [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionFiniteIndex] [Fact LevelCompletionGlobalAxioms] [Fact IndexStability] [Fact IndexCalculus] [Fact ApproximableIsClosedIdeal]
    [Fact ThickeningCompletionFiniteIndexProperties] : Fact ThickeningCompletionSmoothValues := ⟨thickeningCompletionSmoothValues_holds⟩

end MonopoleEquations
