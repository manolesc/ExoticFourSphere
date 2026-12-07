import MonopoleEquations.LinearizationLimits.ChiralOperatorLinearity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace WordCombinationLinearity

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem wordCombinationDeriv_mem_smoothSections (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (c : Configuration 𝒜 r s V) (K : Fin p.numWords → (B.configCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections))
    (hK : ∀ i u, (K i u).1 = M.wordValueDeriv p.shift c u.1 (p.word i)) (γ : StandardInnerSpace p.numWords) {u : 𝒜.LocalFamily (ConfigurationFibre r s V)}
    (hu : u ∈ B.configCocycle.smoothSections) : p.wordCombinationDeriv M c γ u ∈ B.positiveFieldCocycle.smoothSections := by
  have e : p.wordCombinationDeriv M c γ u = _ := wordCombinationDeriv_eq_sum_smul M p c K hK γ ⟨u, hu⟩
  rw [e]
  exact Submodule.coe_mem _

theorem isSmoothSection_linearizedFieldEquations (hDG : DeformationOperatorGlobalProperties) (hVS : WordValuesAreSections) (hMA : HasSmoothOperations) (hCA : HasSmoothSectionCalculus) (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B)
    (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (τ : GaugeFactor r s → ℝ) (hp : p.IsAdmissible B) (hx : p.extension.IsAdmissible P)
    (hc : M.IsSmoothConfigurationSection z.configuration) (K : Fin p.numWords → (B.configCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections))
    (hK : ∀ i u, (K i u).1 = M.wordValueDeriv p.shift z.configuration u.1 (p.word i)) {u : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : u ∈ B.configCocycle.smoothSections)
    {ξ : ThickenedTargetSpace 𝒜 V p.numWords} (hξ : ξ.1 ∈ B.negativeActionCocycle.smoothSections) : B.equationCocycle.IsSmoothSection (z.linearizedFieldEquations M τ u ξ) := by
  obtain ⟨-, -, -, -, hWpI, -, -, hYI, -⟩ := hDG r s V X P 𝒜 B M hP
  have hS := hCA M.frameGeometry (B.selfDualCocycle B.adjointCocycle) (B.selfDualCocycle B.adjointCocycle)
  have hMM := hCA M.frameGeometry B.negativeActionCocycle B.negativeActionCocycle
  have hdU := (hWpI _).1 (wordCombinationDeriv_mem_smoothSections M p z.configuration K hK z.curvatureParameter hu).1
  have hU := (hWpI _).1 ((hVS r s V X P 𝒜 B M hP p.shift z.configuration hp.1 hc).2 p rfl hp ξ.2.2).1
  rw [hYI]
  exact ⟨hS.isSmoothSection_sub (hS.isSmoothSection_sub (isSmoothSection_curvatureEquationDeriv hDG hMA hCA hP hx M z.configuration hc.1 τ hu.1) hdU.2.2) hU.2.2,
    hMM.isSmoothSection_sub (isSmoothSection_chiralOperator_add_sum_action hMA hCA hP M z.configuration hc.1 hu.1) hξ.1⟩

theorem isSmoothSection_linearizedAdjointEquation (hDG : DeformationOperatorGlobalProperties) (hVS : WordValuesAreSections) (hMA : HasSmoothOperations) (hCA : HasSmoothSectionCalculus) (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B)
    (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (hp : p.IsAdmissible B)
    (hc : M.IsSmoothConfigurationSection z.configuration) (K : Fin p.numWords → (B.configCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections))
    (hK : ∀ i u, (K i u).1 = M.wordValueDeriv p.shift z.configuration u.1 (p.word i)) {u : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : u ∈ B.configCocycle.smoothSections)
    {ξ : ThickenedTargetSpace 𝒜 V p.numWords} (hξ : ξ.1 ∈ B.negativeActionCocycle.smoothSections) : B.positiveActionCocycle.IsSmoothSection (z.linearizedAdjointEquation M u ξ) := by
  obtain ⟨-, -, -, -, hWpI, -, -, -, -⟩ := hDG r s V X P 𝒜 B M hP
  have hA := hMA M 1 hP
  have hPP := hCA M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle
  have hdU := (hWpI _).1 (wordCombinationDeriv_mem_smoothSections M p z.configuration K hK z.spinorParameter hu).1
  have hU := (hWpI _).1 ((hVS r s V X P 𝒜 B M hP p.shift z.configuration hp.1 hc).2 p rfl hp ξ.2.1).1
  exact hPP.isSmoothSection_sub (hPP.isSmoothSection_sub (hPP.isSmoothSection_sub (hA.isSmoothSection_chiralSpinorDeriv hc.1.isConnection hξ.1) (isSmoothSection_sum_action_chiralOperator hDG hMA hCA hP M z.configuration hc.1 hu.1))
    hdU.1) hU.1

theorem surjective_of_surjective_reduced (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (M : CompatibleMetric B) (τ : GaugeFactor r s → ℝ) (hp : p.IsAdmissible B) :
    z.LinearizedFieldEquationsSurjective M τ → z.LinearizationSurjective M τ := by
  intro h y hy hh hh' kk
  obtain ⟨u, hu, ξ, hξ, hY, hH⟩ := h y hy hh hh'
  have key : ∃ γ' : StandardInnerSpace p.numWords, (∀ j, γ' (p.constraintIndex j) =
      fderiv ℝ p.extension.constraint (p.extension.blockSqNorms M z.configuration) (p.extension.blockSqNormsDeriv M z.configuration u) j - kk j) ∧ ∀ i, γ' i ≠ ξ.2.2 i → p.word i = .field := by
    classical
    refine ⟨WithLp.toLp 2 fun i => if hi : ∃ j, p.constraintIndex j = i then
      fderiv ℝ p.extension.constraint (p.extension.blockSqNorms M z.configuration) (p.extension.blockSqNormsDeriv M z.configuration u) hi.choose - kk hi.choose else ξ.2.2 i,
      fun j => ?_, fun i hi => ?_⟩
    · have hex : ∃ j', p.constraintIndex j' = p.constraintIndex j := ⟨j, rfl⟩
      have hj : hex.choose = j := hp.2.2.1 hex.choose_spec
      simp only [dif_pos hex, hj]
    · by_cases hex : ∃ j, p.constraintIndex j = i
      · obtain ⟨j, rfl⟩ := hex
        exact hp.2.2.2 j
      · exact absurd (by simp only [dif_neg hex]) hi
  obtain ⟨γ', hγ1, hγ2⟩ := key
  refine ⟨u, hu, (ξ.1, ξ.2.1, γ'), hξ, fun a x hx => ?_, hH, ?_⟩
  · rw [← hY a hx]
    have e := wordCombination_snd_congr_of_phi p M z.configuration γ' ξ.2.2 hγ2 a x
    simp only [StabilizedConfiguration.linearizedFieldEquations, e]
  · funext j
    simp only [StabilizedConfiguration.linearizedConstraints, hγ1]
    ring

end
end WordCombinationLinearity
end MonopoleEquations
