import MonopoleEquations.LinearizationLimits.LinearizedEquationSmoothness
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace WordCombinationLinearity

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem linearizedFieldEquations_add_smul (hDG : DeformationOperatorGlobalProperties) (hMS : IntegralPropertiesHold) (hCA : HasSmoothSectionCalculus) (hκP : B.positiveActionCocycle.IsOrthogonalCocycle) (hP : P.IsQuaternionicUnitary)
    (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (τ : GaugeFactor r s → ℝ) (hx : p.extension.IsAdmissible P)
    (hc : M.IsSmoothConfigurationSection z.configuration) (K : Fin p.numWords → (B.configCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections))
    (hK : ∀ i u, (K i u).1 = M.wordValueDeriv p.shift z.configuration u.1 (p.word i)) {u u' : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : u ∈ B.configCocycle.smoothSections)
    (hu' : u' ∈ B.configCocycle.smoothSections) (ξ ξ' : ThickenedTargetSpace 𝒜 V p.numWords) (k : ℝ) :
    𝒜.EqOnTargets (z.linearizedFieldEquations M τ (u + k • u') (ξ + k • ξ')) (z.linearizedFieldEquations M τ u ξ + k • z.linearizedFieldEquations M τ u' ξ') := by
  obtain ⟨-, -, -, -, -, -, hXI, -, -⟩ := hDG r s V X P 𝒜 B M hP
  intro a x hxa
  have hdu := differentiableAt_of_contDiffOn_isOpen (𝒜.chart a).open_target (hu.1.1 a) hxa
  have hdu' := differentiableAt_of_contDiffOn_isOpen (𝒜.chart a).open_target (hu'.1.1 a) hxa
  have hdn := blockSqNormsDeriv_add_smul hMS hCA hκP hx M z.configuration hc.1.isSmoothSection ((hXI u).1 hu.1).2 ((hXI u').1 hu'.1).2 k
  have hdw := weightDeriv_add_smul_of_blockSqNormsDeriv M z.configuration k hdn
  simp only [StabilizedConfiguration.linearizedFieldEquations]
  rw [curvatureEquationDeriv_add_smul M z.configuration τ k hdw a x (differentiableAt_directSum_fst hdu) (differentiableAt_directSum_fst hdu'), wordCombinationDeriv_add_smul M p z.configuration K hK z.curvatureParameter hu hu' k]
  simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, wordCombination_add_smul,
    WithLp.add_snd, WithLp.smul_snd, WithLp.add_fst, WithLp.smul_fst, PiLp.add_apply, PiLp.smul_apply,
    map_add, map_smul, add_apply, smul_apply, Finset.sum_add_distrib,
    chiralOperator_add_smul P _ _ k (differentiableAt_directSum_snd hdu) (differentiableAt_directSum_snd hdu'), orthogonalSumMk_add_smul, StabilizedConfiguration.linearizedFieldEquations]
  congr 1
  · module
  · rw [← Finset.smul_sum]
    module

theorem linearizedAdjointEquation_add_smul (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (K : Fin p.numWords → (B.configCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections))
    (hK : ∀ i u, (K i u).1 = M.wordValueDeriv p.shift z.configuration u.1 (p.word i)) {u u' : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : u ∈ B.configCocycle.smoothSections)
    (hu' : u' ∈ B.configCocycle.smoothSections) {ξ ξ' : ThickenedTargetSpace 𝒜 V p.numWords} (hξ : ξ.1 ∈ B.negativeActionCocycle.smoothSections) (hξ' : ξ'.1 ∈ B.negativeActionCocycle.smoothSections) (k : ℝ) :
    𝒜.EqOnTargets (z.linearizedAdjointEquation M (u + k • u') (ξ + k • ξ')) (z.linearizedAdjointEquation M u ξ + k • z.linearizedAdjointEquation M u' ξ') := by
  intro a x hxa
  have hdξ := differentiableAt_of_contDiffOn_isOpen (𝒜.chart a).open_target (hξ.1.1 a) hxa
  have hdξ' := differentiableAt_of_contDiffOn_isOpen (𝒜.chart a).open_target (hξ'.1.1 a) hxa
  have e : (ξ + k • ξ').1 a = fun y => ξ.1 a y + k • ξ'.1 a y := rfl
  simp only [StabilizedConfiguration.linearizedAdjointEquation]
  rw [e, chiralOperatorAdjoint_add_smul P _ _ k hdξ hdξ', wordCombinationDeriv_add_smul M p z.configuration K hK z.spinorParameter hu hu' k]
  simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, wordCombination_add_smul,
    WithLp.add_fst, WithLp.smul_fst, PiLp.add_apply, PiLp.smul_apply,
    map_add, map_smul, add_apply, smul_apply, Finset.sum_add_distrib, StabilizedConfiguration.linearizedAdjointEquation]
  rw [← Finset.smul_sum]
  module

end
end WordCombinationLinearity
end MonopoleEquations
