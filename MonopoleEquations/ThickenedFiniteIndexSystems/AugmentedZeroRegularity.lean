import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningAugmentation
import MonopoleEquations.ThickenedFiniteIndexSystems.AugmentedEquationRegularityGain
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace AugmentedZeroRegularity
open InnerProductScale CompletedScaleBilinearExtension ThickeningData

variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N q : ℕ}

theorem augment_fieldEquation_eq_zero_iff {k : ℕ} {G : Type} [Group G] (𝒮 : ScaledGaugeSystem SX SY SL SA ST)
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (Θ : ThickeningData SX SY SA SW SP N)
    (T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)) (σ : ℝ → SX → SY)
    (κ : ℝ → SX → RealCoordinateSpace q) (ix : Fin q → Fin N) (O₁ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1))
    (ζ : Θ.ExtendedLevel k) :
    (T.augment (Θ.constraintProjection k ix)).fieldEquation (𝒢.perturbAndAugment (completedPerturbation 𝒮 k σ) (𝒮.configScale.smoothExtensionInto (k + 1) κ) O₁) t (x, ζ) = 0 ↔
      (𝒢.fieldEquation t x + completedPerturbation 𝒮 k σ t x - T.perturbation t x ζ = 0 ∧ 𝒮.configScale.smoothExtensionInto (k + 1) κ t x - Θ.constraintProjection k ix ζ = 0) ∧
        T.kernelOperator t x ζ = 0 := by
  simp only [EquivariantKernelBundle.fieldEquation, EquivariantKernelBundle.augment, ParametrizedGaugeSystem.perturbAndAugment, ContinuousLinearMap.prod_apply, Prod.mk_sub_mk,
    Prod.mk_eq_zero]

theorem exists_toCompletedLevel_eq_of_fieldEquation_eq_zero (hS : ContinuousExtensionProperties) (hI : InclusionProperties) (hL : SmoothLiftCalculus) (hB : EllipticRegularityBootstrap) (hSV : LevelCompletionExtendsSmoothData)
    (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (hV : 𝒮.IsAdmissible) (k : ℕ) (hk : 7 ≤ k) (J : Set ℝ)
    (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G)
    (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (σ : ℝ → SX → SY) (κ : ℝ → SX → RealCoordinateSpace q)
    (hσ : 𝒮.configScale.ExtendsSmoothly 𝒮.equationScale σ) (Θ : ThickeningData SX SY SA SW SP N)
    (hΘ : Θ.IsAdmissible 𝒮) (O₀ O₁ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (ε : ℝ) (r : ℕ)
    (T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T)
    (ix : Fin q → Fin N) (t : ℝ) (c : SX) (x : 𝒮.configScale.CompletedLevel (k + 1)) (ζ : Θ.ExtendedLevel k)
    (hF : (T.augment (Θ.constraintProjection k ix)).fieldEquation (𝒢.perturbAndAugment (completedPerturbation 𝒮 k σ) (𝒮.configScale.smoothExtensionInto (k + 1) κ) O₁) t (x, ζ) = 0)
    (hc : 𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (k + 1) c) (x - 𝒮.configScale.toCompletedLevel (k + 1) c) = 0) :
    ∃ u ξ, 𝒮.configScale.toCompletedLevel (k + 1) u = x ∧ Θ.toExtendedLevel k ξ = ζ := by
  obtain ⟨⟨hF1, -⟩, hP1⟩ := (augment_fieldEquation_eq_zero_iff 𝒮 𝒢 Θ T σ κ ix O₁ t x ζ).1 hF
  obtain ⟨ψ, c', cF⟩ := ζ
  have hSVk := hSV SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR
  have heqX : 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t) x + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) x x =
      Θ.sectionScale.continuousExtension 𝒮.equationScale (k + 1) k Θ.sectionInclusion ψ +
        ∑ i, cF i • 𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) (Θ.thickeningEquationSection i) t x) -
        𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) σ t x) - 𝒮.equationScale.toCompletedLevel k (𝒮.constantTerm t) := by
    have h := sub_eq_zero.1 hF1
    rw [hR.fieldEquation_eq, hT.perturbation_eq] at h
    simp only [completedPerturbation] at h
    rw [← h]; abel
  have heqM : Θ.sectionScale.continuousExtension Θ.targetScale (k + 1) k (Θ.operator.baseOperator t) ψ =
      ∑ i, c' i • Θ.targetScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension Θ.targetScale (k + 1) (Θ.thickeningSection i) t x) -
        𝒮.configScale.bilinearExtension Θ.sectionScale Θ.targetScale (k + 1) (k + 1) k Θ.operator.coupling x ψ := by
    have h := hP1
    rw [hT.kernelOperator_eq] at h
    simp only [AffineFirstOrderOperator.completedOperator, add_apply] at h
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h]
  have hδ : 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t c) x = 𝒮.infinitesimalScale.toCompletedLevel k (𝒮.sliceOperator t c c) := by
    have h := hc
    rw [(hSVk.2.2.2.2 t c).2.2.2.2.2.2, map_sub, continuousExtension_extends hS _ _ (hSVk.2.2.2.2 t c).2.2.2.1] at h
    exact sub_eq_zero.1 h
  obtain ⟨⟨u, hu⟩, ⟨s, hs⟩⟩ := exists_toCompletedLevel_eq_pair_of_bootstrap hS hI 𝒮.configScale Θ.sectionScale hV.config_isAdmissible hΘ.domainScale_isAdmissible k x ψ fun m hm a b ha hb => by
    obtain ⟨a', ha'⟩ := exists_config_inclusion_succ_eq_of_equation_eq hS hI hL hB hV hΘ hk σ hσ t c x ψ cF heqX hδ m hm a b ha hb
    obtain ⟨b', hb'⟩ := exists_section_inclusion_succ_eq_of_operator_eq hS hI hL hΘ hk t x ψ c' heqM m hm a b ha hb
    exact ⟨a', b', ha', hb'⟩
  subst hu hs
  exact ⟨u, (s, c', cF), rfl, rfl⟩

end AugmentedZeroRegularity

theorem extendedThickeningZerosSmooth [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SmoothLiftCalculus] [Fact EllipticRegularityBootstrap] [Fact LevelCompletionExtendsSmoothData]
    [Fact LevelCompletionLocalSlice] [Fact LevelCompletionGlobalAxioms] [Fact ThickeningCompletionFiniteIndexProperties] [Fact CompletedPerturbationIsAdmissible] : ExtendedThickeningZerosSmooth := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J G _ 𝒢 val hR q σ κ hext SW SP _ _ _ _ N Θ hΘ
    O₀ O₁ ε r T hT ix t x ζ hF
  have cl1 := AugmentedZeroRegularity.exists_toCompletedLevel_eq_of_fieldEquation_eq_zero (Fact.out : ContinuousExtensionProperties) (Fact.out : InclusionProperties) (Fact.out : SmoothLiftCalculus)
    (Fact.out : EllipticRegularityBootstrap) (Fact.out : LevelCompletionExtendsSmoothData) 𝒮 hV k hk J G 𝒢 val hR σ κ hext.perturbation_extendsSmoothly Θ hΘ O₀ O₁ ε r T hT ix t
  refine ⟨fun c hc => cl1 c x ζ hF hc, fun hΩ => ?_⟩
  have hinv : (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible := by
    rw [hR.domain_eq] at hΩ; exact hΩ.2.1
  obtain ⟨w, ξ, -, -, hw⟩ :=
    ((Fact.out : LevelCompletionLocalSlice) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR).1 t x hinv 1 one_pos
  have hPre := (Fact.out : LevelCompletionGlobalAxioms) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR
  have hEP := (Fact.out : CompletedPerturbationIsAdmissible) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR q σ κ hext
  have hFr := ((Fact.out : ThickeningCompletionFiniteIndexProperties) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR SW SP N Θ hΘ O₀ ε r T hT).2.2.2.2.2
    t x (𝒢.expMap ξ) ζ
  obtain ⟨⟨h1, h3⟩, h2⟩ := (AugmentedZeroRegularity.augment_fieldEquation_eq_zero_iff 𝒮 𝒢 Θ T σ κ ix O₁ t x ζ).1 hF
  have hsl : Θ.constraintProjection k ix (T.extensionAction (𝒢.expMap ξ) ζ) = Θ.constraintProjection k ix ζ := by
    simp only [ThickeningData.constraintProjection, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', hT.extensionAction_eq]
  have hF' := (AugmentedZeroRegularity.augment_fieldEquation_eq_zero_iff 𝒮 𝒢 Θ T σ κ ix O₁ t (𝒢.action t (𝒢.expMap ξ) x) (T.extensionAction (𝒢.expMap ξ) ζ)).2
    ⟨⟨by rw [hPre.fieldEquation_action, (hEP.1).apply_action_eq t x _ (Set.mem_univ _), hFr.2.1, ← map_add, ← map_sub, h1, map_zero],
      by rw [hEP.2.2.1, hsl, h3]⟩, by rw [hFr.1, h2, map_zero]⟩
  obtain ⟨u, ξ', hu, hξ⟩ := cl1 w _ _ hF' hw
  exact ⟨𝒢.expMap ξ, u, ξ', hu.symm, hξ.symm⟩

instance instFactExtendedThickeningZerosSmooth
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SmoothLiftCalculus] [Fact EllipticRegularityBootstrap] [Fact LevelCompletionExtendsSmoothData]
    [Fact LevelCompletionLocalSlice] [Fact LevelCompletionGlobalAxioms] [Fact ThickeningCompletionFiniteIndexProperties] [Fact CompletedPerturbationIsAdmissible] : Fact ExtendedThickeningZerosSmooth := ⟨extendedThickeningZerosSmooth⟩

end MonopoleEquations
