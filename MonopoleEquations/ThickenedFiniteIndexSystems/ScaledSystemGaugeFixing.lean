import MonopoleEquations.ThickenedFiniteIndexSystems.GaugeFixingSliceMap
import MonopoleEquations.ThickenedFiniteIndexSystems.GaugeFixingInvertibilityAlongOrbit
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations

theorem levelCompletionLocalSlice_of_axioms [Fact ContinuousExtensionProperties] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms] [Fact EllipticRegularityBootstrap] [Fact LevelCompletionGaugeRegularity] :
    LevelCompletionLocalSlice := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J G _ 𝒢 val hR
  have hP : 𝒢.SatisfiesGlobalAxioms := (Fact.out : LevelCompletionGlobalAxioms) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR
  have c1 : ∀ t x, (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible → ∀ ε > 0, ∃ (w : SX) (ξ : 𝒮.infinitesimalScale.CompletedLevel (k + 2)),
      ‖ξ‖ < ε ∧ ‖𝒮.configScale.toCompletedLevel (k + 1) w - x‖ < ε ∧
      𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (k + 1) w) (𝒢.action t (𝒢.expMap ξ) x - 𝒮.configScale.toCompletedLevel (k + 1) w) = 0 := by
    intro t x hinv ε hε
    obtain ⟨ε', hε', hloc⟩ := LocalGaugeFixingGaugeAlgebraTarget.exists_expMap_gaugeFixing_eq_zero_of_near hP t x hinv ε hε
    obtain ⟨-, -, hd, -⟩ := (Fact.out : ContinuousExtensionProperties) SX 𝒮.configScale SX 𝒮.configScale (k + 1) (k + 1)
    obtain ⟨w, hw⟩ := hd.exists_dist_lt x (lt_min hε hε')
    have hw' : ‖𝒮.configScale.toCompletedLevel (k + 1) w - x‖ < min ε ε' := by rwa [← dist_eq_norm, dist_comm]
    obtain ⟨ξ, hξ, he⟩ := hloc (𝒮.configScale.toCompletedLevel (k + 1) w) (hw'.trans_le (min_le_right _ _))
    exact ⟨w, ξ, hξ, hw'.trans_le (min_le_left _ _), he⟩
  refine ⟨c1, ?_⟩
  rintro ⟨t, x⟩ ⟨hΩ, hF⟩
  have hΩ' := hΩ
  rw [hR.domain_eq] at hΩ'
  obtain ⟨w, ξ, -, -, he⟩ := c1 t x hΩ'.2.1 1 one_pos
  have hVal := ((Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR).2.2.2.2
  obtain ⟨-, -, -, hinjY, -⟩ := (Fact.out : ContinuousExtensionProperties) SY 𝒮.equationScale SY 𝒮.equationScale k k
  obtain ⟨-, -, -, -, -, -, -, hext, -⟩ := (Fact.out : ContinuousExtensionProperties) SX 𝒮.configScale SL 𝒮.infinitesimalScale (k + 1) k
  set x' := 𝒢.action t (𝒢.expMap ξ) x with hx'
  have hF' : 𝒢.fieldEquation t x' = 0 := by rw [hx', hP.fieldEquation_action, hF, map_zero]
  have hδ : 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t w) x' = 𝒮.infinitesimalScale.toCompletedLevel k (𝒮.sliceOperator t w w) := by
    rw [(hVal t w).2.2.2.2.2.2, map_sub, hext _ (hVal t w).2.2.2.1, sub_eq_zero] at he
    exact he
  have hFeq : 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t) x' + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) x' x' =
      𝒮.equationScale.toCompletedLevel k (-𝒮.constantTerm t) := by
    rw [hR.fieldEquation_eq, add_assoc] at hF'
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_right hF'
  obtain ⟨u, hu⟩ := ((Fact.out : EllipticRegularityBootstrap) SX SY SL SA ST 𝒮 hV k hk J).2.1 t w x' (-𝒮.constantTerm t)
    (𝒮.sliceOperator t w w) hFeq hδ
  refine ⟨𝒢.expMap ξ, u, hu.symm, ?_, ?_⟩
  · have h1 := (hVal t u).1
    rw [hu, hF', ← map_zero (𝒮.equationScale.toCompletedLevel k)] at h1
    exact (hinjY h1).symm
  · have hm : (t, 𝒮.configScale.toCompletedLevel (k + 1) u) ∈ 𝒢.domain := by
      rw [hu]; exact LocalGaugeFixingGaugeAlgebraTarget.mem_domain_action_of_mem hP J hR.domain_eq t x (𝒢.expMap ξ) hΩ
    exact (((Fact.out : LevelCompletionGaugeRegularity) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR).2 t u).1 hm |>.2

instance instFactScaledSystemGaugeFixing
    [Fact ContinuousExtensionProperties] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms] [Fact EllipticRegularityBootstrap] [Fact LevelCompletionGaugeRegularity] :
    Fact LevelCompletionLocalSlice := ⟨levelCompletionLocalSlice_of_axioms⟩

end MonopoleEquations
