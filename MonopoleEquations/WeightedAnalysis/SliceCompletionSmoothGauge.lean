import MonopoleEquations.WeightedAnalysis.GaugeEquivalenceRegularity
open scoped Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeRegularitySeparateTarget
open InnerProductScale

variable {SX SY SL SW SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST) {k : ℕ} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}

theorem gaugeFixing_comp_infinitesimalAction_isInvertible_iff [Fact ContinuousExtensionProperties] [Fact SliceCompletionValues] [Fact HypoellipticConsequences] (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k)
    (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (u : SX) :
    (𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (k + 1) u) ∘L 𝒢.infinitesimalAction t (𝒮.configScale.toCompletedLevel (k + 1) u)).IsInvertible ↔
      Function.Injective (𝒮.infinitesimalAction t u) := by
  have hV' := (Fact.out : SliceCompletionValues) SX SY SL SW SA ST 𝒮 hV k hk J G 𝒢 val hR
  obtain ⟨-, hBd, -, hBδ, hd, -, hδ⟩ := hV'.2.2.2.2 t u
  rw [hd, hδ, ← continuousExtension_comp _ _ _ hBd hBδ]
  obtain ⟨hlap, hind, hker⟩ := hV.hasEllipticRegularity_gaugeFixing_comp_infinitesimalAction t u
  obtain ⟨-, -, hfc, hinv, -⟩ := (Fact.out : HypoellipticConsequences) SL 𝒮.infinitesimalScale SW 𝒮.sliceScale 2 _ hV.isAdmissible_infinitesimalGauge hV.isAdmissible_gaugeFixing hlap
  rw [hinv k]
  constructor
  · intro hb
    rw [← LinearMap.ker_eq_bot, ← hker, LinearMap.ker_eq_bot]
    exact hb.1
  · intro hi
    have hP : LinearMap.ker (𝒮.gaugeFixing t u ∘ₗ 𝒮.infinitesimalAction t u) = ⊥ := by rw [hker, LinearMap.ker_eq_bot]; exact hi
    refine ⟨LinearMap.ker_eq_bot.1 hP, ?_⟩
    rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
    unfold InnerProductScale.algebraicIndex at hind
    rw [hP, finrank_bot] at hind
    have h0 : Module.finrank ℝ (SW ⧸ LinearMap.range (𝒮.gaugeFixing t u ∘ₗ 𝒮.infinitesimalAction t u)) = 0 := by omega
    exact Module.finrank_zero_iff.1 h0

theorem stabilizer_actsTrivially_iff [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SliceCompletionValues] (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k)
    (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (u : SX) :
    (∀ γ, 𝒢.action t γ (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) u → 𝒢.ActsTrivially γ) ↔
      ∀ g ∈ 𝒮.gaugeGroup, 𝒮.gaugeAct t g u = u → 𝒮.ActsTrivially g := by
  have hV' := (Fact.out : SliceCompletionValues) SX SY SL SW SA ST 𝒮 hV k hk J G 𝒢 val hR
  constructor
  · intro H g hg hgu
    obtain ⟨γ, hγ⟩ := hV'.1 g hg
    obtain ⟨-, hact, -, -, -, htr⟩ := hV'.2.1 g γ hγ
    exact htr.1 (H γ (by rw [hact, hgu]))
  · intro H γ hγ
    obtain ⟨g, hg, hvg, hgu⟩ := exists_mem_gaugeGroup_of_action_eq 𝒮 hV hk hR t γ u u hγ
    obtain ⟨-, -, -, -, -, htr⟩ := hV'.2.1 g γ hvg
    exact htr.2 (H g hg hgu)

end GaugeRegularitySeparateTarget
open GaugeRegularitySeparateTarget

theorem sliceCompletionSmoothGauge_of_hypoellipticConsequences [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SliceCompletionValues] [Fact HypoellipticConsequences] : SliceCompletionSmoothGauge := by
  intro SX SY SL SW SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J G _ 𝒢 val hR
  refine ⟨exists_mem_gaugeGroup_of_action_eq 𝒮 hV hk hR, fun t u => ?_⟩
  rw [hR.domain_eq]
  simp only [Set.mem_ofPred_eq]
  rw [gaugeFixing_comp_infinitesimalAction_isInvertible_iff 𝒮 hV hk hR, stabilizer_actsTrivially_iff 𝒮 hV hk hR]
  unfold ScaledGaugeSliceSystem.IsIrreducible
  tauto

instance instFactSliceCompletionSmoothGauge
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SliceCompletionValues] [Fact HypoellipticConsequences] : Fact SliceCompletionSmoothGauge :=
  ⟨sliceCompletionSmoothGauge_of_hypoellipticConsequences⟩

end MonopoleEquations
