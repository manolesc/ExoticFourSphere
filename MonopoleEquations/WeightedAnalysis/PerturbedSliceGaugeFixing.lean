import MonopoleEquations.WeightedAnalysis.GaugeFixedZeroSmoothness
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace GaugeFixedZeroRegularity

variable {SX SY SL SV SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST] {𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G} {val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)}
  {n : ℕ} {N : Fin n → ℝ → SX → SY} {DN : Fin n → ℝ → SX → SX →ₗ[ℝ] SY} {O : Set SX}

lemma mem_zeroSet_perturbedSystem_iff (t : ℝ) (l : RealCoordinateSpace n) (y : 𝒮.configScale.CompletedLevel (7 + 1)) :
    (t, y) ∈ (𝒮.perturbedSystem N O 𝒢 l).zeroSet ↔
      ((t, y) ∈ 𝒢.domain ∩ 𝒮.completedDomain O ∧ 𝒢.fieldEquation t y - ∑ j, l j • 𝒮.completedPerturbation (N j) t y = 0) := Iff.rfl

variable [Fact ContinuousExtensionProperties] [Fact SliceCompletionValues] [Fact SliceCompletionSmoothGauge] [Fact PerturbationExtendsToCompletion]

lemma mk_toCompletedLevel_mem_zeroSet_perturbedSystem_iff (hV : 𝒮.IsWellPosed) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (hJ : IsOpen J)
    (hN : ∀ j, 𝒮.IsEquivariantPerturbation (N j) (DN j)) (hO : 𝒮.IsInvariantOpenDomain O) (l : RealCoordinateSpace n) (t : ℝ) (u : SX) :
    (t, 𝒮.configScale.toCompletedLevel (7 + 1) u) ∈ (𝒮.perturbedSystem N O 𝒢 l).zeroSet ↔ t ∈ J ∧ 𝒮.IsIrreducible t u ∧ 𝒮.IsPerturbedZero N O t l u := by
  have hext := (Fact.out : PerturbationExtendsToCompletion) SX SY SL SV SA ST 𝒮 hV J G 𝒢 val hR hJ
  have hΩ := ((Fact.out : SliceCompletionSmoothGauge) SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR).2 t u
  have hF := (((Fact.out : SliceCompletionValues) SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR).2.2.2.2 t u).1
  have hdom := ((hext.2 O hO).2 t u)
  have hp : ∀ j, 𝒮.completedPerturbation (N j) t (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.equationScale.toCompletedLevel 7 (N j t u) :=
    fun j => (hext.1 (N j) (DN j) (hN j)).2.1 t u
  have heq : 𝒢.fieldEquation t (𝒮.configScale.toCompletedLevel (7 + 1) u) - ∑ j, l j • 𝒮.completedPerturbation (N j) t (𝒮.configScale.toCompletedLevel (7 + 1) u) = 0 ↔
      𝒮.equation t u = ∑ j, l j • N j t u := by
    simp only [hF, hp, ← map_smul, ← map_sum, ← map_sub]
    rw [map_eq_zero_iff _ (toCompletedLevel_injective _ _), sub_eq_zero]
  rw [mem_zeroSet_perturbedSystem_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨hJt, hI⟩ := hΩ.1 h1
    exact ⟨hJt, hI, hdom.1 h2, heq.1 h3⟩
  · rintro ⟨hJt, hI, h2, h3⟩
    exact ⟨⟨hΩ.2 ⟨hJt, hI⟩, hdom.2 h2⟩, heq.2 h3⟩

variable [Fact InclusionProperties] [Fact SliceSystemBootstrap] [Fact SliceCompletionGlobalAxioms] [Fact SliceCompletionGaugeFixing] [Fact SliceCompletionAdmissible]

lemma exists_action_eq_toCompletedLevel_of_mem_zeroSet (hV : 𝒮.IsWellPosed) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (hJ : IsOpen J)
    (hN : ∀ j, 𝒮.IsEquivariantPerturbation (N j) (DN j)) (hO : 𝒮.IsInvariantOpenDomain O) (l : RealCoordinateSpace n) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (7 + 1))
    (hx : (t, x) ∈ (𝒮.perturbedSystem N O 𝒢 l).zeroSet) : ∃ γ u, 𝒢.action t γ x = 𝒮.configScale.toCompletedLevel (7 + 1) u ∧
      (t, 𝒮.configScale.toCompletedLevel (7 + 1) u) ∈ (𝒮.perturbedSystem N O 𝒢 l).zeroSet := by
  have hext := (Fact.out : PerturbationExtendsToCompletion) SX SY SL SV SA ST 𝒮 hV J G 𝒢 val hR hJ
  have hPre := (Fact.out : SliceCompletionGlobalAxioms) SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have hVal := (Fact.out : SliceCompletionValues) SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have hgf := (Fact.out : SliceCompletionGaugeFixing) SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have hGV := ((Fact.out : SliceCompletionAdmissible) SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR).2 hJ
  rw [mem_zeroSet_perturbedSystem_iff] at hx
  obtain ⟨⟨hΩx, hdx⟩, hFx⟩ := hx
  have hΩ' := hΩx
  rw [hR.domain_eq] at hΩ'
  obtain ⟨w, ξ, -, -, hδ⟩ := hgf.1 t x hΩ'.2.1 1 one_pos
  set x1 := 𝒢.action t (𝒢.expMap ξ) x with hx1
  have hF1 : 𝒢.fieldEquation t x1 - ∑ j, l j • 𝒮.completedPerturbation (N j) t x1 = 0 := by
    have e2 : ∀ j, 𝒮.completedPerturbation (N j) t x1 = 𝒢.equationAction (𝒢.expMap ξ) (𝒮.completedPerturbation (N j) t x) :=
      fun j => (hext.1 (N j) (DN j) (hN j)).1.apply_action_eq t x (𝒢.expMap ξ) (mem_univ _)
    rw [hx1, hPre.fieldEquation_action]
    simp only [← hx1, e2, ← map_smul, ← map_sum, ← map_sub, hFx, map_zero]
  have hmem : (t, x1) ∈ (𝒮.perturbedSystem N O 𝒢 l).zeroSet :=
    (mem_zeroSet_perturbedSystem_iff t l x1).2 ⟨⟨hGV.act_mem_domain t x _ hΩx, (hext.2 O hO).1.2 t x _ hdx⟩, hF1⟩
  let g : ∀ m, 𝒮.configScale.CompletedLevel m → 𝒮.equationScale.CompletedLevel m := fun m y => ∑ j, l j • 𝒮.configScale.smoothExtension 𝒮.equationScale m (N j) t y
  have hg : ∀ m, 8 ≤ m → ∀ y, 𝒮.equationScale.inclusion (m + 1) m (g (m + 1) y) = g m (𝒮.configScale.inclusion (m + 1) m y) := by
    intro m hm y
    simp only [g, map_sum, map_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [inclusion_smoothExtension_succ _ _ _ (hN j).extendsSmoothly m hm]
  have hBE : IsGaugeFixedPerturbedZero 𝒮 t w g 7 x1 := by
    constructor
    · have e1 : 𝒮.equationScale.inclusion (7 + 1) 7 (g (7 + 1) x1 - 𝒮.equationScale.toCompletedLevel (7 + 1) (𝒮.equationConst t)) =
          ∑ j, l j • 𝒮.completedPerturbation (N j) t x1 - 𝒮.equationScale.toCompletedLevel 7 (𝒮.equationConst t) := by
        simp only [g, map_sub, map_sum, map_smul, inclusion_toCompletedLevel _ (Nat.le_succ 7)]
        rfl
      rw [e1]
      rw [hR.fieldEquation_eq] at hF1
      rw [← sub_eq_zero, ← hF1]
      abel
    · have hδeq := (hVal.2.2.2.2 t w).2.2.2.2.2.2
      have e1 : 𝒮.configScale.continuousExtension 𝒮.sliceScale (7 + 1) 7 (𝒮.gaugeFixing t w) (x1 - 𝒮.configScale.toCompletedLevel (7 + 1) w) = 0 := by
        rw [← hδeq]; exact hδ
      rw [map_sub, sub_eq_zero] at e1
      exact e1.trans (continuousExtension_toCompletedLevel _ _ _ (isBoundedLinear_gaugeFixing hV t w 7 le_rfl) w)
  obtain ⟨u, hu⟩ := exists_toCompletedLevel_eq_of_isGaugeFixedPerturbedZero hV t w g hg x1 hBE
  exact ⟨𝒢.expMap ξ, u, hu.symm, hu ▸ hmem⟩

end GaugeFixedZeroRegularity
open GaugeFixedZeroRegularity

theorem perturbedZeroSmoothModGauge_holds [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SliceCompletionValues] [Fact SliceCompletionSmoothGauge] [Fact SliceCompletionGlobalAxioms]
    [Fact SliceCompletionGaugeFixing] [Fact SliceSystemBootstrap] [Fact SliceCompletionAdmissible] [Fact PerturbationExtendsToCompletion] : PerturbedZeroSmoothModGauge := by
  intro SX SY SL SV SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hV J G _ 𝒢 val hR hJ n N DN O hN hO l t
  exact ⟨fun u => mk_toCompletedLevel_mem_zeroSet_perturbedSystem_iff hV hR hJ hN hO l t u, fun x hx => exists_action_eq_toCompletedLevel_of_mem_zeroSet hV hR hJ hN hO l t x hx⟩

instance instFactPerturbedSliceGaugeFixing
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SliceCompletionValues] [Fact SliceCompletionSmoothGauge] [Fact SliceCompletionGlobalAxioms]
    [Fact SliceCompletionGaugeFixing] [Fact SliceSystemBootstrap] [Fact SliceCompletionAdmissible] [Fact PerturbationExtendsToCompletion] : Fact PerturbedZeroSmoothModGauge := ⟨perturbedZeroSmoothModGauge_holds⟩

end MonopoleEquations
