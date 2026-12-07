import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedPerturbationEquivariance
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale ThickeningData
namespace CompletedScaleRegularity

variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSystem SX SY SL SA ST) {k : ℕ} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
  [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SmoothLiftCalculus] [Fact ApproximableIsClosedIdeal] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms]
  [Fact LevelCompletionLocalSlice] [Fact EllipticRegularityBootstrap]

theorem exists_action_eq_toCompletedLevel_of_zero (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (σ : ℝ → SX → SY)
    (hl : 𝒮.configScale.ExtendsSmoothly 𝒮.equationScale σ) (heq : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, σ t (𝒮.gaugeAction t g u) = 𝒮.equationRep g (σ t u))
    (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) (hx : (t, x) ∈ 𝒢.domain) (h0 : 𝒢.fieldEquation t x + completedPerturbation 𝒮 k σ t x = 0) :
    ∃ γ u, 𝒢.action t γ x = 𝒮.configScale.toCompletedLevel (k + 1) u := by
  have hPre := (Fact.out : LevelCompletionGlobalAxioms) _ _ _ _ _ 𝒮 hV k hk J G 𝒢 val hR
  have hVal := (Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ 𝒮 hV k hk J G 𝒢 val hR
  have hlevelSlice := (Fact.out : LevelCompletionLocalSlice) _ _ _ _ _ 𝒮 hV k hk J G 𝒢 val hR
  have hP := isEquivariantPerturbation_completedPerturbation 𝒮 hV hk hR σ hl heq
  have hlift := ((Fact.out : SmoothLiftCalculus) SX 𝒮.configScale SY 𝒮.equationScale SY 𝒮.equationScale SY 𝒮.equationScale).1 σ hl
  rw [hR.domain_eq] at hx
  obtain ⟨w, ξ, -, -, hδ⟩ := hlevelSlice.1 t x hx.2.1 1 one_pos
  obtain ⟨x1, hx1⟩ : ∃ x1, 𝒢.action t (𝒢.expMap ξ) x = x1 := ⟨_, rfl⟩
  rw [hx1] at hδ
  have hF1 : 𝒢.fieldEquation t x1 + completedPerturbation 𝒮 k σ t x1 = 0 := by
    rw [← hx1, hPre.fieldEquation_action, hP.apply_action_eq t x _ (mem_univ _), ← map_add, h0, map_zero]
  let g : ∀ m, 𝒮.configScale.CompletedLevel m → 𝒮.equationScale.CompletedLevel m := fun m y => -𝒮.configScale.smoothExtension 𝒮.equationScale m σ t y
  have hg : ∀ m, 8 ≤ m → ∀ y, 𝒮.equationScale.inclusion (m + 1) m (g (m + 1) y) = g m (𝒮.configScale.inclusion (m + 1) m y) := by
    intro m hm y
    simp only [g, map_neg]
    rw [(hlift m hm).2.2 t y]
  have hBE : PerturbedZeroSliceEquations 𝒮 t w g k x1 := by
    constructor
    · have e := hF1
      rw [hR.fieldEquation_eq] at e
      unfold completedPerturbation at e
      simp only [g, map_sub, map_neg, inclusion_toCompletedLevel _ (Nat.le_succ k)]
      linear_combination (norm := module) e
    · have hδeq := (hVal.2.2.2.2 t w).2.2.2.2.2.2
      rw [hδeq, map_sub, sub_eq_zero] at hδ
      rw [hδ, continuousExtension_toCompletedLevel _ _ _ (isBoundedLinear_sliceOperator hV t w k hk) w]
  obtain ⟨u, hu⟩ := exists_toCompletedLevel_eq_of_perturbedZeroSliceEquations hV t w g hg k hk x1 hBE
  exact ⟨𝒢.expMap ξ, u, hx1.trans hu.symm⟩

end CompletedScaleRegularity
end MonopoleEquations
