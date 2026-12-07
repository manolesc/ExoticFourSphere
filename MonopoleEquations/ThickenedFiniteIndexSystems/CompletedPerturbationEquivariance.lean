import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedGroupAction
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
  [Fact ContinuousExtensionProperties]

theorem isEquivariantPerturbation_completedPerturbation [Fact SmoothLiftCalculus] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k)
    (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (σ : ℝ → SX → SY) (hl : 𝒮.configScale.ExtendsSmoothly 𝒮.equationScale σ)
    (heq : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, σ t (𝒮.gaugeAction t g u) = 𝒮.equationRep g (σ t u)) :
    𝒢.IsEquivariantPerturbation univ (completedPerturbation 𝒮 k σ) := by
  obtain ⟨⟨hf, hfι⟩, -, -⟩ :=
    ((Fact.out : SmoothLiftCalculus) SX 𝒮.configScale SY 𝒮.equationScale SY 𝒮.equationScale SY 𝒮.equationScale).1 σ hl (k + 1) (by omega)
  have hft : ∀ t, ContDiff ℝ ∞ (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) σ t) := fun t =>
    hf.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨?_, fun t x g _ => ?_, fun t x _ => ?_⟩
  · exact ((𝒮.equationScale.inclusion (k + 1) k).contDiff.comp hf).contDiffOn
  · unfold completedPerturbation
    rw [action_eq_completedAction 𝒮 hR, hR.equationAction_eq]
    refine apply_eq_of_continuous_of_eq_on_toCompletedLevel 𝒮 hR
      (fun p => 𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) σ t (completedAction 𝒮 k t p.1 p.2)))
      (fun p => 𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep p.1
        (𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) σ t p.2))) ?_ ?_ ?_ g x
    · exact (𝒮.equationScale.inclusion (k + 1) k).continuous.comp ((hft t).continuous.comp
        ((continuous_completedAction 𝒮 hV).comp (continuous_const.prodMk continuous_id)))
    · exact (continuous_const.clm_apply continuous_fst).clm_apply
        ((𝒮.equationScale.inclusion (k + 1) k).continuous.comp ((hft t).continuous.comp continuous_snd))
    · intro w hw u
      simp only
      rw [completedAction_toCompletedLevel 𝒮 hV hk, hfι, hfι, inclusion_toCompletedLevel _ (Nat.le_succ k), inclusion_toCompletedLevel _ (Nat.le_succ k), heq t w hw u,
        bilinearExtension_toCompletedLevel _ _ _ _ (hV.equationRep_isTameBilinear (k + 2) k (by omega) (by omega)).1]
  · have hd : DifferentiableAt ℝ (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) σ t) x :=
      ((hft t).differentiable (by simp)) x
    have hD : HasFDerivAt (completedPerturbation 𝒮 k σ t)
        ((𝒮.equationScale.inclusion (k + 1) k).comp (fderiv ℝ (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) σ t) x)) x :=
      (𝒮.equationScale.inclusion (k + 1) k).hasFDerivAt.comp x hd.hasFDerivAt
    rw [hD.fderiv]
    have hK : IsFiniteRankLimit (𝒮.equationScale.inclusion (k + 1) k) :=
      ((Fact.out : InclusionProperties) SY 𝒮.equationScale).2.1 hV.equation_isAdmissible.hasCompactEmbedding (k + 1) k (by omega)
    exact ((Fact.out : ApproximableIsClosedIdeal) (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k)).2.2.2.2.2.1 _ _ hK

theorem contDiff_smoothExtensionInto_and_action_invariant [Fact SmoothExtensionClosedUnderOperations] (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) {q : ℕ}
    (κ : ℝ → SX → RealCoordinateSpace q) (hl : 𝒮.configScale.HasSmoothExtensionsInto κ) (heq : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, κ t (𝒮.gaugeAction t g u) = κ t u) :
    (ContDiff ℝ ∞ fun z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) => 𝒮.configScale.smoothExtensionInto (k + 1) κ z.1 z.2) ∧
    ∀ t x g, 𝒮.configScale.smoothExtensionInto (k + 1) κ t (𝒢.action t g x) = 𝒮.configScale.smoothExtensionInto (k + 1) κ t x := by
  obtain ⟨hf, hfι⟩ :=
    ((((Fact.out : SmoothExtensionClosedUnderOperations) SX 𝒮.configScale SY 𝒮.equationScale (RealCoordinateSpace q) (RealCoordinateSpace q)).1 κ hl).1 (k + 1) (by omega)).1
  refine ⟨hf, fun t x g => ?_⟩
  have hft : Continuous (𝒮.configScale.smoothExtensionInto (k + 1) κ t) :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).continuous
  rw [action_eq_completedAction 𝒮 hR]
  refine apply_eq_of_continuous_of_eq_on_toCompletedLevel 𝒮 hR (fun p => 𝒮.configScale.smoothExtensionInto (k + 1) κ t (completedAction 𝒮 k t p.1 p.2))
    (fun p => 𝒮.configScale.smoothExtensionInto (k + 1) κ t p.2)
    (hft.comp ((continuous_completedAction 𝒮 hV).comp (continuous_const.prodMk continuous_id)))
    (hft.comp continuous_snd) ?_ g x
  intro w hw u
  simp only
  rw [completedAction_toCompletedLevel 𝒮 hV hk, hfι, hfι, heq t w hw u]

theorem fieldEquation_add_completedPerturbation_toCompletedLevel [Fact SmoothLiftCalculus] [Fact LevelCompletionExtendsSmoothData] (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val)
    (σ : ℝ → SX → SY) (hl : 𝒮.configScale.ExtendsSmoothly 𝒮.equationScale σ) (t : ℝ) (u : SX) :
    𝒢.fieldEquation t (𝒮.configScale.toCompletedLevel (k + 1) u) + completedPerturbation 𝒮 k σ t (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.equationScale.toCompletedLevel k (𝒮.equation t u + σ t u) := by
  obtain ⟨⟨-, hfι⟩, -, -⟩ :=
    ((Fact.out : SmoothLiftCalculus) SX 𝒮.configScale SY 𝒮.equationScale SY 𝒮.equationScale SY 𝒮.equationScale).1 σ hl (k + 1) (by omega)
  rw [map_add, (((Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ 𝒮 hV k hk J G 𝒢 val hR).2.2.2.2 t u).1]
  unfold completedPerturbation
  rw [hfι, inclusion_toCompletedLevel _ (Nat.le_succ k)]

end CompletedScaleRegularity
end MonopoleEquations
