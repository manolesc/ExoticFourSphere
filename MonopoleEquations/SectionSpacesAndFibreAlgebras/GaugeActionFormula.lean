import MonopoleEquations.ThickenedFiniteIndexSystems.ScaledGaugeSystem
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeActionRealization

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem continuousExtension_toCompletedLevel (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (h : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  (hE S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

theorem bilinearExtension_toCompletedLevel (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i j k : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  ((hE S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q h u v

theorem denseRange_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  (hE S σ S σ k k).2.2.1
end

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]

def gaugeActionFormula (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (t : ℝ) (v : 𝒮.algebraScale.CompletedLevel (7 + 2)) (x : 𝒮.configScale.CompletedLevel (7 + 1)) :
    𝒮.configScale.CompletedLevel (7 + 1) :=
  𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (7 + 2) (7 + 1) (7 + 1) 𝒮.configRep v x + 𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (7 + 1) (7 + 2) (7 + 1) 𝒮.derivCoupling
    (𝒮.algebraScale.continuousExtension 𝒮.formScale (7 + 2) (7 + 1) (𝒮.covDeriv t) v) v

theorem action_eq_gaugeActionFormula {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {J : Set ℝ} {G : Type} [Group G]
    {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) G} {val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)}
    (real : 𝒮.IsLevelCompletion 7 J 𝒢 val) (t : ℝ) (γ : G) (x : 𝒮.configScale.CompletedLevel (7 + 1)) :
    𝒢.action t γ x = gaugeActionFormula 𝒮 t (val γ) x := by
  rw [real.action_eq, real.configurationAction_eq]; rfl

theorem continuous_gaugeActionFormula (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (t : ℝ) :
    Continuous fun p : 𝒮.algebraScale.CompletedLevel (7 + 2) × 𝒮.configScale.CompletedLevel (7 + 1) => gaugeActionFormula 𝒮 t p.1 p.2 := by
  unfold gaugeActionFormula
  refine (((𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (7 + 2) (7 + 1) (7 + 1) 𝒮.configRep).continuous.comp continuous_fst).clm_apply
    continuous_snd).add ?_
  exact ((𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (7 + 1) (7 + 2) (7 + 1) 𝒮.derivCoupling).continuous.comp
    ((𝒮.algebraScale.continuousExtension 𝒮.formScale (7 + 2) (7 + 1) (𝒮.covDeriv t)).continuous.comp continuous_fst)).clm_apply continuous_fst

theorem gaugeActionFormula_toCompletedLevel (hE : ContinuousExtensionProperties) {𝒮 : ScaledGaugeSystem SX SY SL SA ST} (hV : 𝒮.IsAdmissible) (t : ℝ) (g : SA) (u : SX) :
    gaugeActionFormula 𝒮 t (𝒮.algebraScale.toCompletedLevel (7 + 2) g) (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.configScale.toCompletedLevel (7 + 1) (𝒮.gaugeAction t g u) := by
  unfold gaugeActionFormula ScaledGaugeSystem.gaugeAction
  rw [continuousExtension_toCompletedLevel hE ((hV.smoothFirstOrder_covariantDeriv (7 + 1)).1 t), bilinearExtension_toCompletedLevel hE (hV.configRep_isTameBilinear (7 + 2) (7 + 1) (by norm_num) (by norm_num)).1,
    bilinearExtension_toCompletedLevel hE (hV.derivCoupling_isTameBilinear (7 + 2) (7 + 1) (by norm_num) (by norm_num)).2, map_add]

theorem eq_on_closure_prod_of_denseRange {A B Z SB : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z] [T2Space Z]
    {F1 F2 : A × B → Z} (h1 : Continuous F1) (h2 : Continuous F2) {s : Set A} {ιB : SB → B}
    (hd : DenseRange ιB) (h : ∀ a ∈ s, ∀ b, F1 (a, ιB b) = F2 (a, ιB b)) :
    ∀ a ∈ closure s, ∀ b, F1 (a, b) = F2 (a, b) := by
  intro a ha b
  have hE : EqOn F1 F2 (s ×ˢ range ιB) := by
    rintro ⟨a', b'⟩ ⟨ha', ⟨c, rfl⟩⟩
    exact h a' ha' c
  have := hE.closure h1 h2
  rw [closure_prod_eq, hd.closure_range] at this
  exact this ⟨ha, mem_univ _⟩

end
end GaugeActionRealization
end MonopoleEquations
