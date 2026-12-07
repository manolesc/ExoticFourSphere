import MonopoleEquations.WeightedAnalysis.CompletedActionExtension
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

theorem exists_lift_succ_of_action_eq [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SliceCompletionValues] (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k)
    (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (γ : G) (u u' : SX)
    (h : 𝒢.action t γ (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) u') (n : ℕ) (hn : k + 1 ≤ n)
    (b : 𝒮.algebraScale.CompletedLevel (n + 1)) (hb : 𝒮.algebraScale.inclusion (n + 1) (k + 2) b = val γ) :
    ∃ z : 𝒮.algebraScale.CompletedLevel (n + 2), 𝒮.algebraScale.inclusion (n + 2) (n + 1) z = b := by
  have hN := continuousExtension_covariantDeriv_eq_of_mem_closure 𝒮 hV hk hR t u (val γ) (by rw [← hR.range_eq_closure]; exact Set.mem_range_self γ)
  rw [← action_eq_completedAction 𝒮 hR t γ, h] at hN
  refine hV.regularity_covariantDeriv t n b (𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.formScale (n + 1) (n + 1) (n + 1) 𝒮.configRightMul b (𝒮.configScale.toCompletedLevel (n + 1) u) -
    𝒮.configScale.bilinearExtension 𝒮.algebraScale 𝒮.formScale (n + 1) (n + 1) (n + 1) 𝒮.configLeftMul (𝒮.configScale.toCompletedLevel (n + 1) u') b) ?_
  have hinj := ((Fact.out : InclusionProperties) ST 𝒮.formScale).1 hV.isAdmissible_oneForm.hasInjectiveInclusion n (k + 1) hn
  apply hinj
  rw [inclusion_inclusion _ hn (Nat.le_succ n)]
  have hnab : 𝒮.algebraScale.IsBoundedLinear 𝒮.formScale (k + 2) (k + 1) (𝒮.covariantDeriv t) := (hV.isSmoothFirstOrderPath_covariantDeriv (k + 1)).1 t
  have hnab' : 𝒮.algebraScale.IsBoundedLinear 𝒮.formScale (n + 1) n (𝒮.covariantDeriv t) := (hV.isSmoothFirstOrderPath_covariantDeriv n).1 t
  have hr1 := (hV.isTameBilinear_configRightMul (n + 1) (n + 1) (by omega) le_rfl).1
  have hr2 := (hV.isTameBilinear_configRightMul (k + 2) (k + 1) (by omega) (by omega)).1
  have hl1 := (hV.isTameBilinear_configLeftMul (n + 1) (n + 1) (by omega) le_rfl).1
  have hl2 := (hV.isTameBilinear_configLeftMul (k + 2) (k + 1) (by omega) (by omega)).2
  have hk2 : k + 2 ≤ n + 1 := by omega
  have hk1 : k + 1 ≤ n + 1 := by omega
  have e1 : ∀ x, 𝒮.formScale.inclusion n (k + 1) (𝒮.algebraScale.continuousExtension 𝒮.formScale (n + 1) n (𝒮.covariantDeriv t) x) =
      𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covariantDeriv t) (𝒮.algebraScale.inclusion (n + 1) (k + 2) x) :=
    eq_of_eqOn_range_toCompletedLevel (f := fun x => 𝒮.formScale.inclusion n (k + 1) (𝒮.algebraScale.continuousExtension 𝒮.formScale (n + 1) n (𝒮.covariantDeriv t) x))
      (g := fun x => 𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covariantDeriv t) (𝒮.algebraScale.inclusion (n + 1) (k + 2) x)) _ _
      (by fun_prop) (by fun_prop) fun s => by
        simp only [continuousExtension_toCompletedLevel _ _ hnab', inclusion_toCompletedLevel _ hn, inclusion_toCompletedLevel _ hk2, continuousExtension_toCompletedLevel _ _ hnab]
  have e2 : ∀ x, 𝒮.formScale.inclusion (n + 1) (k + 1)
      (𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.formScale (n + 1) (n + 1) (n + 1) 𝒮.configRightMul x (𝒮.configScale.toCompletedLevel (n + 1) u)) =
      𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.formScale (k + 2) (k + 1) (k + 1) 𝒮.configRightMul (𝒮.algebraScale.inclusion (n + 1) (k + 2) x)
        (𝒮.configScale.toCompletedLevel (k + 1) u) :=
    eq_of_eqOn_range_toCompletedLevel (f := fun x => 𝒮.formScale.inclusion (n + 1) (k + 1)
      (𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.formScale (n + 1) (n + 1) (n + 1) 𝒮.configRightMul x (𝒮.configScale.toCompletedLevel (n + 1) u)))
      (g := fun x => 𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.formScale (k + 2) (k + 1) (k + 1) 𝒮.configRightMul (𝒮.algebraScale.inclusion (n + 1) (k + 2) x)
        (𝒮.configScale.toCompletedLevel (k + 1) u)) _ _
      (by fun_prop) (by fun_prop) fun s => by
        simp only [bilinearExtension_toCompletedLevel _ _ _ hr1, inclusion_toCompletedLevel _ hk1, inclusion_toCompletedLevel _ hk2, bilinearExtension_toCompletedLevel _ _ _ hr2]
  have e3 : ∀ x, 𝒮.formScale.inclusion (n + 1) (k + 1)
      (𝒮.configScale.bilinearExtension 𝒮.algebraScale 𝒮.formScale (n + 1) (n + 1) (n + 1) 𝒮.configLeftMul (𝒮.configScale.toCompletedLevel (n + 1) u') x) =
      𝒮.configScale.bilinearExtension 𝒮.algebraScale 𝒮.formScale (k + 1) (k + 2) (k + 1) 𝒮.configLeftMul (𝒮.configScale.toCompletedLevel (k + 1) u')
        (𝒮.algebraScale.inclusion (n + 1) (k + 2) x) :=
    eq_of_eqOn_range_toCompletedLevel (f := fun x => 𝒮.formScale.inclusion (n + 1) (k + 1)
      (𝒮.configScale.bilinearExtension 𝒮.algebraScale 𝒮.formScale (n + 1) (n + 1) (n + 1) 𝒮.configLeftMul (𝒮.configScale.toCompletedLevel (n + 1) u') x))
      (g := fun x => 𝒮.configScale.bilinearExtension 𝒮.algebraScale 𝒮.formScale (k + 1) (k + 2) (k + 1) 𝒮.configLeftMul (𝒮.configScale.toCompletedLevel (k + 1) u')
        (𝒮.algebraScale.inclusion (n + 1) (k + 2) x)) _ _
      (by fun_prop) (by fun_prop) fun s => by
        simp only [bilinearExtension_toCompletedLevel _ _ _ hl1, inclusion_toCompletedLevel _ hk1, inclusion_toCompletedLevel _ hk2, bilinearExtension_toCompletedLevel _ _ _ hl2]
  rw [e1, map_sub, e2, e3, hb, hN]

theorem exists_lift_of_action_eq [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SliceCompletionValues] (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k)
    (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (γ : G) (u u' : SX)
    (h : 𝒢.action t γ (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) u') :
    ∀ m, k + 2 ≤ m → ∃ b : 𝒮.algebraScale.CompletedLevel m, 𝒮.algebraScale.inclusion m (k + 2) b = val γ := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨val γ, by rw [inclusion_self, ContinuousLinearMap.one_apply]⟩
  | succ m hm ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    obtain ⟨z, hz⟩ := exists_lift_succ_of_action_eq 𝒮 hV hk hR t γ u u' h n (by omega) b hb
    refine ⟨z, ?_⟩
    have e := inclusion_inclusion 𝒮.algebraScale (m := n + 2) (n := n + 1) (k := k + 2) (by omega) (by omega) z
    rw [hz, hb] at e
    exact e.symm

theorem exists_mem_gaugeGroup_of_action_eq [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SliceCompletionValues] (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k)
    (hR : 𝒮.IsLevelCompletion k J 𝒢 val) : ∀ t γ u u', 𝒢.action t γ (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) u' →
      ∃ g ∈ 𝒮.gaugeGroup, val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g ∧ 𝒮.gaugeAct t g u = u' := by
  intro t γ u u' h
  obtain ⟨s, hs⟩ := ((Fact.out : InclusionProperties) SA 𝒮.algebraScale).2.2.1 hV.isAdmissible_algebra.hasInjectiveInclusion hV.isAdmissible_algebra.isCompleteAllLevels (k + 2) (val γ)
    (exists_lift_of_action_eq 𝒮 hV hk hR t γ u u' h)
  have hV' := (Fact.out : SliceCompletionValues) SX SY SL SW SA ST 𝒮 hV k hk J G 𝒢 val hR
  obtain ⟨hsG, hact, -⟩ := hV'.2.1 s γ hs.symm
  refine ⟨s, hsG, hs.symm, toCompletedLevel_injective 𝒮.configScale (k + 1) ?_⟩
  rw [← hact t u, h]

end GaugeRegularitySeparateTarget
end MonopoleEquations
