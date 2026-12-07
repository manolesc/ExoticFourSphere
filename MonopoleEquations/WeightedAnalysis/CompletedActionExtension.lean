import MonopoleEquations.WeightedAnalysis.SliceCompletion
open scoped Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeRegularitySeparateTarget
open InnerProductScale

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem toCompletedLevel_injective [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) := by
  obtain ⟨-, -, -, h, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ k k
  exact h

theorem denseRange_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) := by
  obtain ⟨-, -, h, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ k k
  exact h

theorem inclusion_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) {j k : ℕ} (hkj : k ≤ j) (u : S) :
    σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u := by
  obtain ⟨-, -, -, -, -, h, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ j k
  exact (h hkj).1 u

theorem inclusion_self [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) : σ.inclusion k k = 1 := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ k k
  exact h

theorem continuousExtension_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (hP : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' j k
  exact h P hP u

theorem bilinearExtension_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j l : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (hQ : σ.IsBoundedBilinear σ' σ'' i j l Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j l Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel l (Q u v) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' i j
  exact (h S'' σ'' l).2.1 Q hQ u v

theorem continuousExtension_comp [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {j k l : ℕ}
    {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) :
    σ.continuousExtension σ'' j l (R ∘ₗ P) = σ'.continuousExtension σ'' k l R ∘L σ.continuousExtension σ' j k P := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' j k
  exact ((h S'' σ'' l).1 P R hP hR).2

theorem eq_of_eqOn_range_toCompletedLevel [Fact ContinuousExtensionProperties] {E : Type} [TopologicalSpace E] [T2Space E] (σ : InnerProductScale S) (k : ℕ)
    {f g : σ.CompletedLevel k → E} (hf : Continuous f) (hg : Continuous g) (h : ∀ s, f (σ.toCompletedLevel k s) = g (σ.toCompletedLevel k s))
    (x : σ.CompletedLevel k) : f x = g x :=
  congrFun ((denseRange_toCompletedLevel σ k).equalizer hf hg (funext h)) x

theorem inclusion_inclusion [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) {m n k : ℕ} (h1 : k ≤ n) (h2 : n ≤ m) (x : σ.CompletedLevel m) :
    σ.inclusion n k (σ.inclusion m n x) = σ.inclusion m k x :=
  eq_of_eqOn_range_toCompletedLevel (f := fun x => σ.inclusion n k (σ.inclusion m n x)) (g := fun x => σ.inclusion m k x) σ m
    (by fun_prop) (by fun_prop)
    (fun s => by rw [inclusion_toCompletedLevel σ h2, inclusion_toCompletedLevel σ h1, inclusion_toCompletedLevel σ (h1.trans h2)]) x
end

section
variable {SX SY SL SV SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST)

def completedAction (k : ℕ) (t : ℝ) (a : 𝒮.algebraScale.CompletedLevel (k + 2)) (x : 𝒮.configScale.CompletedLevel (k + 1)) : 𝒮.configScale.CompletedLevel (k + 1) :=
  𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configAction a x +
    𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.inhomogeneousTerm (𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covariantDeriv t) a) a

theorem action_eq_completedAction {k : ℕ} {J : Set ℝ} {G : Type} [Group G]
    {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
    (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (γ : G) (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒢.action t γ x = completedAction 𝒮 k t (val γ) x := by
  rw [hR.action_eq, hR.configurationAction_eq]; rfl

theorem continuous_completedAction (k : ℕ) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) : Continuous fun a => completedAction 𝒮 k t a x := by
  unfold completedAction; fun_prop

theorem continuousExtension_covariantDeriv_eq_of_mem_closure [Fact ContinuousExtensionProperties] [Fact SliceCompletionValues] (hV : 𝒮.IsWellPosed) {k : ℕ} (hk : 7 ≤ k) {J : Set ℝ}
    {G : Type} [Group G]
    {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
    (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (u : SX) :
    ∀ a ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup),
      𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covariantDeriv t) a =
        𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.formScale (k + 2) (k + 1) (k + 1) 𝒮.configRightMul a (𝒮.configScale.toCompletedLevel (k + 1) u) -
        𝒮.configScale.bilinearExtension 𝒮.algebraScale 𝒮.formScale (k + 1) (k + 2) (k + 1) 𝒮.configLeftMul (completedAction 𝒮 k t a (𝒮.configScale.toCompletedLevel (k + 1) u)) a := by
  have hV' := (Fact.out : SliceCompletionValues) SX SY SL SV SA ST 𝒮 hV k hk J G 𝒢 val hR
  have hc := continuous_completedAction 𝒮 k t (𝒮.configScale.toCompletedLevel (k + 1) u)
  have hcl : IsClosed {a : 𝒮.algebraScale.CompletedLevel (k + 2) | 𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covariantDeriv t) a =
        𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.formScale (k + 2) (k + 1) (k + 1) 𝒮.configRightMul a (𝒮.configScale.toCompletedLevel (k + 1) u) -
        𝒮.configScale.bilinearExtension 𝒮.algebraScale 𝒮.formScale (k + 1) (k + 2) (k + 1) 𝒮.configLeftMul (completedAction 𝒮 k t a (𝒮.configScale.toCompletedLevel (k + 1) u)) a} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine fun a ha => closure_minimal ?_ hcl ha
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨γ, hγ⟩ := hV'.1 g hg
  have h2 := (hV'.2.1 g γ hγ).2.1 t u
  have hA : completedAction 𝒮 k t (𝒮.algebraScale.toCompletedLevel (k + 2) g) (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) (𝒮.gaugeAct t g u) := by
    rw [← hγ, ← action_eq_completedAction 𝒮 hR, h2]
  have hnab : 𝒮.algebraScale.IsBoundedLinear 𝒮.formScale (k + 2) (k + 1) (𝒮.covariantDeriv t) := (hV.isSmoothFirstOrderPath_covariantDeriv (k + 1)).1 t
  show _ = _
  rw [hA, continuousExtension_toCompletedLevel _ _ hnab, bilinearExtension_toCompletedLevel _ _ _ (hV.isTameBilinear_configRightMul (k + 2) (k + 1) (by omega) (by omega)).1,
    bilinearExtension_toCompletedLevel _ _ _ (hV.isTameBilinear_configLeftMul (k + 2) (k + 1) (by omega) (by omega)).2, hV.covariantDeriv_eq_sub t g hg u, map_sub]
end

end GaugeRegularitySeparateTarget
end MonopoleEquations
