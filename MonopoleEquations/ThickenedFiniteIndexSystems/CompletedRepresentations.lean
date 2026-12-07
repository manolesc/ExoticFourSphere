import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedRepresentations

theorem eq_of_mem_closure_of_denseRange {A X X' Z : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space Z] (f g : A → X → Z) (hf : Continuous fun p : A × X => f p.1 p.2)
    (hg : Continuous fun p : A × X => g p.1 p.2) (s : Set A) (ι : X' → X) (hι : DenseRange ι)
    (h : ∀ a ∈ s, ∀ u, f a (ι u) = g a (ι u)) : ∀ a ∈ closure s, ∀ x, f a x = g a x := by
  have hE : EqOn (fun p : A × X => f p.1 p.2) (fun p => g p.1 p.2) (closure (s ×ˢ range ι)) := by
    apply Set.EqOn.closure _ hf hg
    rintro ⟨a, _⟩ ⟨ha, u, rfl⟩
    exact h a ha u
  intro a ha x
  have hm : (a, x) ∈ closure (s ×ˢ range ι) := by
    rw [closure_prod_eq, hι.closure_range]; exact ⟨ha, mem_univ _⟩
  exact hE hm

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem continuousExtension_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (h : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  (hE S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

theorem bilinearExtension_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j l : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' i j l Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j l Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel l (Q u v) :=
  ((hE S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).2.1 Q h u v

theorem denseRange_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  (hE S σ S σ k k).2.2.1
end

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]

variable (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ)
def completedConfigRep (a : 𝒮.algebraScale.CompletedLevel (k + 2)) : 𝒮.configScale.CompletedLevel (k + 1) →L[ℝ] 𝒮.configScale.CompletedLevel (k + 1) :=
  𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep a
def completedInhomogeneousTerm (t : ℝ) (a : 𝒮.algebraScale.CompletedLevel (k + 2)) : 𝒮.configScale.CompletedLevel (k + 1) :=
  𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.derivCoupling (𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covDeriv t) a) a
def completedAction (t : ℝ) (a : 𝒮.algebraScale.CompletedLevel (k + 2)) (x : 𝒮.configScale.CompletedLevel (k + 1)) : 𝒮.configScale.CompletedLevel (k + 1) := completedConfigRep 𝒮 k a x + completedInhomogeneousTerm 𝒮 k t a
def completedMul (a a' : 𝒮.algebraScale.CompletedLevel (k + 2)) : 𝒮.algebraScale.CompletedLevel (k + 2) := 𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2) 𝒮.mul a a'
def completedInfinitesimalRep (a : 𝒮.algebraScale.CompletedLevel (k + 2)) : 𝒮.infinitesimalScale.CompletedLevel (k + 2) →L[ℝ] 𝒮.infinitesimalScale.CompletedLevel (k + 2) :=
  𝒮.algebraScale.bilinearExtension 𝒮.infinitesimalScale 𝒮.infinitesimalScale (k + 2) (k + 2) (k + 2) 𝒮.infinitesimalGaugeRep a

theorem continuous_completedAction (t : ℝ) : Continuous fun p : 𝒮.algebraScale.CompletedLevel (k + 2) × 𝒮.configScale.CompletedLevel (k + 1) => completedAction 𝒮 k t p.1 p.2 := by
  unfold completedAction completedConfigRep completedInhomogeneousTerm
  exact (((ContinuousLinearMap.continuous _).comp continuous_fst).clm_apply continuous_snd).add
    ((((ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous _).comp
      continuous_fst)).clm_apply continuous_fst))

theorem continuous_completedMul : Continuous fun p : 𝒮.algebraScale.CompletedLevel (k + 2) × 𝒮.algebraScale.CompletedLevel (k + 2) => completedMul 𝒮 k p.1 p.2 :=
  ((ContinuousLinearMap.continuous _).comp continuous_fst).clm_apply continuous_snd

variable {𝒮 k}
variable (hv : 𝒮.IsAdmissible) (hk : 7 ≤ k)
include hv hk
theorem isBoundedBilinear_mul : 𝒮.algebraScale.IsBoundedBilinear 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2) 𝒮.mul := (hv.mul_isTameBilinear _ _ (by omega) le_rfl).1
theorem isBoundedBilinear_configRep : 𝒮.algebraScale.IsBoundedBilinear 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep := (hv.configRep_isTameBilinear _ _ (by omega) (by omega)).1
theorem isBoundedBilinear_equationRep : 𝒮.algebraScale.IsBoundedBilinear 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep := (hv.equationRep_isTameBilinear _ _ (by omega) (by omega)).1
theorem isBoundedBilinear_infinitesimalGaugeRep : 𝒮.algebraScale.IsBoundedBilinear 𝒮.infinitesimalScale 𝒮.infinitesimalScale (k + 2) k k 𝒮.infinitesimalGaugeRep := (hv.infinitesimalGaugeRep_isTameBilinear _ _ (by omega) (by omega)).1
theorem isBoundedBilinear_infinitesimalGaugeRep_algebraLevel : 𝒮.algebraScale.IsBoundedBilinear 𝒮.infinitesimalScale 𝒮.infinitesimalScale (k + 2) (k + 2) (k + 2) 𝒮.infinitesimalGaugeRep := (hv.infinitesimalGaugeRep_isTameBilinear _ _ (by omega) le_rfl).1
omit hk in
theorem isBoundedLinear_covDeriv (t : ℝ) : 𝒮.algebraScale.IsBoundedLinear 𝒮.formScale (k + 2) (k + 1) (𝒮.covDeriv t) := (hv.smoothFirstOrder_covariantDeriv (k + 1)).1 t
end
end CompletedRepresentations
end MonopoleEquations
