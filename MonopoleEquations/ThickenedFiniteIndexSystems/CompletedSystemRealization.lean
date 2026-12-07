import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedSystemRealization
open InnerProductScale

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S''] [Fact ContinuousExtensionProperties]

theorem continuousExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'} (h : σ.IsBoundedLinear σ' j k P)
    (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

theorem isBoundedLinear_and_continuousExtension_eq (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'} (T : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k)
    (h : ∀ u, T (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u)) : σ.IsBoundedLinear σ' j k P ∧ σ.continuousExtension σ' j k P = T :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.2.2.1 P T h

theorem bilinearExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j l : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' i j l Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j l Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel l (Q u v) :=
  (((Fact.out : ContinuousExtensionProperties) S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).2.1 Q h u v

theorem toCompletedLevel_injective (σ : InnerProductScale S) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.2.1

theorem denseRange_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1

theorem levelNorm_mono (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) : σ.levelNorm k u ≤ σ.levelNorm j u :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.1 u h

theorem inclusion_self (σ : InnerProductScale S) (k : ℕ) : σ.inclusion k k = 1 :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.2.2.2.2.1

theorem isBoundedBilinear_mono_middle {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i j j' l : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' i j l Q) (hj : j ≤ j') :
    σ.IsBoundedBilinear σ' σ'' i j' l Q := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun u v => ?_⟩
  have a0 : 0 ≤ σ.levelNorm i u := Real.sqrt_nonneg _
  have b0 : 0 ≤ σ'.levelNorm j v := Real.sqrt_nonneg _
  calc σ''.levelNorm l (Q u v) ≤ C * σ.levelNorm i u * σ'.levelNorm j v := hC u v
    _ ≤ max C 0 * σ.levelNorm i u * σ'.levelNorm j v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) a0) b0
    _ ≤ max C 0 * σ.levelNorm i u * σ'.levelNorm j' v :=
      mul_le_mul_of_nonneg_left (levelNorm_mono σ' hj v) (mul_nonneg (le_max_right _ _) a0)
end

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {k : ℕ}

theorem isBoundedBilinear_configRep (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) : 𝒮.algebraScale.IsBoundedBilinear 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep :=
  (hV.configRep_isTameBilinear (k + 2) (k + 1) (by omega) (by omega)).1
theorem isBoundedBilinear_equationRep (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) : 𝒮.algebraScale.IsBoundedBilinear 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep :=
  (hV.equationRep_isTameBilinear (k + 2) k (by omega) (by omega)).1
theorem isBoundedBilinear_infinitesimalGaugeRep (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) : 𝒮.algebraScale.IsBoundedBilinear 𝒮.infinitesimalScale 𝒮.infinitesimalScale (k + 2) k k 𝒮.infinitesimalGaugeRep :=
  (hV.infinitesimalGaugeRep_isTameBilinear (k + 2) k (by omega) (by omega)).1
theorem isBoundedBilinear_derivCoupling (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) : 𝒮.formScale.IsBoundedBilinear 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.derivCoupling :=
  (hV.derivCoupling_isTameBilinear (k + 2) (k + 1) (by omega) (by omega)).2
theorem isBoundedBilinear_mul (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) : 𝒮.algebraScale.IsBoundedBilinear 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2) 𝒮.mul :=
  (hV.mul_isTameBilinear (k + 2) (k + 2) (by omega) le_rfl).1
variable [Fact ContinuousExtensionProperties]
theorem isBoundedBilinear_quadraticTerm (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (t : ℝ) : 𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) :=
  isBoundedBilinear_mono_middle (hV.quadraticTerm_isTameBilinear t (k + 1) k (by omega) (by omega)).1 (by omega)
theorem isBoundedBilinear_sliceCorrection (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) : 𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.infinitesimalScale (k + 1) (k + 1) k 𝒮.sliceCorrection :=
  isBoundedBilinear_mono_middle (hV.sliceCorrection_isTameBilinear (k + 1) k (by omega) (by omega)).1 (by omega)

section
variable {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G}
  {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}

theorem exists_val_eq_toCompletedLevel_of_mem_gaugeGroup (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (g : SA) (hg : g ∈ 𝒮.gaugeGroup) :
    ∃ γ, val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g := by
  have : 𝒮.algebraScale.toCompletedLevel (k + 2) g ∈ range val := by rw [hR.range_eq_closure]; exact subset_closure ⟨g, hg, rfl⟩
  exact this

theorem mem_gaugeGroup_of_val_eq (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) {g : SA} {γ : G}
    (hγ : val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g) : g ∈ 𝒮.gaugeGroup :=
  hV.mem_of_mem_closure (k + 2) (by omega) g (by rw [← hR.range_eq_closure, ← hγ]; exact ⟨γ, rfl⟩)

theorem action_toCompletedLevel_of_val_eq (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) {g : SA} {γ : G}
    (hγ : val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g) (t : ℝ) (u : SX) :
    𝒢.action t γ (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) (𝒮.gaugeAction t g u) := by
  rw [hR.action_eq, hR.configurationAction_eq, hγ, bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_configRep hV hk), continuousExtension_toCompletedLevel _ _ ((hV.smoothFirstOrder_covariantDeriv (k + 1)).1 t),
    bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_derivCoupling hV hk), ScaledGaugeSystem.gaugeAction, map_add]

theorem configurationAction_eq_continuousExtension (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) {g : SA} {γ : G}
    (hγ : val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g) :
    (𝒢.configurationAction γ : _ →L[ℝ] _) = 𝒮.configScale.continuousExtension 𝒮.configScale (k + 1) (k + 1) (𝒮.configRep g) :=
  (isBoundedLinear_and_continuousExtension_eq _ _ _ fun u => by
    rw [ContinuousLinearEquiv.coe_coe, hR.configurationAction_eq, hγ, bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_configRep hV hk)]).2.symm

theorem equationAction_eq_continuousExtension (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) {g : SA} {γ : G}
    (hγ : val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g) :
    (𝒢.equationAction γ : _ →L[ℝ] _) = 𝒮.equationScale.continuousExtension 𝒮.equationScale k k (𝒮.equationRep g) :=
  (isBoundedLinear_and_continuousExtension_eq _ _ _ fun u => by
    rw [ContinuousLinearEquiv.coe_coe, hR.equationAction_eq, hγ, bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_equationRep hV hk)]).2.symm

theorem gaugeFixingAction_eq_continuousExtension (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) {g : SA} {γ : G}
    (hγ : val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g) :
    (𝒢.gaugeFixingAction γ : _ →L[ℝ] _) = 𝒮.infinitesimalScale.continuousExtension 𝒮.infinitesimalScale k k (𝒮.infinitesimalGaugeRep g) :=
  (isBoundedLinear_and_continuousExtension_eq _ _ _ fun u => by
    rw [ContinuousLinearEquiv.coe_coe, hR.gaugeFixingAction_eq, hγ, bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_infinitesimalGaugeRep hV hk)]).2.symm

theorem actsTrivially_iff_of_val_eq (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) {g : SA} {γ : G}
    (hγ : val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g) : 𝒢.ActsTrivially γ ↔ 𝒮.ActsTrivially g := by
  have eY : ∀ y, 𝒢.equationAction γ (𝒮.equationScale.toCompletedLevel k y) = 𝒮.equationScale.toCompletedLevel k (𝒮.equationRep g y) := fun y => by
    rw [hR.equationAction_eq, hγ, bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_equationRep hV hk)]
  have eL : ∀ y, 𝒢.gaugeFixingAction γ (𝒮.infinitesimalScale.toCompletedLevel k y) = 𝒮.infinitesimalScale.toCompletedLevel k (𝒮.infinitesimalGaugeRep g y) := fun y => by
    rw [hR.gaugeFixingAction_eq, hγ, bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_infinitesimalGaugeRep hV hk)]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun t u => toCompletedLevel_injective 𝒮.configScale (k + 1) ?_, fun y => toCompletedLevel_injective 𝒮.equationScale k ?_, fun y => toCompletedLevel_injective 𝒮.infinitesimalScale k ?_⟩
    · rw [← action_toCompletedLevel_of_val_eq hV hk hR hγ, h1]
    · rw [← eY, h2]; rfl
    · rw [← eL, h3]; rfl
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun t x => ?_, ?_, ?_⟩
    · refine (denseRange_toCompletedLevel 𝒮.configScale (k + 1)).induction_on x (p := fun x => 𝒢.action t γ x = x)
        (isClosed_eq ?_ continuous_id) (fun u => by rw [action_toCompletedLevel_of_val_eq hV hk hR hγ, h1])
      exact ((𝒢.configurationAction γ).continuous.add continuous_const).congr (fun x => (hR.action_eq t γ x).symm)
    · have e1 := (isBoundedLinear_and_continuousExtension_eq 𝒮.equationScale 𝒮.equationScale (P := 𝒮.equationRep g) (j := k) (k := k) 1 fun y => by
        rw [h2]; rfl).2
      have e2 := (equationAction_eq_continuousExtension hV hk hR hγ).trans e1
      ext y
      exact congrArg (fun T : _ →L[ℝ] _ => T y) e2
    · have e1 := (isBoundedLinear_and_continuousExtension_eq 𝒮.infinitesimalScale 𝒮.infinitesimalScale (P := 𝒮.infinitesimalGaugeRep g) (j := k) (k := k) 1 fun y => by
        rw [h3]; rfl).2
      have e2 := (gaugeFixingAction_eq_continuousExtension hV hk hR hγ).trans e1
      ext y
      exact congrArg (fun T : _ →L[ℝ] _ => T y) e2
end
end
end CompletedSystemRealization
end MonopoleEquations
