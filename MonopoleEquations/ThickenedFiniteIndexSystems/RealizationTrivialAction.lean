import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningCompletionProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.SurjectiveFiniteIndexOperators
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace ThickeningRealizationConditions

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem denseRange_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) := (hE S σ S σ k k).2.2.1
theorem inner_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) (u v : S) : ⟪σ.toCompletedLevel k u, σ.toCompletedLevel k v⟫ = σ.innerForm k u v :=
  (hE S σ S σ k k).2.1 u v
theorem inclusion_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u := ((hE S σ S σ j k).2.2.2.2.2.1 h).1 u
theorem continuousExtension_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S')
    (hb : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  (hE S σ S' σ' j k).2.2.2.2.2.2.2.1 P hb u
theorem bilinearExtension_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j k : ℕ)
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (hb : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  ((hE S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q hb u v
end

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {Θ : ThickeningData SX SY SA SW SP N} {k : ℕ} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
  {O₀ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))} {ε : ℝ} {r : ℕ}
  {T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)}

theorem extensionAction_eq_one_of_actsTrivially (hE : ContinuousExtensionProperties) (hI : InclusionProperties) (h𝒮 : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hΘ : Θ.IsAdmissible 𝒮)
    (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (g : G) (hg : 𝒢.ActsTrivially g) :
    T.extensionAction g = 1 := by
  obtain ⟨pM, iP, pP, hpM, hiP, hpP, hρM, hρP⟩ := hΘ.exists_rep_eq_proj_comp
  have bM1 := (hΘ.isTameBilinear_domainRep (k + 2) (k + 1) (by omega) (by omega)).1
  have bM0 := (hΘ.isTameBilinear_domainRep (k + 2) k (by omega) (by omega)).1
  have bY0 := (h𝒮.equationRep_isTameBilinear (k + 2) k (by omega) (by omega)).1
  have hdA := denseRange_toCompletedLevel hE 𝒮.algebraScale (k + 2)
  have s2 : ∀ ψ : SW, 𝒮.algebraScale.bilinearExtension Θ.sectionScale Θ.sectionScale (k + 2) k k Θ.sectionRep (val g) (Θ.sectionScale.toCompletedLevel k ψ) = Θ.sectionScale.toCompletedLevel k ψ := by
    intro ψ
    have heq := hdA.equalizer (g := fun a => 𝒮.algebraScale.bilinearExtension Θ.sectionScale Θ.sectionScale (k + 2) k k Θ.sectionRep a (Θ.sectionScale.toCompletedLevel k ψ))
      (h := fun a => 𝒮.equationScale.continuousExtension Θ.sectionScale k k pM (𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep a
        (Θ.sectionScale.continuousExtension 𝒮.equationScale k k Θ.sectionInclusion (Θ.sectionScale.toCompletedLevel k ψ)))) (by fun_prop) (by fun_prop) (by
          funext g₀
          simp only [Function.comp_apply]
          rw [bilinearExtension_toCompletedLevel hE _ _ _ _ _ _ _ bM0, continuousExtension_toCompletedLevel hE _ _ _ _ _ (hΘ.isBoundedLinear_embedding k), bilinearExtension_toCompletedLevel hE _ _ _ _ _ _ _ bY0,
            continuousExtension_toCompletedLevel hE _ _ _ _ _ (hpM k), hρM])
    have h1 := congrFun heq (val g)
    rw [h1, continuousExtension_toCompletedLevel hE _ _ _ _ _ (hΘ.isBoundedLinear_embedding k), ← hR.equationAction_eq, hg.2.1]
    rw [show ∀ y, (1 : 𝒮.equationScale.CompletedLevel k ≃L[ℝ] 𝒮.equationScale.CompletedLevel k) y = y from fun _ => rfl, continuousExtension_toCompletedLevel hE _ _ _ _ _ (hpM k)]
    have := hρM 𝒮.one ψ
    rw [hΘ.rep_one.1, h𝒮.representation_one.2.1] at this
    rw [← this]
  have s3 : ∀ ψ : SW, 𝒮.algebraScale.bilinearExtension Θ.sectionScale Θ.sectionScale (k + 2) (k + 1) (k + 1) Θ.sectionRep (val g) (Θ.sectionScale.toCompletedLevel (k + 1) ψ) =
      Θ.sectionScale.toCompletedLevel (k + 1) ψ := by
    intro ψ
    have heq := hdA.equalizer
      (g := fun a => Θ.sectionScale.inclusion (k + 1) k (𝒮.algebraScale.bilinearExtension Θ.sectionScale Θ.sectionScale (k + 2) (k + 1) (k + 1) Θ.sectionRep a
        (Θ.sectionScale.toCompletedLevel (k + 1) ψ)))
      (h := fun a => 𝒮.algebraScale.bilinearExtension Θ.sectionScale Θ.sectionScale (k + 2) k k Θ.sectionRep a (Θ.sectionScale.toCompletedLevel k ψ)) (by fun_prop) (by fun_prop) (by
          funext g₀
          simp only [Function.comp_apply]
          rw [bilinearExtension_toCompletedLevel hE _ _ _ _ _ _ _ bM1, bilinearExtension_toCompletedLevel hE _ _ _ _ _ _ _ bM0, inclusion_toCompletedLevel hE _ (by omega)])
    have h1 := congrFun heq (val g)
    rw [s2, ← inclusion_toCompletedLevel hE Θ.sectionScale (show k ≤ k + 1 by omega)] at h1
    exact (hI SW Θ.sectionScale).1 hΘ.domainScale_isAdmissible.hasInjectiveInclusion (k + 1) k (by omega) h1
  have s4 : ⇑(𝒮.algebraScale.bilinearExtension Θ.sectionScale Θ.sectionScale (k + 2) (k + 1) (k + 1) Θ.sectionRep (val g)) = id :=
    (denseRange_toCompletedLevel hE Θ.sectionScale (k + 1)).equalizer (by fun_prop) continuous_id (funext fun ψ => s3 ψ)
  refine ContinuousLinearEquiv.ext (funext fun ξ => ?_)
  rw [hT.extensionAction_eq, s4]
  rfl

theorem targetAction_eq_one_of_actsTrivially (hE : ContinuousExtensionProperties) (h𝒮 : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hΘ : Θ.IsAdmissible 𝒮)
    (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (g : G) (hg : 𝒢.ActsTrivially g) :
    T.targetAction g = 1 := by
  obtain ⟨pM, iP, pP, hpM, hiP, hpP, hρM, hρP⟩ := hΘ.exists_rep_eq_proj_comp
  have bP1 := (hΘ.isTameBilinear_targetRep (k + 2) (k + 1) (by omega) (by omega)).1
  have bP0 := (hΘ.isTameBilinear_targetRep (k + 2) k (by omega) (by omega)).1
  have bX1 := (h𝒮.configRep_isTameBilinear (k + 2) (k + 1) (by omega) (by omega)).1
  have hdA := denseRange_toCompletedLevel hE 𝒮.algebraScale (k + 2)
  have hX : ∀ x, 𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep (val g) x = x := by
    intro x
    have h := hR.action_eq 0 g x
    have h0 := hR.action_eq 0 g 0
    rw [hg.1] at h h0
    rw [map_zero, zero_add] at h0
    rw [← h0, add_zero, hR.configurationAction_eq] at h
    exact h.symm
  have s2 : ∀ φ : SP, 𝒮.algebraScale.bilinearExtension Θ.targetScale Θ.targetScale (k + 2) (k + 1) (k + 1) Θ.targetRep (val g) (Θ.targetScale.toCompletedLevel (k + 1) φ) =
      Θ.targetScale.toCompletedLevel (k + 1) φ := by
    intro φ
    have heq := hdA.equalizer
      (g := fun a => 𝒮.algebraScale.bilinearExtension Θ.targetScale Θ.targetScale (k + 2) (k + 1) (k + 1) Θ.targetRep a (Θ.targetScale.toCompletedLevel (k + 1) φ))
      (h := fun a => 𝒮.configScale.continuousExtension Θ.targetScale (k + 1) (k + 1) pP (𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep a
        (Θ.targetScale.continuousExtension 𝒮.configScale (k + 1) (k + 1) iP (Θ.targetScale.toCompletedLevel (k + 1) φ)))) (by fun_prop) (by fun_prop) (by
          funext g₀
          simp only [Function.comp_apply]
          rw [bilinearExtension_toCompletedLevel hE _ _ _ _ _ _ _ bP1, continuousExtension_toCompletedLevel hE _ _ _ _ _ (hiP (k + 1)), bilinearExtension_toCompletedLevel hE _ _ _ _ _ _ _ bX1,
            continuousExtension_toCompletedLevel hE _ _ _ _ _ (hpP (k + 1)), hρP])
    have h1 := congrFun heq (val g)
    rw [h1, hX, continuousExtension_toCompletedLevel hE _ _ _ _ _ (hiP (k + 1)), continuousExtension_toCompletedLevel hE _ _ _ _ _ (hpP (k + 1))]
    have := hρP 𝒮.one φ
    rw [hΘ.rep_one.2, h𝒮.representation_one.1] at this
    rw [← this]
  have s3 : ∀ φ : SP, 𝒮.algebraScale.bilinearExtension Θ.targetScale Θ.targetScale (k + 2) k k Θ.targetRep (val g) (Θ.targetScale.toCompletedLevel k φ) = Θ.targetScale.toCompletedLevel k φ := by
    intro φ
    have heq := hdA.equalizer
      (g := fun a => Θ.targetScale.inclusion (k + 1) k (𝒮.algebraScale.bilinearExtension Θ.targetScale Θ.targetScale (k + 2) (k + 1) (k + 1) Θ.targetRep a
        (Θ.targetScale.toCompletedLevel (k + 1) φ)))
      (h := fun a => 𝒮.algebraScale.bilinearExtension Θ.targetScale Θ.targetScale (k + 2) k k Θ.targetRep a (Θ.targetScale.toCompletedLevel k φ)) (by fun_prop) (by fun_prop) (by
          funext g₀
          simp only [Function.comp_apply]
          rw [bilinearExtension_toCompletedLevel hE _ _ _ _ _ _ _ bP1, bilinearExtension_toCompletedLevel hE _ _ _ _ _ _ _ bP0, inclusion_toCompletedLevel hE _ (by omega)])
    have h1 := congrFun heq (val g)
    have h2 : (fun a => Θ.targetScale.inclusion (k + 1) k (𝒮.algebraScale.bilinearExtension Θ.targetScale Θ.targetScale (k + 2) (k + 1) (k + 1) Θ.targetRep a
        (Θ.targetScale.toCompletedLevel (k + 1) φ))) (val g) = _ := h1
    rw [← h2]
    show Θ.targetScale.inclusion (k + 1) k _ = _
    rw [s2, inclusion_toCompletedLevel hE _ (by omega)]
  have s4 : ⇑(𝒮.algebraScale.bilinearExtension Θ.targetScale Θ.targetScale (k + 2) k k Θ.targetRep (val g)) = id :=
    (denseRange_toCompletedLevel hE Θ.targetScale k).equalizer (by fun_prop) continuous_id (funext fun φ => s3 φ)
  refine ContinuousLinearEquiv.ext (funext fun φ => ?_)
  rw [hT.targetAction_eq, s4]
  rfl

end
end ThickeningRealizationConditions
end MonopoleEquations
