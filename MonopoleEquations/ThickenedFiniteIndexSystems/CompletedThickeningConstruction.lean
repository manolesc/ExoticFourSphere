import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningCompletionProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedGaugeGroupRepresentation
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedThickeningConstruction
open InnerProductScale CompletedGaugeGroupConstruction

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ) [Fact ContinuousExtensionProperties] [Fact 𝒮.IsAdmissible] [Fact (7 ≤ k)]
  {G : Type} [Group G] (val : G → 𝒮.algebraScale.CompletedLevel (k + 2))
  {SV : Type} [AddCommGroup SV] [Module ℝ SV] (σV : InnerProductScale SV) (ρ : SA →ₗ[ℝ] SV →ₗ[ℝ] SV)
  (j : ℕ) (hb : 𝒮.algebraScale.IsBoundedBilinear σV σV (k + 2) j j ρ) (h1 : ∀ u, ρ 𝒮.one u = u)
  (h2 : ∀ g h u, ρ (𝒮.mul g h) u = ρ g (ρ h u))
  (hone : val 1 = 𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one) (hmul : ∀ g h, val (g * h) = completedMul 𝒮 k (val g) (val h))

include hb h1 h2 hone hmul in
theorem extendedAction_inv_apply_apply (g : G) (x : σV.CompletedLevel j) : extendedAction 𝒮 k σV ρ j (val g⁻¹) (extendedAction 𝒮 k σV ρ j (val g) x) = x := by
  rw [← extendedAction_completedMul 𝒮 k σV ρ j hb h2, ← hmul, inv_mul_cancel, hone, extendedAction_one 𝒮 k σV ρ j hb h1]

include hb h1 h2 hone hmul in
theorem extendedAction_apply_inv_apply (g : G) (x : σV.CompletedLevel j) : extendedAction 𝒮 k σV ρ j (val g) (extendedAction 𝒮 k σV ρ j (val g⁻¹) x) = x := by
  rw [← extendedAction_completedMul 𝒮 k σV ρ j hb h2, ← hmul, mul_inv_cancel, hone, extendedAction_one 𝒮 k σV ρ j hb h1]

def completedRepresentation : G →* (σV.CompletedLevel j ≃L[ℝ] σV.CompletedLevel j) where
  toFun g := ContinuousLinearEquiv.equivOfInverse (extendedAction 𝒮 k σV ρ j (val g)) (extendedAction 𝒮 k σV ρ j (val g⁻¹))
    (extendedAction_inv_apply_apply 𝒮 k val σV ρ j hb h1 h2 hone hmul g) (extendedAction_apply_inv_apply 𝒮 k val σV ρ j hb h1 h2 hone hmul g)
  map_one' := by
    ext x
    show extendedAction 𝒮 k σV ρ j (val 1) x = x
    rw [hone]
    exact extendedAction_one 𝒮 k σV ρ j hb h1 x
  map_mul' g h := by
    ext x
    show extendedAction 𝒮 k σV ρ j (val (g * h)) x = extendedAction 𝒮 k σV ρ j (val g) (extendedAction 𝒮 k σV ρ j (val h) x)
    rw [hmul]
    exact extendedAction_completedMul 𝒮 k σV ρ j hb h2 _ _ x

theorem completedRepresentation_apply (g : G) (x : σV.CompletedLevel j) :
    completedRepresentation 𝒮 k val σV ρ j hb h1 h2 hone hmul g x = 𝒮.algebraScale.bilinearExtension σV σV (k + 2) j j ρ (val g) x := rfl
end

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  (Θ : ThickeningData SX SY SA SW SP N) (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ)

def completedThickeningOperator (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) : Θ.ExtendedLevel k →L[ℝ] Θ.targetScale.CompletedLevel k :=
  (Θ.operator.completedOperator 𝒮.configScale Θ.sectionScale Θ.targetScale (k + 1) k t x).comp (ContinuousLinearMap.fst ℝ _ _) -
  ∑ i, ((EuclideanSpace.proj i).comp ((ContinuousLinearMap.fst ℝ (RealCoordinateSpace N) (RealCoordinateSpace N)).comp
    (ContinuousLinearMap.snd ℝ (Θ.sectionScale.CompletedLevel (k + 1)) (RealCoordinateSpace N × RealCoordinateSpace N)))).smulRight
    (Θ.targetScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension Θ.targetScale (k + 1) (Θ.thickeningSection i) t x))

theorem completedThickeningOperator_apply (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) (ξ : Θ.ExtendedLevel k) : completedThickeningOperator Θ 𝒮 k t x ξ =
    Θ.operator.completedOperator 𝒮.configScale Θ.sectionScale Θ.targetScale (k + 1) k t x ξ.1 -
    ∑ i, ξ.2.1 i • Θ.targetScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension Θ.targetScale (k + 1) (Θ.thickeningSection i) t x) := by
  simp [completedThickeningOperator]

def completedEvaluation (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) : Θ.ExtendedLevel k →L[ℝ] 𝒮.equationScale.CompletedLevel k :=
  (Θ.sectionScale.continuousExtension 𝒮.equationScale (k + 1) k Θ.sectionInclusion).comp (ContinuousLinearMap.fst ℝ _ _) +
  ∑ i, ((EuclideanSpace.proj i).comp ((ContinuousLinearMap.snd ℝ (RealCoordinateSpace N) (RealCoordinateSpace N)).comp
    (ContinuousLinearMap.snd ℝ (Θ.sectionScale.CompletedLevel (k + 1)) (RealCoordinateSpace N × RealCoordinateSpace N)))).smulRight
    (𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) (Θ.thickeningEquationSection i) t x))

theorem completedEvaluation_apply (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) (ξ : Θ.ExtendedLevel k) : completedEvaluation Θ 𝒮 k t x ξ =
    Θ.sectionScale.continuousExtension 𝒮.equationScale (k + 1) k Θ.sectionInclusion ξ.1 +
    ∑ i, ξ.2.2 i • 𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) (Θ.thickeningEquationSection i) t x) := by
  simp [completedEvaluation]

def completedInnerProduct (t : ℝ) : Θ.ExtendedLevel k →L[ℝ] Θ.ExtendedLevel k →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp ((Θ.sectionScale.continuousExtension Θ.sectionScale (k + 1) 0 (Θ.weight t)).comp (ContinuousLinearMap.fst ℝ _ _))
      ((Θ.sectionScale.inclusion (k + 1) 0).comp (ContinuousLinearMap.fst ℝ _ _)) +
    (innerSL ℝ).bilinearComp ((ContinuousLinearMap.fst ℝ (RealCoordinateSpace N) (RealCoordinateSpace N)).comp (ContinuousLinearMap.snd ℝ _ _))
      ((ContinuousLinearMap.fst ℝ (RealCoordinateSpace N) (RealCoordinateSpace N)).comp (ContinuousLinearMap.snd ℝ _ _)) +
    (innerSL ℝ).bilinearComp ((ContinuousLinearMap.snd ℝ (RealCoordinateSpace N) (RealCoordinateSpace N)).comp (ContinuousLinearMap.snd ℝ _ _))
      ((ContinuousLinearMap.snd ℝ (RealCoordinateSpace N) (RealCoordinateSpace N)).comp (ContinuousLinearMap.snd ℝ _ _))

theorem completedInnerProduct_apply (t : ℝ) (ξ ξ' : Θ.ExtendedLevel k) : completedInnerProduct Θ k t ξ ξ' =
    ⟪Θ.sectionScale.continuousExtension Θ.sectionScale (k + 1) 0 (Θ.weight t) ξ.1, Θ.sectionScale.inclusion (k + 1) 0 ξ'.1⟫ +
    ⟪ξ.2.1, ξ'.2.1⟫ + ⟪ξ.2.2, ξ'.2.2⟫ := by
  simp [completedInnerProduct]
end

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ) [Fact ContinuousExtensionProperties] [hV : Fact 𝒮.IsAdmissible] [hk : Fact (7 ≤ k)]
  (J : Set ℝ) {G : Type} [Group G]
  (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2))
  (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (Θ : ThickeningData SX SY SA SW SP N) (hΘ : Θ.IsAdmissible 𝒮)
  (O₀ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (ε : ℝ) (r : ℕ)

include hΘ in
theorem isBoundedBilinear_sectionRep : 𝒮.algebraScale.IsBoundedBilinear Θ.sectionScale Θ.sectionScale (k + 2) (k + 1) (k + 1) Θ.sectionRep :=
  (hΘ.isTameBilinear_domainRep (k + 2) (k + 1) (by have := hk.out; omega) (by omega)).1
include hΘ in
theorem isBoundedBilinear_targetRep : 𝒮.algebraScale.IsBoundedBilinear Θ.targetScale Θ.targetScale (k + 2) k k Θ.targetRep :=
  (hΘ.isTameBilinear_targetRep (k + 2) k (by have := hk.out; omega) (by omega)).1

def completedThickening : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k) where
  extensionAction := prodRepresentation (completedRepresentation 𝒮 k val Θ.sectionScale Θ.sectionRep (k + 1) (isBoundedBilinear_sectionRep 𝒮 k Θ hΘ) hΘ.rep_one.1 (fun g h => (hΘ.rep_mul g h).1)
    hR.map_one hR.map_mul) 1
  targetAction := completedRepresentation 𝒮 k val Θ.targetScale Θ.targetRep k (isBoundedBilinear_targetRep 𝒮 k Θ hΘ) hΘ.rep_one.2 (fun g h => (hΘ.rep_mul g h).2) hR.map_one hR.map_mul
  kernelOperator := completedThickeningOperator Θ 𝒮 k
  perturbation := completedEvaluation Θ 𝒮 k
  innerProduct := completedInnerProduct Θ k
  domain := {z | z ∈ O₀ ∧ z ∈ 𝒢.domain ∧ Function.Surjective (completedThickeningOperator Θ 𝒮 k z.1 z.2) ∧
    Module.finrank ℝ (completedThickeningOperator Θ 𝒮 k z.1 z.2).ker = r}
  radius := ε

theorem isCompletion_completedThickening : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r (completedThickening 𝒮 k J 𝒢 val hR Θ hΘ O₀ ε r) where
  extensionAction_eq _ _ := rfl
  targetAction_eq _ _ := rfl
  kernelOperator_eq := completedThickeningOperator_apply Θ 𝒮 k
  perturbation_eq := completedEvaluation_apply Θ 𝒮 k
  innerProduct_eq := completedInnerProduct_apply Θ k
  domain_eq := rfl
  radius_eq := rfl
end
end CompletedThickeningConstruction

theorem thickeningCompletionExists [Fact ContinuousExtensionProperties] : ThickeningCompletionExists := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J G _ 𝒢 val hR SW SP _ _ _ _ N Θ hΘ O₀ ε r
  have : Fact 𝒮.IsAdmissible := ⟨hV⟩
  have : Fact (7 ≤ k) := ⟨hk⟩
  exact ⟨_, CompletedThickeningConstruction.isCompletion_completedThickening 𝒮 k J 𝒢 val hR Θ hΘ O₀ ε r⟩

instance instFactThickeningCompletionExists [Fact ContinuousExtensionProperties] : Fact ThickeningCompletionExists := ⟨thickeningCompletionExists⟩
end MonopoleEquations
