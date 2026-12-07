import MonopoleEquations.WeightedAnalysis.CompletedGaugeGroupAction
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedGaugeSystem
open InnerProductScale

variable {SX SY SL SW SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST) (k : ℕ) [Fact ContinuousExtensionProperties] [hV : Fact 𝒮.IsWellPosed] [hk : Fact (7 ≤ k)]

theorem isBoundedBilinear_configAction : 𝒮.algebraScale.IsBoundedBilinear 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configAction :=
  (hV.out.isTameBilinear_configAction (k + 2) (k + 1) (by have := hk.out; omega) (by omega)).1
theorem isBoundedBilinear_equationAction : 𝒮.algebraScale.IsBoundedBilinear 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationAction :=
  (hV.out.isTameBilinear_equationAction (k + 2) k (by have := hk.out; omega) (by omega)).1
theorem isBoundedBilinear_gaugeFixingAction : 𝒮.algebraScale.IsBoundedBilinear 𝒮.sliceScale 𝒮.sliceScale (k + 2) k k 𝒮.gaugeFixingAction :=
  (hV.out.isTameBilinear_gaugeFixingAction (k + 2) k (by have := hk.out; omega) (by omega)).1

def completedSystemEmptyDomain : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) (CompletedGaugeGroup 𝒮 k) where
  configurationAction := completedRepresentation 𝒮 k 𝒮.configScale 𝒮.configAction (k + 1) (isBoundedBilinear_configAction 𝒮 k) hV.out.representation_one.1 (fun g h => (hV.out.representation_mul g h).1)
  equationAction := completedRepresentation 𝒮 k 𝒮.equationScale 𝒮.equationAction k (isBoundedBilinear_equationAction 𝒮 k) hV.out.representation_one.2.1 (fun g h => (hV.out.representation_mul g h).2.1)
  gaugeFixingAction := completedRepresentation 𝒮 k 𝒮.sliceScale 𝒮.gaugeFixingAction k (isBoundedBilinear_gaugeFixingAction 𝒮 k) hV.out.gaugeFixingRepresentation_one hV.out.gaugeFixingRepresentation_mul
  action t g x := completedRepresentation 𝒮 k 𝒮.configScale 𝒮.configAction (k + 1) (isBoundedBilinear_configAction 𝒮 k) hV.out.representation_one.1
      (fun g h => (hV.out.representation_mul g h).1) g x + 𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.inhomogeneousTerm
    (𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covariantDeriv t) g.1) g.1
  expMap := expCompletedGaugeGroup 𝒮 k
  fieldEquation t x := 𝒮.equationScale.toCompletedLevel k (𝒮.equationConst t) + 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear t) x +
    𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) x x
  gaugeFixing t x := 𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixingLinear t) + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.sliceScale (k + 1) (k + 1) k (𝒮.gaugeFixingQuadratic t) x
  domain := ∅

def completedSystem (J : Set ℝ) : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) (CompletedGaugeGroup 𝒮 k) :=
  { completedSystemEmptyDomain 𝒮 k with
    domain := {z | z.1 ∈ J ∧ ((completedSystemEmptyDomain 𝒮 k).gaugeFixing z.1 z.2 ∘L (completedSystemEmptyDomain 𝒮 k).infinitesimalAction z.1 z.2).IsInvertible ∧
      ∀ g, (completedSystemEmptyDomain 𝒮 k).action z.1 g z.2 = z.2 → (completedSystemEmptyDomain 𝒮 k).ActsTrivially g} }

theorem isLevelCompletion_completedSystem (J : Set ℝ) : 𝒮.IsLevelCompletion k J (completedSystem 𝒮 k J) Subtype.val where
  injective := Subtype.val_injective
  range_eq_closure := Subtype.range_coe
  map_one := rfl
  map_mul _ _ := rfl
  val_inv _ := rfl
  configurationAction_eq _ _ := rfl
  equationAction_eq _ _ := rfl
  gaugeFixingAction_eq _ _ := rfl
  action_eq _ _ _ := rfl
  val_expMap _ := rfl
  fieldEquation_eq _ _ := rfl
  gaugeFixing_eq _ _ := rfl
  domain_eq := rfl
end CompletedGaugeSystem

theorem existsSliceCompletion_of_continuousExtensionProperties [Fact ContinuousExtensionProperties] : ExistsSliceCompletion := by
  intro SX SY SL SW SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 h k hk J
  have : Fact 𝒮.IsWellPosed := ⟨h⟩
  have : Fact (7 ≤ k) := ⟨hk⟩
  exact ⟨_, inferInstance, CompletedGaugeSystem.completedSystem 𝒮 k J, Subtype.val, CompletedGaugeSystem.isLevelCompletion_completedSystem 𝒮 k J⟩

instance instFactSliceCompletionExists [Fact ContinuousExtensionProperties] : Fact ExistsSliceCompletion := ⟨existsSliceCompletion_of_continuousExtensionProperties⟩
end MonopoleEquations
