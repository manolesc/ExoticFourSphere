import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedGaugeGroupRepresentation
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedGaugeGroupConstruction
open InnerProductScale

variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ) [Fact ContinuousExtensionProperties] [hV : Fact 𝒮.IsAdmissible] [hk : Fact (7 ≤ k)]

theorem isBoundedBilinear_configRep : 𝒮.algebraScale.IsBoundedBilinear 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep :=
  (hV.out.configRep_isTameBilinear (k + 2) (k + 1) (by have := hk.out; omega) (by omega)).1
theorem isBoundedBilinear_equationRep : 𝒮.algebraScale.IsBoundedBilinear 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep :=
  (hV.out.equationRep_isTameBilinear (k + 2) k (by have := hk.out; omega) (by omega)).1
theorem isBoundedBilinear_infinitesimalGaugeRep : 𝒮.algebraScale.IsBoundedBilinear 𝒮.infinitesimalScale 𝒮.infinitesimalScale (k + 2) k k 𝒮.infinitesimalGaugeRep :=
  (hV.out.infinitesimalGaugeRep_isTameBilinear (k + 2) k (by have := hk.out; omega) (by omega)).1

def completedSystemUnrestricted : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) (CompletedGaugeGroup 𝒮 k) where
  configurationAction := completedGroupRepresentation 𝒮 k 𝒮.configScale 𝒮.configRep (k + 1) (isBoundedBilinear_configRep 𝒮 k) hV.out.representation_one.1 (fun g h => (hV.out.representation_mul g h).1)
  equationAction := completedGroupRepresentation 𝒮 k 𝒮.equationScale 𝒮.equationRep k (isBoundedBilinear_equationRep 𝒮 k) hV.out.representation_one.2.1 (fun g h => (hV.out.representation_mul g h).2.1)
  gaugeFixingAction := completedGroupRepresentation 𝒮 k 𝒮.infinitesimalScale 𝒮.infinitesimalGaugeRep k (isBoundedBilinear_infinitesimalGaugeRep 𝒮 k) hV.out.representation_one.2.2 (fun g h => (hV.out.representation_mul g h).2.2)
  action t g x := completedGroupRepresentation 𝒮 k 𝒮.configScale 𝒮.configRep (k + 1) (isBoundedBilinear_configRep 𝒮 k) hV.out.representation_one.1
      (fun g h => (hV.out.representation_mul g h).1) g x + 𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.derivCoupling
    (𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covDeriv t) g.1) g.1
  expMap := completedGroupExp 𝒮 k
  fieldEquation t x := 𝒮.equationScale.toCompletedLevel k (𝒮.constantTerm t) + 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t) x +
    𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) x x
  gaugeFixing t x := 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceBaseOperator t) + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.infinitesimalScale (k + 1) (k + 1) k 𝒮.sliceCorrection x
  domain := ∅

def completedSystem (J : Set ℝ) : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) (CompletedGaugeGroup 𝒮 k) :=
  { completedSystemUnrestricted 𝒮 k with
    domain := {z | z.1 ∈ J ∧ ((completedSystemUnrestricted 𝒮 k).gaugeFixing z.1 z.2 ∘L (completedSystemUnrestricted 𝒮 k).infinitesimalAction z.1 z.2).IsInvertible ∧
      ∀ g, (completedSystemUnrestricted 𝒮 k).action z.1 g z.2 = z.2 → (completedSystemUnrestricted 𝒮 k).ActsTrivially g} }

theorem isLevelCompletion_completedSystem (J : Set ℝ) : 𝒮.IsLevelCompletion k J (completedSystem 𝒮 k J) Subtype.val where
  val_injective := Subtype.val_injective
  range_eq_closure := Subtype.range_coe
  map_one := rfl
  map_mul _ _ := rfl
  map_inv _ := rfl
  configurationAction_eq _ _ := rfl
  equationAction_eq _ _ := rfl
  gaugeFixingAction_eq _ _ := rfl
  action_eq _ _ _ := rfl
  expMap_eq_exp _ := rfl
  fieldEquation_eq _ _ := rfl
  gaugeFixing_eq _ _ := rfl
  domain_eq := rfl
end CompletedGaugeGroupConstruction

theorem existsLevelCompletion_of_continuousExtensionProperties [Fact ContinuousExtensionProperties] : ExistsLevelCompletion := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 h k hk J
  have : Fact 𝒮.IsAdmissible := ⟨h⟩
  have : Fact (7 ≤ k) := ⟨hk⟩
  exact ⟨_, inferInstance, CompletedGaugeGroupConstruction.completedSystem 𝒮 k J, Subtype.val, CompletedGaugeGroupConstruction.isLevelCompletion_completedSystem 𝒮 k J⟩

instance instFactGaugeSystemCompletionExists [Fact ContinuousExtensionProperties] : Fact ExistsLevelCompletion := ⟨existsLevelCompletion_of_continuousExtensionProperties⟩
end MonopoleEquations
