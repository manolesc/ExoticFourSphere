import MonopoleEquations.WeightedAnalysis.CompletedGaugeGroup
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedGaugeSystem
open InnerProductScale

variable {SX SY SL SW SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST) (k : ℕ) [Fact ContinuousExtensionProperties] [hV : Fact 𝒮.IsWellPosed] [hk : Fact (7 ≤ k)]

section
variable {SV : Type} [AddCommGroup SV] [Module ℝ SV] (σV : InnerProductScale SV) (ρ : SA →ₗ[ℝ] SV →ₗ[ℝ] SV)
  (j : ℕ) (hb : 𝒮.algebraScale.IsBoundedBilinear σV σV (k + 2) j j ρ) (h1 : ∀ u, ρ 𝒮.one u = u)
  (h2 : ∀ g h u, ρ (𝒮.mul g h) u = ρ g (ρ h u))

def extendedAction : 𝒮.algebraScale.CompletedLevel (k + 2) →L[ℝ] σV.CompletedLevel j →L[ℝ] σV.CompletedLevel j := 𝒮.algebraScale.bilinearExtension σV σV (k + 2) j j ρ

include hb h1 in
theorem extendedAction_one (x : σV.CompletedLevel j) : extendedAction 𝒮 k σV ρ j (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one) x = x := by
  refine (denseRange_toCompletedLevel σV j).induction_on (p := fun x => extendedAction 𝒮 k σV ρ j (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one) x = x) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  simp only [extendedAction, bilinearExtension_toCompletedLevel _ _ _ _ _ _ _ hb, h1]

include hb h2 in
theorem extendedAction_mul (a b : 𝒮.algebraScale.CompletedLevel (k + 2)) (x : σV.CompletedLevel j) :
    extendedAction 𝒮 k σV ρ j (completedMul 𝒮 k a b) x = extendedAction 𝒮 k σV ρ j a (extendedAction 𝒮 k σV ρ j b x) := by
  refine (denseRange_toCompletedLevel σV j).induction_on
    (p := fun x => extendedAction 𝒮 k σV ρ j (completedMul 𝒮 k a b) x = extendedAction 𝒮 k σV ρ j a (extendedAction 𝒮 k σV ρ j b x)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  refine (denseRange_toCompletedLevel 𝒮.algebraScale (k + 2)).induction_on₂
    (p := fun a b => extendedAction 𝒮 k σV ρ j (completedMul 𝒮 k a b) (σV.toCompletedLevel j u) = extendedAction 𝒮 k σV ρ j a (extendedAction 𝒮 k σV ρ j b (σV.toCompletedLevel j u)))
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ a b
  intro g h
  simp only [completedMul_toCompletedLevel, extendedAction, bilinearExtension_toCompletedLevel _ _ _ _ _ _ _ hb, h2]

include hb h1 h2 in
theorem extendedAction_inv_apply_self (a : CompletedGaugeGroup 𝒮 k) (x : σV.CompletedLevel j) : extendedAction 𝒮 k σV ρ j (a⁻¹).1 (extendedAction 𝒮 k σV ρ j a.1 x) = x := by
  rw [← extendedAction_mul 𝒮 k σV ρ j hb h2, ← val_mul, inv_mul_cancel, val_one, extendedAction_one 𝒮 k σV ρ j hb h1]

include hb h1 h2 in
theorem extendedAction_apply_inv_self (a : CompletedGaugeGroup 𝒮 k) (x : σV.CompletedLevel j) : extendedAction 𝒮 k σV ρ j a.1 (extendedAction 𝒮 k σV ρ j (a⁻¹).1 x) = x := by
  rw [← extendedAction_mul 𝒮 k σV ρ j hb h2, ← val_mul, mul_inv_cancel, val_one, extendedAction_one 𝒮 k σV ρ j hb h1]

def completedRepresentation : CompletedGaugeGroup 𝒮 k →* (σV.CompletedLevel j ≃L[ℝ] σV.CompletedLevel j) where
  toFun a := ContinuousLinearEquiv.equivOfInverse (extendedAction 𝒮 k σV ρ j a.1) (extendedAction 𝒮 k σV ρ j (a⁻¹).1)
    (extendedAction_inv_apply_self 𝒮 k σV ρ j hb h1 h2 a) (extendedAction_apply_inv_self 𝒮 k σV ρ j hb h1 h2 a)
  map_one' := by
    ext x
    exact extendedAction_one 𝒮 k σV ρ j hb h1 x
  map_mul' a b := by
    ext x
    exact extendedAction_mul 𝒮 k σV ρ j hb h2 a.1 b.1 x

theorem completedRepresentation_apply (a : CompletedGaugeGroup 𝒮 k) (x : σV.CompletedLevel j) :
    completedRepresentation 𝒮 k σV ρ j hb h1 h2 a x = 𝒮.algebraScale.bilinearExtension σV σV (k + 2) j j ρ a.1 x := rfl
end

section
theorem continuous_expCompletedLevel : Continuous (𝒮.expCompletedLevel (k + 2)) := by
  let : NormedAlgebra ℚ (𝒮.algebraScale.CompletedLevel (k + 2) →L[ℝ] 𝒮.algebraScale.CompletedLevel (k + 2)) := NormedAlgebra.restrictScalars ℚ ℝ _
  unfold ScaledGaugeSliceSystem.expCompletedLevel
  exact (NormedSpace.exp_continuous.comp (ContinuousLinearMap.continuous _)).clm_apply continuous_const

theorem expCompletedLevel_mem_gaugeGroupClosure (ξ : 𝒮.infinitesimalScale.CompletedLevel (k + 2)) :
    𝒮.expCompletedLevel (k + 2) (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge ξ) ∈ gaugeGroupClosure 𝒮 k := by
  refine (denseRange_toCompletedLevel 𝒮.infinitesimalScale (k + 2)).induction_on
    (p := fun ξ => 𝒮.expCompletedLevel (k + 2) (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge ξ) ∈ gaugeGroupClosure 𝒮 k) ξ
    (isClosed_closure.preimage ((continuous_expCompletedLevel 𝒮 k).comp (ContinuousLinearMap.continuous _))) ?_
  intro ξ'
  simp only [continuousExtension_toCompletedLevel _ _ _ _ _ (hV.out.isBoundedLinear_generatorEmbedding (k + 2))]
  exact subset_closure (hV.out.exp_mem (k + 2) (by have := hk.out; omega) ξ')

def expCompletedGaugeGroup (ξ : 𝒮.infinitesimalScale.CompletedLevel (k + 2)) : CompletedGaugeGroup 𝒮 k := ⟨_, expCompletedLevel_mem_gaugeGroupClosure 𝒮 k ξ⟩
end
end CompletedGaugeSystem
end MonopoleEquations
