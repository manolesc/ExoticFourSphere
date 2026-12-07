import MonopoleEquations.WeightedAnalysis.CompletedPerturbationDerivative
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace PerturbedLinearization

variable {SX SY SL SW SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST]

def perturbedLinearization (𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST) {n : ℕ} (N : Fin n → ℝ → SX → SY) (l : RealCoordinateSpace n) (t : ℝ) (u : SX)
    (k : ℕ) : 𝒮.configScale.CompletedLevel (k + 1) →L[ℝ] 𝒮.equationScale.CompletedLevel k :=
  𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear t) + (𝒮.equationScale.inclusion (k + 1) k).comp
    (𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) (k + 1) (quadraticLinearization 𝒮 t u) -
      ∑ j, l j • fderiv ℝ (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) (N j) t) (𝒮.configScale.toCompletedLevel (k + 1) u))

def gaugeFixingLinearization (𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST) (t : ℝ) (u : SX) (k : ℕ) : 𝒮.configScale.CompletedLevel (k + 1) →L[ℝ] 𝒮.sliceScale.CompletedLevel k :=
  𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixingLinear t) + (𝒮.sliceScale.inclusion (k + 1) k).comp
    (𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) (k + 1) (𝒮.gaugeFixingQuadratic t u))

section
variable [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SmoothLiftCalculus] [Fact SliceCompletionValues] [Fact SliceCompletionGlobalAxioms] [Fact PerturbationExtendsToCompletion]
  {𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G} {val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)}
  (hV : 𝒮.IsWellPosed) (hJ : IsOpen J) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val)
  {n : ℕ} {N : Fin n → ℝ → SX → SY} {DN : Fin n → ℝ → SX → SX →ₗ[ℝ] SY}
  (hN : ∀ j, 𝒮.IsEquivariantPerturbation (N j) (DN j)) (O : Set SX) (l : RealCoordinateSpace n) (t : ℝ) (u : SX)
include hV hJ hR hN

lemma linearizedEquation_perturbedSystem_toCompletedLevel (v : SX) :
    (𝒮.perturbedSystem N O 𝒢 l).linearizedEquation t (𝒮.configScale.toCompletedLevel (7 + 1) u) (𝒮.configScale.toCompletedLevel (7 + 1) v) =
      𝒮.equationScale.toCompletedLevel 7 (𝒮.equationDeriv t u v - ∑ j, l j • DN j t u v) := by
  have hv := ((Fact.out : SliceCompletionValues) SX SY SL SW SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR).2.2.2.2 t u
  rw [linearizedEquation_perturbedSystem hV hJ hR hN, ContinuousLinearMap.sub_apply, hv.2.2.2.2.2.1, continuousExtension_toCompletedLevel _ _ _ hv.2.2.1,
    map_sub, map_sum, ContinuousLinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.smul_apply, fderiv_completedPerturbation_toCompletedLevel hV hJ hR (hN j), map_smul]

omit hN in
lemma gaugeFixing_toCompletedLevel (v : SX) : 𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (7 + 1) u) (𝒮.configScale.toCompletedLevel (7 + 1) v) = 𝒮.sliceScale.toCompletedLevel 7 (𝒮.gaugeFixing t u v) := by
  have hv := ((Fact.out : SliceCompletionValues) SX SY SL SW SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR).2.2.2.2 t u
  rw [hv.2.2.2.2.2.2, continuousExtension_toCompletedLevel _ _ _ hv.2.2.2.1]

lemma perturbedLinearization_toCompletedLevel (k : ℕ) (hk : 7 ≤ k) (v : SX) :
    perturbedLinearization 𝒮 N l t u k (𝒮.configScale.toCompletedLevel (k + 1) v) = 𝒮.equationScale.toCompletedLevel k (𝒮.equationDeriv t u v - ∑ j, l j • DN j t u v) := by
  have hD : ∀ j, fderiv ℝ (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) (N j) t) (𝒮.configScale.toCompletedLevel (k + 1) u) (𝒮.configScale.toCompletedLevel (k + 1) v) =
      𝒮.equationScale.toCompletedLevel (k + 1) (DN j t u v) := fun j =>
    ((Fact.out : PerturbationExtendsToCompletion) SX SY SL SW SA ST 𝒮 hV J G 𝒢 val hR hJ).1 _ _ (hN j) |>.2.2 t u v (k + 1)
      (by omega)
  simp only [perturbedLinearization, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  rw [continuousExtension_toCompletedLevel _ _ _ (isBoundedLinear_equationLinear hV t k), continuousExtension_toCompletedLevel _ _ _ (isBoundedLinear_quadraticLinearization hV t u (k + 1) (by omega))]
  simp only [hD]
  rw [equationDeriv_eq]
  simp only [map_sub, map_add, map_sum, map_smul, inclusion_toCompletedLevel _ (Nat.le_succ k)]
  abel

lemma inclusion_perturbedLinearization (k : ℕ) (hk : 7 ≤ k) (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒮.equationScale.inclusion k 7 (perturbedLinearization 𝒮 N l t u k x) =
      (𝒮.perturbedSystem N O 𝒢 l).linearizedEquation t (𝒮.configScale.toCompletedLevel (7 + 1) u) (𝒮.configScale.inclusion (k + 1) (7 + 1) x) := by
  have := continuousLinearMap_ext_of_toCompletedLevel 𝒮.configScale (k + 1) ((𝒮.equationScale.inclusion k 7).comp (perturbedLinearization 𝒮 N l t u k))
    (((𝒮.perturbedSystem N O 𝒢 l).linearizedEquation t (𝒮.configScale.toCompletedLevel (7 + 1) u)).comp (𝒮.configScale.inclusion (k + 1) (7 + 1))) (fun v => by
      simp only [ContinuousLinearMap.comp_apply]
      rw [perturbedLinearization_toCompletedLevel hV hJ hR hN l t u k hk, inclusion_toCompletedLevel _ hk, inclusion_toCompletedLevel _ (by omega), linearizedEquation_perturbedSystem_toCompletedLevel hV hJ hR hN O l t u]) x
  simpa using this

omit hN in
lemma gaugeFixingLinearization_toCompletedLevel (k : ℕ) (hk : 7 ≤ k) (v : SX) : gaugeFixingLinearization 𝒮 t u k (𝒮.configScale.toCompletedLevel (k + 1) v) = 𝒮.sliceScale.toCompletedLevel k (𝒮.gaugeFixing t u v) := by
  simp only [gaugeFixingLinearization, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
  rw [continuousExtension_toCompletedLevel _ _ _ (isBoundedLinear_gaugeFixingLinear hV t k), continuousExtension_toCompletedLevel _ _ _ (isBoundedLinear_gaugeFixingQuadratic hV t u (k + 1) (by omega)),
    inclusion_toCompletedLevel _ (Nat.le_succ k), gaugeFixing_eq, map_add]

omit hN in
lemma inclusion_gaugeFixingLinearization_eq_gaugeFixing (k : ℕ) (hk : 7 ≤ k) (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒮.sliceScale.inclusion k 7 (gaugeFixingLinearization 𝒮 t u k x) = 𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (7 + 1) u) (𝒮.configScale.inclusion (k + 1) (7 + 1) x) := by
  have := continuousLinearMap_ext_of_toCompletedLevel 𝒮.configScale (k + 1) ((𝒮.sliceScale.inclusion k 7).comp (gaugeFixingLinearization 𝒮 t u k))
    ((𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (7 + 1) u)).comp (𝒮.configScale.inclusion (k + 1) (7 + 1))) (fun v => by
      simp only [ContinuousLinearMap.comp_apply]
      rw [gaugeFixingLinearization_toCompletedLevel hV hJ hR t u k hk, inclusion_toCompletedLevel _ hk, inclusion_toCompletedLevel _ (by omega), gaugeFixing_toCompletedLevel hV hJ hR t u]) x
  simpa using this

end
end PerturbedLinearization
end MonopoleEquations
