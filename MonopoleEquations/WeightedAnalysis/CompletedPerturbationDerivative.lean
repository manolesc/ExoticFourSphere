import MonopoleEquations.WeightedAnalysis.AlgebraicWellPosedness
import MonopoleEquations.WeightedAnalysis.LinearizationCompletedLevels
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace PerturbedLinearization

variable {SX SY SL SW SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST]

def quadraticLinearization (𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST) (t : ℝ) (u : SX) : SX →ₗ[ℝ] SY := 𝒮.equationQuadratic t u + (𝒮.equationQuadratic t).flip u

lemma equationDeriv_eq (𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST) (t : ℝ) (u v : SX) : 𝒮.equationDeriv t u v = 𝒮.equationLinear t v + quadraticLinearization 𝒮 t u v := by
  simp [ScaledGaugeSliceSystem.equationDeriv, quadraticLinearization, add_assoc]

lemma gaugeFixing_eq (𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST) (t : ℝ) (u v : SX) : 𝒮.gaugeFixing t u v = 𝒮.gaugeFixingLinear t v + 𝒮.gaugeFixingQuadratic t u v := rfl

section
variable [Fact ContinuousExtensionProperties] {𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST}

lemma isBoundedLinear_equationLinear (h : 𝒮.IsWellPosed) (t : ℝ) (k : ℕ) : 𝒮.configScale.IsBoundedLinear 𝒮.equationScale (k + 1) k (𝒮.equationLinear t) := (h.isSmoothFirstOrderPath_linearTerm k).1 t
lemma isBoundedLinear_gaugeFixingLinear (h : 𝒮.IsWellPosed) (t : ℝ) (k : ℕ) : 𝒮.configScale.IsBoundedLinear 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixingLinear t) := (h.isSmoothFirstOrderPath_gaugeFixing k).1 t

lemma isBoundedLinear_quadraticLinearization (h : 𝒮.IsWellPosed) (t : ℝ) (u : SX) (m : ℕ) (hm : 7 ≤ m) : 𝒮.configScale.IsBoundedLinear 𝒮.equationScale m m (quadraticLinearization 𝒮 t u) := by
  obtain ⟨C, hC⟩ := (h.isTameBilinear_quadraticTerm t m m hm le_rfl).1
  refine isBoundedLinear_add _ _ _ _ ⟨C * 𝒮.configScale.levelNorm m u, fun v => hC u v⟩ ⟨C * 𝒮.configScale.levelNorm m u, fun v => ?_⟩
  simp only [LinearMap.flip_apply]
  calc _ ≤ C * 𝒮.configScale.levelNorm m v * 𝒮.configScale.levelNorm m u := hC v u
    _ = _ := by ring

lemma isBoundedLinear_gaugeFixingQuadratic (h : 𝒮.IsWellPosed) (t : ℝ) (u : SX) (m : ℕ) (hm : 7 ≤ m) : 𝒮.configScale.IsBoundedLinear 𝒮.sliceScale m m (𝒮.gaugeFixingQuadratic t u) := by
  obtain ⟨C, hC⟩ := (h.isTameBilinear_gaugeFixingQuadraticTerm t m m hm le_rfl).1
  exact ⟨C * 𝒮.configScale.levelNorm m u, fun v => hC u v⟩
end

section
variable [Fact ContinuousExtensionProperties] [Fact SmoothLiftCalculus] [Fact SliceCompletionValues] [Fact SliceCompletionGlobalAxioms] [Fact PerturbationExtendsToCompletion]
  {𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G} {val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)}

lemma hasFDerivAt_completedPerturbation {N : ℝ → SX → SY} {DN : ℝ → SX → SX →ₗ[ℝ] SY} (hN : 𝒮.IsEquivariantPerturbation N DN)
    (t : ℝ) (x : 𝒮.configScale.CompletedLevel (7 + 1)) :
    HasFDerivAt (𝒮.completedPerturbation N t) ((𝒮.equationScale.inclusion (7 + 1) 7).comp (fderiv ℝ (𝒮.configScale.smoothExtension 𝒮.equationScale (7 + 1) N t) x)) x := by
  have hL := (((Fact.out : SmoothLiftCalculus) SX 𝒮.configScale SY 𝒮.equationScale SY 𝒮.equationScale SY 𝒮.equationScale).1 N hN.extendsSmoothly (7 + 1) le_rfl).1.1
  have hd : DifferentiableAt ℝ (𝒮.configScale.smoothExtension 𝒮.equationScale (7 + 1) N t) x :=
    ((hL.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) x
  exact (𝒮.equationScale.inclusion (7 + 1) 7).hasFDerivAt.comp x hd.hasFDerivAt

variable (hV : 𝒮.IsWellPosed) (hJ : IsOpen J) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val)
include hV hJ hR

lemma fderiv_completedPerturbation_toCompletedLevel {N : ℝ → SX → SY} {DN : ℝ → SX → SX →ₗ[ℝ] SY} (hN : 𝒮.IsEquivariantPerturbation N DN)
    (t : ℝ) (u v : SX) :
    fderiv ℝ (𝒮.completedPerturbation N t) (𝒮.configScale.toCompletedLevel (7 + 1) u) (𝒮.configScale.toCompletedLevel (7 + 1) v) = 𝒮.equationScale.toCompletedLevel 7 (DN t u v) := by
  rw [(hasFDerivAt_completedPerturbation hN t _).fderiv, ContinuousLinearMap.comp_apply,
    ((Fact.out : PerturbationExtendsToCompletion) SX SY SL SW SA ST 𝒮 hV J G 𝒢 val hR hJ).1 N DN hN |>.2.2 t u v (7 + 1) le_rfl,
    inclusion_toCompletedLevel _ (Nat.le_succ 7)]

lemma linearizedEquation_perturbedSystem {n : ℕ} {N : Fin n → ℝ → SX → SY} {DN : Fin n → ℝ → SX → SX →ₗ[ℝ] SY}
    (hN : ∀ j, 𝒮.IsEquivariantPerturbation (N j) (DN j)) (O : Set SX) (l : RealCoordinateSpace n) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (7 + 1)) :
    (𝒮.perturbedSystem N O 𝒢 l).linearizedEquation t x = 𝒢.linearizedEquation t x - ∑ j, l j • fderiv ℝ (𝒮.completedPerturbation (N j) t) x := by
  have hPre : 𝒢.SatisfiesGlobalAxioms := (Fact.out : SliceCompletionGlobalAxioms) SX SY SL SW SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have hF : DifferentiableAt ℝ (𝒢.fieldEquation t) x :=
    ((hPre.contDiff_fieldEquation.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) x
  have hP : ∀ j, DifferentiableAt ℝ (𝒮.completedPerturbation (N j) t) x := fun j =>
    (hasFDerivAt_completedPerturbation (hN j) t x).differentiableAt
  have h : HasFDerivAt (fun x => 𝒢.fieldEquation t x - ∑ j, l j • 𝒮.completedPerturbation (N j) t x)
      (𝒢.linearizedEquation t x - ∑ j, l j • fderiv ℝ (𝒮.completedPerturbation (N j) t) x) x :=
    hF.hasFDerivAt.sub (HasFDerivAt.fun_sum fun j _ => (hP j).hasFDerivAt.const_smul (l j))
  exact h.fderiv

end
end PerturbedLinearization
end MonopoleEquations
