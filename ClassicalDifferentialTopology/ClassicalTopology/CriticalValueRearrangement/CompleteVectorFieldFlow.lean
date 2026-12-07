import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.FlowDiffeomorphism
import Mathlib.Analysis.Calculus.ImplicitContDiff

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I M) in
structure FunctionWithCompleteVectorField where
  func : M → ℝ
  vectorField : (x : M) → TangentSpace I x
  contMDiff_func : ContMDiff I 𝓘(ℝ, ℝ) ∞ func
  contMDiff_vectorField : ContMDiff I I.tangent ∞ (fun x => (⟨x, vectorField x⟩ : TangentBundle I M))
  exists_integralCurve : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ vectorField

namespace FunctionWithCompleteVectorField

variable (S : FunctionWithCompleteVectorField I M)

def flowMap (t : ℝ) (x : M) : M := flow S.exists_integralCurve t x

@[simp] lemma flowMap_zero (x : M) : S.flowMap 0 x = x := flow_zero x

def directionalDeriv (x : M) : ℝ := mfderiv I 𝓘(ℝ, ℝ) S.func x (S.vectorField x)

lemma directionalDeriv_def (x : M) : S.directionalDeriv x = mfderiv I 𝓘(ℝ, ℝ) S.func x (S.vectorField x) := rfl

def functionAlongFlowInChart (S : FunctionWithCompleteVectorField I M) (x₀ : M) (v : E × ℝ) : ℝ := S.func (S.flowMap v.2 ((extChartAt I x₀).symm v.1))

lemma functionAlongFlowInChart_apply (S : FunctionWithCompleteVectorField I M) (x₀ : M) (v : E × ℝ) :
    S.functionAlongFlowInChart x₀ v = S.func (S.flowMap v.2 ((extChartAt I x₀).symm v.1)) := rfl

end FunctionWithCompleteVectorField

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
