import MonopoleEquations.RadialAndCylinderGauges.ReflectionCovariantOperators
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ReflectionSymmetryActions
open PlanarFieldEquations

section
variable [Fact WarpedFrameFormulas] [Fact FrameChangeActionProperties] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (hU : ∀ z ∈ U, negConj z ∈ U)
    (hinv : ∀ z ∈ U, m.logConformalFactor (negConj z) = m.logConformalFactor z ∧ m.firstFiberWarp (negConj z) = m.firstFiberWarp z ∧ m.secondFiberWarp (negConj z) = m.secondFiberWarp z)
include hm hU hinv

theorem linearizedEquations_fieldPullback {c v : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) (hv : ContDiffOn ℝ ∞ v U) {z : ℂ} (hz : z ∈ U)
    (t : GaugeFactor 2 2 → ℝ) :
    linearizedEquations t m (fieldPullback negConj (fun _ => reflectionLift) c) (fieldPullback negConj (fun _ => reflectionLift) v) z =
      equationSymmetryAction reflectionLift (linearizedEquations t m c v (negConj z)) := by
  have h := deformationOperator_fieldPullback_negConj hm hU hinv hc hv (complexEmbedding_mem_preimage hz) t
  simp only [reflectionFrameChange_complexEmbedding] at h
  obtain ⟨-, h2, h3⟩ := h
  simp only [linearizedEquations, equationSymmetryAction_eq]
  rw [h2, h3]
  rfl

theorem gaugeFixingCondition_fieldPullback {c v : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) (hv : ContDiffOn ℝ ∞ v U) {z : ℂ} (hz : z ∈ U)
    (t : GaugeFactor 2 2 → ℝ) :
    gaugeFixingCondition t m (fieldPullback negConj (fun _ => reflectionLift) c) (fieldPullback negConj (fun _ => reflectionLift) v) z =
      InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 (gaugeFixingCondition t m c v (negConj z)) := by
  have h := codiffSelfDualOperator_fieldPullback_negConj hm hU hinv hc hv (complexEmbedding_mem_preimage hz)
  rw [reflectionFrameChange_complexEmbedding] at h
  simp only [gaugeFixingCondition, h, fieldPullback, fieldSymmetryAction_snd, infinitesimalActionDual_positiveAction_reflectionLift, InfinitesimalGaugeAlgebra.couplingScale_adjointAction, map_sub, map_smul]
  simp [orthogonalSumProd]

end

end ReflectionSymmetryActions
open ReflectionSymmetryActions PlanarFieldEquations

theorem reflectionCovariance [Fact WarpedFrameFormulas] [Fact FrameChangeActionProperties] : ReflectionCovariance := by
  intro m U hm hU hinv c hc
  exact ⟨contDiffOn_fieldPullback hU hc, fun z hz => ⟨fun t₀ t' => fieldEquations_fieldPullback hm hU hinv hc hz _,
    fun g hg => gaugeAction_conj_fieldPullback hm hU hinv hz hg,
    fun v hv t₀ t' => ⟨linearizedEquations_fieldPullback hm hU hinv hc hv hz _, gaugeFixingCondition_fieldPullback hm hU hinv hc hv hz _⟩⟩⟩

instance instFactTauCovariance [Fact WarpedFrameFormulas] [Fact FrameChangeActionProperties] : Fact ReflectionCovariance := ⟨reflectionCovariance⟩

end MonopoleEquations
