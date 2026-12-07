import MonopoleEquations.NeckMetricEstimates.OrientationReversingLoop
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FrameChangeInverseSqrt

theorem apply_inverse_of_isInvertible {f : RealFourSpace →L[ℝ] RealFourSpace} (hf : f.IsInvertible) (y : RealFourSpace) : f (f.inverse y) = y :=
  ((hf.inverse_apply_eq).1 rfl).symm

theorem inverse_apply_of_isInvertible {f : RealFourSpace →L[ℝ] RealFourSpace} (hf : f.IsInvertible) (x : RealFourSpace) : f.inverse (f x) = x :=
  hf.inverse_apply_eq.2 rfl

theorem eq_of_apply_eq_of_isInvertible {f : RealFourSpace →L[ℝ] RealFourSpace} (hf : f.IsInvertible) {a b : RealFourSpace} (h : f a = f b) : a = b := by
  rw [← inverse_apply_of_isInvertible hf a, h, inverse_apply_of_isInvertible hf b]

theorem inverseSqrt_frameChangeDerivative_eq [Fact FrameOfMetricCalculus] {θ H θ' H' : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} (A : RealFourSpace →L[ℝ] RealFourSpace)
    (hθ : (θ x).IsInvertible) (hθ' : (θ' (φ x)).IsInvertible) (hH : H x ∈ posDefOperators) (hH' : H' (φ x) ∈ posDefOperators)
    (hA : θ' (φ x) ∘L fderiv ℝ φ x = A ∘L θ x) (v : RealFourSpace) :
    inverseSqrt (H' (φ x)) (frameChangeDerivative (frameOfMetric θ H) (frameOfMetric θ' H') φ x v) = A (inverseSqrt (H x) v) := by
  have he' := ((Fact.out : FrameOfMetricCalculus).isInvertible_frameOfMetric (θ := θ') (H := H') (x := φ x) hθ' hH').1
  have h1 : ∀ w, θ' (φ x) (frameOfMetric θ' H' (φ x) w) = inverseSqrt (H' (φ x)) w := by
    intro w; simp only [frameOfMetric, ContinuousLinearMap.comp_apply]; exact apply_inverse_of_isInvertible hθ' _
  have h2 : θ x (frameOfMetric θ H x v) = inverseSqrt (H x) v := by
    simp only [frameOfMetric, ContinuousLinearMap.comp_apply]; exact apply_inverse_of_isInvertible hθ _
  have h3 := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L (frameOfMetric θ H x v)) hA
  simp only [ContinuousLinearMap.comp_apply] at h3
  rw [← h1, frameChangeDerivative, Frame.coframe]
  simp only [ContinuousLinearMap.comp_apply]
  rw [apply_inverse_of_isInvertible he', h3, h2]

end FrameChangeInverseSqrt

open FrameChangeInverseSqrt in
theorem frameChangeSign_eq_coframeSign [Fact FrameOfMetricCalculus] [Fact InverseSqrtProperties] [Fact OrthogonalComplexStructureFacts] : FrameChangeSignEqCoframeSign := by
  intro θ H θ' H' φ x A hθ hθ' hH hH' hA hmet
  have hP : H x ∈ posDefOperators := hH.1
  have hP' : H' (φ x) ∈ posDefOperators := hH'.1
  have hqi' := ((Fact.out : InverseSqrtProperties).isInvertible_invSqrt_of_mem _ hP').1
  have hc := (Fact.out : InverseSqrtProperties).invSqrt_comm_of_comm _ hP hH.2
  have hc' := (Fact.out : InverseSqrtProperties).invSqrt_comm_of_comm _ hP' hH'.2
  set O := frameChangeDerivative (frameOfMetric θ H) (frameOfMetric θ' H') φ x with hO
  have hk : ∀ v, inverseSqrt (H' (φ x)) (O v) = A (inverseSqrt (H x) v) := inverseSqrt_frameChangeDerivative_eq A hθ hθ' hP hP' hA
  have hn : ∀ v, ‖O v‖ = ‖v‖ := by
    intro v
    have e1 := ((Fact.out : InverseSqrtProperties).isInvertible_invSqrt_of_mem _ hP').2.2.2.2 (O v) (O v)
    have e2 := ((Fact.out : InverseSqrtProperties).isInvertible_invSqrt_of_mem _ hP).2.2.2.2 v v
    rw [hk, hmet] at e1
    rw [e1] at e2
    have : ‖O v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; linarith
    have := congrArg Real.sqrt this
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
  have hnJ := (Fact.out : OrthogonalComplexStructureFacts).norm_complexStructure
  have e0 : ‖O (EuclideanSpace.single 0 1)‖ = 1 := by
    rw [hn]; simp
  refine ⟨fun hAJ => ?_, fun hAJ => ?_⟩
  · have hOJ : ∀ v, O (complexStructure v) = complexStructure (O v) := by
      intro v; apply eq_of_apply_eq_of_isInvertible hqi'
      rw [hk, hc, hAJ, ← hk, hc']
    unfold complexStructureSign
    rw [hOJ, real_inner_self_eq_norm_sq, hnJ, e0]; norm_num
  · have hOJ : ∀ v, O (complexStructure v) = -complexStructure (O v) := by
      intro v; apply eq_of_apply_eq_of_isInvertible hqi'
      rw [hk, hc, hAJ, ← hk, map_neg, hc']
    unfold complexStructureSign
    rw [hOJ, inner_neg_left, real_inner_self_eq_norm_sq, hnJ, e0]; norm_num

instance instFactFrameChangeSignEqCoframeSign [Fact FrameOfMetricCalculus] [Fact InverseSqrtProperties]
    [Fact OrthogonalComplexStructureFacts] : Fact FrameChangeSignEqCoframeSign := ⟨frameChangeSign_eq_coframeSign⟩

end MonopoleEquations
