import MonopoleEquations.BubbleTreeModels.LiftedTransitionDistBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

theorem norm_bilinear_sub_le {W1 W2 W3 : Type} [SeminormedAddCommGroup W1] [NormedSpace ℝ W1] [SeminormedAddCommGroup W2]
    [NormedSpace ℝ W2] [SeminormedAddCommGroup W3] [NormedSpace ℝ W3] (Bf : W1 →L[ℝ] W2 →L[ℝ] W3)
    {a a' : W1} {b b' : W2} {M1 M₂ e1 e2 : ℝ} (ha' : ‖a'‖ ≤ M1) (hb : ‖b‖ ≤ M₂) (hab : ‖a - a'‖ ≤ e1)
    (hbb : ‖b - b'‖ ≤ e2) : ‖Bf a b - Bf a' b'‖ ≤ ‖Bf‖ * (e1 * M₂ + M1 * e2) := by
  have e : Bf a b - Bf a' b' = Bf (a - a') b + Bf a' (b - b') := by
    rw [map_sub, ContinuousLinearMap.sub_apply, map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := Bf.le_opNorm₂ (a - a') b
  have h2 := Bf.le_opNorm₂ a' (b - b')
  have hB := norm_nonneg Bf
  have k1 : ‖Bf‖ * ‖a - a'‖ * ‖b‖ ≤ ‖Bf‖ * e1 * M₂ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hab hB) hb (norm_nonneg _) (mul_nonneg hB ((norm_nonneg _).trans hab))
  have k2 : ‖Bf‖ * ‖a'‖ * ‖b - b'‖ ≤ ‖Bf‖ * M1 * e2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left ha' hB) hbb (norm_nonneg _) (mul_nonneg hB ((norm_nonneg _).trans ha'))
  nlinarith

end MonopoleEquations.MomentDistControlledDependence
