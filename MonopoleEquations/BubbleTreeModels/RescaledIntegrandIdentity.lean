import MonopoleEquations.BubbleTreeModels.PairingConvergenceAwayFromBubbles
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem segmentParallelTransport_congr {A A' : GaugePotential r s} {x y : RealFourSpace} (h : EqOn A A' (segment ℝ x y)) : segmentParallelTransport A x y = segmentParallelTransport A' x y := by
  have : IsSegmentParallelTransport A x y = IsSegmentParallelTransport A' x y := by
    funext T
    unfold IsSegmentParallelTransport
    congr 1
    refine propext (forall₂_congr fun σ hσ => ?_)
    rw [h (x := x + σ • (y - x)) (by rw [segment_eq_image']; exact ⟨σ, hσ, rfl⟩)]
  unfold segmentParallelTransport
  rw [this]

theorem rescalingMap_apply (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (y : RealFourSpace) :
    rescalingMap e z lam pq y = z + (lam • (e z ∘L leftRightMulCLM (star pq.1) (star pq.2))) y := by
  simp [rescalingMap]

theorem segmentParallelTransport_rescaledPotential [Fact SegmentParallelTransportProperties] (e : Frame) (A : GaugePotential r s) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ)
    (h1 : ‖pq.1‖ = 1) (h2 : ‖pq.2‖ = 1) (hz : (e z).IsInvertible) (Y Y' : RealFourSpace)
    (hseg : ∀ y ∈ segment ℝ Y Y', (e (rescalingMap e z lam pq y)).IsInvertible) :
    segmentParallelTransport (coordinatePotential (rescaledFrame e z lam pq) (rescaledPotential e A z lam pq)) Y Y' =
      segmentParallelTransport (coordinatePotential e A) (rescalingMap e z lam pq Y) (rescalingMap e z lam pq Y') := by
  have hPC := (Fact.out : SegmentParallelTransportProperties) r s
  have e1 : segmentParallelTransport (coordinatePotential (rescaledFrame e z lam pq) (rescaledPotential e A z lam pq)) Y Y' =
      segmentParallelTransport (pullbackPotential (coordinatePotential e A) (fun u => z + (lam • (e z ∘L leftRightMulCLM (star pq.1) (star pq.2))) u)
        (fun _ => lam • (e z ∘L leftRightMulCLM (star pq.1) (star pq.2)))) Y Y' := by
    refine segmentParallelTransport_congr ?_
    intro y hy
    have := hPC.2.2.1 e A z lam pq y h1 h2 hz (hseg y hy)
    rw [this]
    have hr : rescalingMap e z lam pq = fun u => z + (lam • (e z ∘L leftRightMulCLM (star pq.1) (star pq.2))) u := by
      funext u; exact rescalingMap_apply e z lam pq u
    rw [hr]
  rw [e1, hPC.2.1 (coordinatePotential e A) z _ Y Y', rescalingMap_apply, rescalingMap_apply]

variable (P : QuaternionicRepresentation r s V)

theorem quaternionMul_star_quaternionMul_of_norm_eq_one (hP : P.IsQuaternionicUnitary) {a : ℍ} (ha : ‖a‖ = 1) (w : V) : P.quaternionMul (star a) (P.quaternionMul a w) = w := by
  rw [← ContinuousLinearMap.mul_apply, ← hP.quaternionMul_mul, ChartCutoffEstimates.star_mul_self_eq_one_of_norm_eq_one ha, hP.quaternionMul_one]; rfl

theorem inner_groupAction_quaternionMul_star (hP : P.IsQuaternionicUnitary) (a : ℍ) (X : GaugeAmbientAlgebra r s) (v w : V) :
    ⟪v, P.groupAction X (P.quaternionMul (star a) w)⟫ = ⟪P.quaternionMul a v, P.groupAction X w⟫ := by
  rw [← ContinuousLinearMap.mul_apply, hP.groupAction_commute_quaternionMul, ContinuousLinearMap.mul_apply, hP.inner_quaternionMul_left]

theorem inner_quaternionMul_groupAction_quaternionMul (hP : P.IsQuaternionicUnitary) {a : ℍ} (ha : ‖a‖ = 1) (X : GaugeAmbientAlgebra r s) (v w : V) :
    ⟪P.quaternionMul a v, P.groupAction X (P.quaternionMul a w)⟫ = ⟪v, P.groupAction X w⟫ := by
  rw [← ContinuousLinearMap.mul_apply, hP.groupAction_commute_quaternionMul, ContinuousLinearMap.mul_apply, hP.inner_quaternionMul_left,
    quaternionMul_star_quaternionMul_of_norm_eq_one P hP ha]

theorem integrand_eq_rescaled_integrand [Fact SegmentParallelTransportProperties] (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) (zv : RealFourSpace) {lam : ℝ}
    (hlam : 0 < lam) (S : ℍ × ℍ) (h1 : ‖S.1‖ = 1) (h2 : ‖S.2‖ = 1) (hz : (e zv).IsInvertible)
    (Y Y' : RealFourSpace) (hseg : ∀ y ∈ segment ℝ Y Y', (e (rescalingMap e zv lam S y)).IsInvertible) (χ : RealFourSpace → V)
    (g : GaugeAmbientAlgebra r s) (c rtv βv φz : ℝ) (hrt : rtv = βv) (v : V) :
    φz * (c ^ 2 * rtv * ⟪v, P.groupAction (star (segmentParallelTransport (coordinatePotential e A) (rescalingMap e zv lam S Y) (rescalingMap e zv lam S Y') * g))
      (χ (rescalingMap e zv lam S Y'))⟫) =
    φz * ((c / lam) ^ 2 * βv * ⟪P.quaternionMul S.2 v, P.groupAction (star (segmentParallelTransport (coordinatePotential (rescaledFrame e zv lam S) (rescaledPotential e A zv lam S))
      Y Y' * g)) (lam ^ 2 • P.quaternionMul S.2 (χ (rescalingMap e zv lam S Y')))⟫) := by
  rw [segmentParallelTransport_rescaledPotential e A zv lam S h1 h2 hz Y Y' hseg, hrt, map_smul, inner_smul_right, inner_quaternionMul_groupAction_quaternionMul P hP h2]
  have : lam ≠ 0 := hlam.ne'
  field_simp

end SampleFunctionalConvergence
end MonopoleEquations
