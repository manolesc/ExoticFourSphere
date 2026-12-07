import MonopoleEquations.NeckSplicingLimits.ExtendByZeroIntegral
import MonopoleEquations.NeckSplicingLimits.BubbleRescalingInequalities
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleRescaling
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem integral_comp_rescalingMap {e : Frame} {z : RealFourSpace} {lam : ℝ} {pq : ℍ × ℍ} (hL : (frameLeftRightMulConj e z pq).IsInvertible)
    (hlam : 0 < lam) (F : RealFourSpace → ℝ) :
    ∫ x, F x = ∫ y, |(frameLeftRightMulConj e z pq).det| * lam ^ 4 * F (rescalingMap e z lam pq y) := by
  rw [integral_const_mul]
  have := integral_comp_affineRescale F z hlam.ne' hL
  have h1 : |(frameLeftRightMulConj e z pq).det| ≠ 0 := abs_ne_zero.2 (det_ne_zero_of_isInvertible hL)
  have h2 : lam ^ 4 ≠ 0 := by positivity
  change ∫ y, F (rescalingMap e z lam pq y) = _ at this
  rw [this, abs_of_pos (by positivity : (0 : ℝ) < lam ^ 4)]
  field_simp

section
variable [Fact RescalingNaturality] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact FiberActionProperties] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {e : Frame}
  {U O : Set RealFourSpace} {A : GaugePotential r s} {z : RealFourSpace} {lam : ℝ} {pq : ℍ × ℍ} {g : RealFourSpace → GaugeAmbientAlgebra r s}
  (H : RescalingHypotheses e U O A z lam pq g) {β : RealFourSpace → ℝ} (hβ : ContDiff ℝ ∞ β) (hQO : tsupport β ⊆ O)
include hP H hβ hQO

theorem integral_inner_adjointChiralCodiffOperator_chartSection {ψ : RealFourSpace → DeformationTargetFiber r s V} (hψ : ContDiff ℝ ∞ ψ) (ua : RealFourSpace → DeformationDomainFiber r s V) :
    ∫ x, ⟪P.adjointChiralCodiffOperator e A (chartSection P e z lam pq g β ψ) x, ua x⟫ * e.volumeDensity x =
      ∫ y in tsupport β, ⟪P.adjointChiralCodiffOperator (rescaledFrame e z lam pq) (gaugeTransform (rescaledFrame e z lam pq) g (rescaledPotential e A z lam pq))
        (fun x => β x • ψ x) y, lam • P.domainFiberAction (liftedGauge pq g y) (ua (rescalingMap e z lam pq y))⟫ *
          (rescaledFrame e z lam pq).volumeDensity y := by
  obtain ⟨-, -, hL, -, h5⟩ := naturality_of_rescalingHypotheses P hP H
  have hlam := H.scale_pos
  rw [integral_comp_rescalingMap hL hlam, ← integral_indicator (isClosed_tsupport β).measurableSet]
  congr 1; funext y
  by_cases hy : y ∈ tsupport β
  · rw [indicator_of_mem hy, inner_adjointChiralCodiffOperator_chartSection P hP H hβ hψ hQO (hQO hy), real_inner_smul_right,
      (h5 y (hQO hy)).2.1]
    field_simp
  · rw [indicator_of_notMem hy, adjointChiralCodiffOperator_chartSection_eq_zero_of_notMem P hP hL hlam.ne' hy, inner_zero_left]; ring

theorem integral_inner_fst_chartSection (ψ ψ' : RealFourSpace → DeformationTargetFiber r s V) :
    ∫ x, ⟪(chartSection P e z lam pq g β ψ x).fst, (chartSection P e z lam pq g β ψ' x).fst⟫ * e.volumeDensity x =
      ∫ y in tsupport β, ⟪(β y • ψ y).fst, (β y • ψ' y).fst⟫ * (rescaledFrame e z lam pq).volumeDensity y := by
  obtain ⟨-, -, hL, -, h5⟩ := naturality_of_rescalingHypotheses P hP H
  have hlam := H.scale_pos
  rw [integral_comp_rescalingMap hL hlam, ← integral_indicator (isClosed_tsupport β).measurableSet]
  congr 1; funext y
  rw [inner_fst_chartSection_rescalingMap P hP lam pq g β ψ hQO (fun y hy => (h5 y hy).1) hL hlam.ne' ψ' y]
  by_cases hy : y ∈ tsupport β
  · rw [indicator_of_mem hy, (h5 y (hQO hy)).2.1]
    change _ = ⟪β y • (ψ y).fst, β y • (ψ' y).fst⟫ * _
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp
  · have h0 : β y = 0 := image_eq_zero_of_notMem_tsupport hy
    rw [indicator_of_notMem hy, h0]; ring

theorem integral_inner_snd_chartSection (ψ ψ' : RealFourSpace → DeformationTargetFiber r s V) :
    ∫ x, ⟪(chartSection P e z lam pq g β ψ x).snd, (chartSection P e z lam pq g β ψ' x).snd⟫ * e.volumeDensity x =
      ∫ y in tsupport β, ⟪(β y • ψ y).snd, (β y • ψ' y).snd⟫ * (rescaledFrame e z lam pq).volumeDensity y := by
  obtain ⟨-, -, hL, -, h5⟩ := naturality_of_rescalingHypotheses P hP H
  have hlam := H.scale_pos
  rw [integral_comp_rescalingMap hL hlam, ← integral_indicator (isClosed_tsupport β).measurableSet]
  congr 1; funext y
  rw [inner_snd_chartSection_rescalingMap P hP lam pq g β ψ hQO (fun y hy => (h5 y hy).1) hL hlam.ne' ψ' y]
  by_cases hy : y ∈ tsupport β
  · rw [indicator_of_mem hy, (h5 y (hQO hy)).2.1]
    change _ = ⟪β y • (ψ y).snd, β y • (ψ' y).snd⟫ * _
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp
  · have h0 : β y = 0 := image_eq_zero_of_notMem_tsupport hy
    rw [indicator_of_notMem hy, h0]; ring

theorem setIntegral_norm_pow_four_rescalingMap (hQ : IsCompact (tsupport β)) (ua : RealFourSpace → DeformationDomainFiber r s V) :
    ∫ y in tsupport β, ‖lam • P.domainFiberAction (liftedGauge pq g y) (ua (rescalingMap e z lam pq y))‖ ^ 4 *
      (rescaledFrame e z lam pq).volumeDensity y = ∫ x in rescalingMap e z lam pq '' tsupport β, ‖ua x‖ ^ 4 * e.volumeDensity x := by
  obtain ⟨-, -, hL, -, h5⟩ := naturality_of_rescalingHypotheses P hP H
  have hlam := H.scale_pos
  have hc : IsCompact (rescalingMap e z lam pq '' tsupport β) :=
    hQ.image (contDiff_rescalingMap e z lam pq).continuous
  rw [← integral_indicator hc.isClosed.measurableSet, integral_comp_rescalingMap hL hlam,
    ← integral_indicator (isClosed_tsupport β).measurableSet]
  congr 1; funext y
  have hiff : rescalingMap e z lam pq y ∈ rescalingMap e z lam pq '' tsupport β ↔ y ∈ tsupport β := by
    constructor
    · rintro ⟨y', hy', he⟩
      have := congrArg (inverseRescaledChart e z lam pq) he
      rw [inverseRescaledChart_rescalingMap hL hlam.ne', inverseRescaledChart_rescalingMap hL hlam.ne'] at this
      exact this ▸ hy'
    · intro hy; exact ⟨y, hy, rfl⟩
  by_cases hy : y ∈ tsupport β
  · rw [indicator_of_mem hy, indicator_of_mem (hiff.2 hy), norm_smul,
      norm_domainFiberAction P hP (h5 y (hQO hy)).1, (h5 y (hQO hy)).2.1, Real.norm_eq_abs, abs_of_pos hlam]
    ring
  · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (hiff.1 h))]; ring
end

end BubbleRescaling
end MonopoleEquations
