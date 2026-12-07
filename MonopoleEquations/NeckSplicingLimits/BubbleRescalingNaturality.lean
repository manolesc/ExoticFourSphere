import MonopoleEquations.NeckSplicingLimits.RescaledChartSection
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleRescaling
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

structure RescalingHypotheses (e : Frame) (U O : Set RealFourSpace) (A : GaugePotential r s) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ)
    (g : RealFourSpace → GaugeAmbientAlgebra r s) : Prop where
  frame_isSmoothOn : e.IsSmoothOn U
  potential_contDiffOn : ContDiffOn ℝ ∞ A U
  frame_isInvertible : (e z).IsInvertible
  scale_pos : 0 < lam
  norm_fst_eq_one : ‖pq.1‖ = 1
  norm_snd_eq_one : ‖pq.2‖ = 1
  isOpen : IsOpen O
  mapsTo_rescalingMap : MapsTo (rescalingMap e z lam pq) O U
  gauge_isSmoothUnitaryOn : IsSmoothUnitaryOn g O

theorem naturality_of_rescalingHypotheses [h : Fact RescalingNaturality] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {e : Frame} {U O : Set RealFourSpace}
    {A : GaugePotential r s} {z : RealFourSpace} {lam : ℝ} {pq : ℍ × ℍ} {g : RealFourSpace → GaugeAmbientAlgebra r s} (H : RescalingHypotheses e U O A z lam pq g) :
    (rescaledFrame e z lam pq).IsSmoothOn O ∧ ContDiffOn ℝ ∞ (gaugeTransform (rescaledFrame e z lam pq) g (rescaledPotential e A z lam pq)) O ∧
    (frameLeftRightMulConj e z pq).IsInvertible ∧ |(frameLeftRightMulConj e z pq).det| * e.volumeDensity z = 1 ∧ ∀ y ∈ O,
      liftedGauge pq g y ∈ unitary (SpinGaugeMonoid r s) ∧
      (rescaledFrame e z lam pq).volumeDensity y = |(frameLeftRightMulConj e z pq).det| * e.volumeDensity (rescalingMap e z lam pq y) ∧
      ∀ χ : RealFourSpace → DeformationTargetFiber r s V, ContDiffOn ℝ ∞ χ U →
        P.adjointChiralCodiffOperator (rescaledFrame e z lam pq) (gaugeTransform (rescaledFrame e z lam pq) g (rescaledPotential e A z lam pq))
          (fun x => P.targetFiberAction (liftedGauge pq g x) (χ (rescalingMap e z lam pq x))) y =
          lam • P.domainFiberAction (liftedGauge pq g y) (P.adjointChiralCodiffOperator e A χ (rescalingMap e z lam pq y)) := by
  have := h.out r s V P (fun _ => 0) hP e U O A z lam pq g H.frame_isSmoothOn H.potential_contDiffOn H.frame_isInvertible H.scale_pos H.norm_fst_eq_one H.norm_snd_eq_one H.isOpen H.mapsTo_rescalingMap H.gauge_isSmoothUnitaryOn
  obtain ⟨a1, a2, a3, a4, a5⟩ := this
  exact ⟨a1, a2, a3, a4, fun y hy => ⟨(a5 y hy).1, (a5 y hy).2.1, (a5 y hy).2.2.2.2.2.1⟩⟩

theorem domainFiberAction_adjointChiralCodiffOperator_chartSection [Fact RescalingNaturality] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact FiberActionProperties] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {e : Frame}
    {U O : Set RealFourSpace} {A : GaugePotential r s} {z : RealFourSpace} {lam : ℝ} {pq : ℍ × ℍ} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (H : RescalingHypotheses e U O A z lam pq g) {β : RealFourSpace → ℝ} {ψ : RealFourSpace → DeformationTargetFiber r s V} (hβ : ContDiff ℝ ∞ β)
    (hψ : ContDiff ℝ ∞ ψ) (hQO : tsupport β ⊆ O) {y : RealFourSpace} (hy : y ∈ O) :
    P.domainFiberAction (liftedGauge pq g y) (P.adjointChiralCodiffOperator e A (chartSection P e z lam pq g β ψ) (rescalingMap e z lam pq y)) =
      lam⁻¹ ^ 3 • P.adjointChiralCodiffOperator (rescaledFrame e z lam pq) (gaugeTransform (rescaledFrame e z lam pq) g (rescaledPotential e A z lam pq))
        (fun x => β x • ψ x) y := by
  obtain ⟨-, -, hL, -, h5⟩ := naturality_of_rescalingHypotheses P hP H
  have hlam := H.scale_pos
  have hs := contDiff_chartSection P hP lam pq g β ψ (e := e) (z := z) H.isOpen hQO H.gauge_isSmoothUnitaryOn.contDiffOn hβ hψ
  have R := (h5 y hy).2.2 _ hs.contDiffOn
  have hev : (fun x => lam⁻¹ ^ 2 • (β x • ψ x)) =ᶠ[𝓝 y]
      fun x => P.targetFiberAction (liftedGauge pq g x) (chartSection P e z lam pq g β ψ (rescalingMap e z lam pq x)) := by
    filter_upwards [H.isOpen.mem_nhds hy] with x hx
    rw [chartSection_rescalingMap P hP lam pq g β ψ hL hlam.ne', blownUpSection, map_smul, targetFiberAction_targetFiberAction_star P hP (h5 x hx).1]
  have hd : DifferentiableAt ℝ (fun x => lam⁻¹ ^ 2 • (β x • ψ x)) y :=
    ((hβ.smul hψ).const_smul _).differentiable (by simp) y
  rw [← adjointChiralCodiffOperator_congr P hP _ _ hd hev, adjointChiralCodiffOperator_const_smul P hP _ _ _ (χ := fun x => β x • ψ x)
    (((hβ.smul hψ).differentiable (by simp)) y)] at R
  calc _ = lam⁻¹ • (lam • P.domainFiberAction (liftedGauge pq g y) (P.adjointChiralCodiffOperator e A (chartSection P e z lam pq g β ψ) (rescalingMap e z lam pq y))) := by
        rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    _ = _ := by rw [← R, smul_smul]; ring_nf

theorem inner_adjointChiralCodiffOperator_chartSection [Fact RescalingNaturality] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact FiberActionProperties] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {e : Frame}
    {U O : Set RealFourSpace} {A : GaugePotential r s} {z : RealFourSpace} {lam : ℝ} {pq : ℍ × ℍ} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (H : RescalingHypotheses e U O A z lam pq g) {β : RealFourSpace → ℝ} {ψ : RealFourSpace → DeformationTargetFiber r s V} (hβ : ContDiff ℝ ∞ β)
    (hψ : ContDiff ℝ ∞ ψ) (hQO : tsupport β ⊆ O) {y : RealFourSpace} (hy : y ∈ O) (w : DeformationDomainFiber r s V) :
    ⟪P.adjointChiralCodiffOperator e A (chartSection P e z lam pq g β ψ) (rescalingMap e z lam pq y), w⟫ =
      lam⁻¹ ^ 3 * ⟪P.adjointChiralCodiffOperator (rescaledFrame e z lam pq) (gaugeTransform (rescaledFrame e z lam pq) g (rescaledPotential e A z lam pq))
        (fun x => β x • ψ x) y, P.domainFiberAction (liftedGauge pq g y) w⟫ := by
  obtain ⟨-, -, -, -, h5⟩ := naturality_of_rescalingHypotheses P hP H
  rw [← inner_domainFiberAction P hP (h5 y hy).1, domainFiberAction_adjointChiralCodiffOperator_chartSection P hP H hβ hψ hQO hy, real_inner_smul_left]

theorem adjointChiralCodiffOperator_chartSection_eq_zero_of_notMem [Fact DeformationOperatorIsCovariantFirstOrder] [Fact FiberActionProperties] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {e : Frame} {A : GaugePotential r s}
    {z : RealFourSpace} {lam : ℝ} {pq : ℍ × ℍ} {g : RealFourSpace → GaugeAmbientAlgebra r s} {β : RealFourSpace → ℝ} {ψ : RealFourSpace → DeformationTargetFiber r s V}
    (hL : (frameLeftRightMulConj e z pq).IsInvertible) (hlam : lam ≠ 0) {y : RealFourSpace} (hy : y ∉ tsupport β) :
    P.adjointChiralCodiffOperator e A (chartSection P e z lam pq g β ψ) (rescalingMap e z lam pq y) = 0 := by
  rw [← adjointChiralCodiffOperator_congr P hP e A (differentiableAt_const _) (chartSection_eventuallyEq_zero_of_notMem_tsupport P hP lam pq g β ψ hL hlam hy),
    adjointChiralCodiffOperator_zero P hP e A]

end BubbleRescaling
end MonopoleEquations
