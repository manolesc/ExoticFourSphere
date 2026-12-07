import MonopoleEquations.LinearizationLimits.WordSpanProjectorThickening
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorProductRule

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem adjointChiralCodiffOperator_deformationOperator_smul_of_eq_zero (hD : DeformationOperatorLocalCalculus) (hW : FirstOrderOperatorIdentities) (hbil : BilinearProductRule) {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary)
    {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    {g : RealFourSpace → ℝ} {w : RealFourSpace → DeformationDomainFiber r s V} (hg : ContDiffOn ℝ ∞ g U) (hw : ContDiffOn ℝ ∞ w U)
    {x : RealFourSpace} (hx : x ∈ U) (hg0 : g x = 0) :
    P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A fun y => g y • w y) x =
      -(divCovariantDeriv e (0 : Connection ℝ) g x • w x) - (2 : ℝ) • ∑ i, e.directionalDeriv i g x • covariantDerivAlong e (P.domainFiberConnection e A) i w x := by
  have hDA := hD r s V P 0 hP
  obtain ⟨hDp, hDm, hDT, -⟩ := hDA
  obtain ⟨hdt, hmp, hmm⟩ := hDT e U A he hA
  have hUo := he.isOpen
  set v : RealFourSpace → DeformationDomainFiber r s V := fun y => g y • w y with hv
  have hvs : ContDiffOn ℝ ∞ v U := hg.smul hw
  have hdiff : ∀ y ∈ U, DifferentiableAt ℝ v y := fun y hy =>
    (hvs.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hy)
  have hev : P.unperturbedDeformationOperator e A v =ᶠ[𝓝 x] covariantFirstOrderOperator e (P.domainFiberConnection e A) P.deformationSymbol v := by
    filter_upwards [hUo.mem_nhds hx] with y hy
    exact hDp e A v y (hdiff y hy)
  have hds : ContDiffOn ℝ ∞ (covariantFirstOrderOperator e (P.domainFiberConnection e A) P.deformationSymbol v) U :=
    contDiffOn_firstOrderOperator_of_frame he hmp.contDiffOn hvs _
  have hdd : DifferentiableAt ℝ (P.unperturbedDeformationOperator e A v) x :=
    ((hds.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hx)).congr_of_eventuallyEq hev
  have h1 : P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A v) x = -covariantFirstOrderOperator e (P.targetFiberConnection e A) P.adjointDeformationSymbol (P.unperturbedDeformationOperator e A v) x := hDm e A _ x hdd
  rw [h1, (firstOrderOperator_congr hev P.adjointDeformationSymbol).eq_of_nhds, hW.neg_firstOrderOperator_comp_eq he hmp hmm hdt hvs x hx]
  have hv0 : v x = 0 := by simp [hv, hg0]
  rw [hv0]
  simp only [map_zero, Finset.sum_const_zero, smul_zero, sub_zero]
  have hbp : IsParallelBilinear U (0 : Connection ℝ) (P.domainFiberConnection e A) (P.domainFiberConnection e A)
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V) := by
    intro y _ i c u
    simp
  have hl : divCovariantDeriv e (P.domainFiberConnection e A) v x = divCovariantDeriv e (0 : Connection ℝ) g x • w x + g x • divCovariantDeriv e (P.domainFiberConnection e A) w x +
      (2 : ℝ) • ∑ i, covariantDerivAlong e (0 : Connection ℝ) i g x • covariantDerivAlong e (P.domainFiberConnection e A) i w x :=
    hbil.traceSecondCovariantDeriv_bilinear he contDiffOn_const hmp.contDiffOn hbp hg hw x hx
  have h0c : ∀ i, covariantDerivAlong e (0 : Connection ℝ) i g x = e.directionalDeriv i g x := fun i => by simp [covariantDerivAlong]
  rw [hl, hg0]
  simp only [h0c, zero_smul, add_zero]
  abel

end DeformationOperatorProductRule
end MonopoleEquations
