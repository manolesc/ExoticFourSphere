import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

def BubbleKernelCutoffEstimate : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι) (K : Set RealFourSpace) (e : ι → Frame)
  (A : ι → GaugePotential r s) (A₀ : GaugePotential r s) (J : Type) [Fintype J] (ψ : J → RealFourSpace → DeformationTargetFiber r s V), K.Finite →
  ContDiff ℝ ∞ A₀ → TendstoSmoothLocally (l : Filter ι) Kᶜ e Frame.flat → TendstoSmoothLocally (l : Filter ι) Kᶜ A A₀ →
  (∀ j, ContDiff ℝ ∞ (ψ j) ∧ (∀ y, P.adjointChiralCodiffOperator Frame.flat A₀ (ψ j) y = 0) ∧ Integrable fun y => ‖ψ j y‖ ^ 2) →
  ∀ η > 0, ∃ β : RealFourSpace → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ Kᶜ ∧ ∀ᶠ n in (l : Filter ι),
    (∀ j (u : RealFourSpace → DeformationDomainFiber r s V), ContinuousOn u (tsupport β) →
      (∫ y in tsupport β, ⟪P.adjointChiralCodiffOperator (e n) (A n) (fun x => β x • ψ j x) y, u y⟫ * (e n).volumeDensity y) ^ 4 ≤
        η ^ 4 * ∫ y in tsupport β, ‖u y‖ ^ 4 * (e n).volumeDensity y) ∧ ∀ i j,
    |(∫ y in tsupport β, ⟪(β y • ψ i y).fst, (β y • ψ j y).fst⟫ * (e n).volumeDensity y) -
      ∫ y, ⟪(ψ i y).fst, (ψ j y).fst⟫| ≤ η ∧
    |(∫ y in tsupport β, ⟪(β y • ψ i y).snd, (β y • ψ j y).snd⟫ * (e n).volumeDensity y) -
      ∫ y, ⟪(ψ i y).snd, (ψ j y).snd⟫| ≤ η

end MonopoleEquations
