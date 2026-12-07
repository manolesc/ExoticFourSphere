import MonopoleEquations.GaugeRepresentations.IrreducibleSummands
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations

def quarticCrossInvariant (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : ℝ :=
  ∑ j, doubletMomentSp (fun b => v (.inr b)) 0 j * bifundamentalCrossInner (fun i => v (.inl i)) j
def QuarticCrossInvariantProperties : Prop := ContDiff ℝ ∞ quarticCrossInvariant ∧ (∀ (c : ℝ) v, quarticCrossInvariant (c • v) = c ^ 4 * quarticCrossInvariant v) ∧
  (∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, quarticCrossInvariant (bifundamentalDoubletSecondRep.groupAction g v) = quarticCrossInvariant v) ∧
  (∀ (p : ℍ) v, ‖p‖ = 1 → p.imJ = 0 → p.imK = 0 → quarticCrossInvariant (bifundamentalDoubletSecondRep.quaternionMul p v) = quarticCrossInvariant v) ∧
  (∀ (p : ℍ) v, ‖p‖ = 1 → p.re = 0 → p.imI = 0 → quarticCrossInvariant (bifundamentalDoubletSecondRep.quaternionMul p v) = -quarticCrossInvariant v) ∧
  (∃ C : ℝ, ∀ v, ‖fderiv ℝ quarticCrossInvariant v‖ ≤ C * ‖v‖ ^ 3 ∧ |quarticCrossInvariant v| ≤ C * ‖v‖ ^ 4) ∧
  ∀ R m, bifundamentalCrossInner R m = (Complex.I * ∑ a,
    (crossProduct (bifundamentalPositiveCharge R a) (star (bifundamentalPositiveCharge R a)) - crossProduct (bifundamentalNegativeCharge R a) (star (bifundamentalNegativeCharge R a))) m).re / 2
def complexNormSq {ι : Type} [Fintype ι] (y : ι → ℂ) : ℝ := ∑ i, ‖y i‖ ^ 2
def rankOneMomentMapExcess (Λ : ℝ) (u v : Fin 3 → ℂ) (x x' : Fin 2 → ℂ) : ℝ :=
  vectorEntriesSqSum (fun m => (Complex.I * (crossProduct u (star u) + crossProduct v (star v)) m).re + (realMomentVector x m + realMomentVector x' m) / 2) +
    (1 + Λ) * complexNormSq ((2 : ℂ) • crossProduct u v + complexSymmetricMoment x x') - ((complexNormSq u + complexNormSq v + complexNormSq x + complexNormSq x') / 2) ^ 2
def rankOneQuarticCrossInvariant (u v : Fin 3 → ℂ) (x x' : Fin 2 → ℂ) : ℝ := ∑ m, (realMomentVector x m + realMomentVector x' m) / 2 *
  ((Complex.I * (crossProduct u (star u) - crossProduct v (star v)) m).re / 2)
def RankOneMomentMapExcessCoercive : Prop := ∃ Λ θ₀ m₀ : ℝ, 0 < Λ ∧ 0 < θ₀ ∧ 0 < m₀ ∧
  ∀ (u v : Fin 3 → ℂ) (x x' : Fin 2 → ℂ), u ⬝ᵥ v = 0 → complexNormSq u = complexNormSq v → x 1 = 0 → x' 1 = 0 → complexNormSq x = complexNormSq x' →
    0 ≤ rankOneMomentMapExcess Λ u v x x' ∧ (|rankOneQuarticCrossInvariant u v x x'| ≤ θ₀ * ((complexNormSq u + complexNormSq v + complexNormSq x + complexNormSq x') / 2) ^ 2 →
      m₀ * ((complexNormSq u + complexNormSq v + complexNormSq x + complexNormSq x') / 2) ^ 2 ≤ rankOneMomentMapExcess Λ u v x x')
def momentMapExcess (Λ : ℝ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : ℝ :=
  vectorEntriesSqSum (fun j => bifundamentalDoubletSecondRep.momentMap v 0 (.inl (1, j))) + (1 + Λ) * (vectorEntriesSqSum (fun j => bifundamentalDoubletSecondRep.momentMap v 1 (.inl (1, j))) +
    vectorEntriesSqSum fun j => bifundamentalDoubletSecondRep.momentMap v 2 (.inl (1, j))) - ‖v‖ ^ 4
def momentMapPenalty (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : ℝ := bifundamentalDoubletSecondRep.weightedMomentMapNormSq (Sum.elim ![1, 0] ![1, 1]) v
def RankOneNormalFormOfPenaltyZero : Prop := ∀ v, momentMapPenalty v = 0 → ∃ (u u' : Fin 3 → ℂ) (x x' : Fin 2 → ℂ),
  u ⬝ᵥ u' = 0 ∧ complexNormSq u = complexNormSq u' ∧ x 1 = 0 ∧ x' 1 = 0 ∧ complexNormSq x = complexNormSq x' ∧ ‖v‖ ^ 2 = (complexNormSq u + complexNormSq u' + complexNormSq x + complexNormSq x') / 2 ∧
  (∀ Λ, momentMapExcess Λ v = rankOneMomentMapExcess Λ u u' x x') ∧ quarticCrossInvariant v = rankOneQuarticCrossInvariant u u' x x'
def WeightedMomentExcessLowerBound : Prop := ∃ Λ m θ : ℝ, 0 ≤ Λ ∧ 0 < m ∧ 0 < θ ∧ ∀ τ : ℝ, 0 < τ → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
  ∀ t : GaugeFactor 2 2 → ℝ, t (.inl 1) = 1 / 2 → T₀ ≤ t (.inl 0) → T₀ ≤ t (.inr 0) → T₀ ≤ t (.inr 1) → ∀ v,
    -(τ * ‖v‖ ^ 4) ≤ bifundamentalDoubletSecondRep.weightedMomentMapNormSq t v + Λ * (∑ α : GaugeAlgebraBasisIndex 2 2, t α.factor * bifundamentalDoubletSecondRep.momentMap v 1 α ^ 2 +
      ∑ α : GaugeAlgebraBasisIndex 2 2, t α.factor * bifundamentalDoubletSecondRep.momentMap v 2 α ^ 2) - ‖v‖ ^ 4 / 2 ∧
    (|quarticCrossInvariant v| ≤ θ * ‖v‖ ^ 4 → (m - τ) * ‖v‖ ^ 4 ≤ bifundamentalDoubletSecondRep.weightedMomentMapNormSq t v +
      Λ * (∑ α : GaugeAlgebraBasisIndex 2 2, t α.factor * bifundamentalDoubletSecondRep.momentMap v 1 α ^ 2 + ∑ α : GaugeAlgebraBasisIndex 2 2, t α.factor * bifundamentalDoubletSecondRep.momentMap v 2 α ^ 2) -
      ‖v‖ ^ 4 / 2)
def MomentMapNormSqLowerBounds : Prop :=
  (∀ t : GaugeFactor 2 1 → ℝ, 1 ≤ t (.inl 0) → 1 / 2 ≤ t (.inl 1) → 1 ≤ t (.inr 0) → ∀ v, 1 * ‖v‖ ^ 4 ≤ bifundamentalRep.weightedMomentMapNormSq t v) ∧
  (∀ t : GaugeFactor 2 2 → ℝ, 1 ≤ t (.inl 0) → 1 / 2 ≤ t (.inl 1) → 1 ≤ t (.inr 0) → 1 ≤ t (.inr 1) →
    ∀ v, 1 / 9 * ‖v‖ ^ 4 ≤ bifundamentalDoubletSecondRep.weightedMomentMapNormSq t v) ∧
  ∀ t : GaugeFactor 2 2 → ℝ, 1 ≤ t (.inl 0) → 1 / 2 ≤ t (.inl 1) → 1 ≤ t (.inr 0) → 2 ≤ t (.inr 1) →
    ∀ v, 1 / 3 * ‖v‖ ^ 4 ≤ bifundamentalDoubletFirstRep.weightedMomentMapNormSq t v
end MonopoleEquations
