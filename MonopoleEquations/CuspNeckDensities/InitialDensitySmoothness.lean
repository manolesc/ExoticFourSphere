import MonopoleEquations.CuspNeckDensities.ExpCoordLocalFormAwayFromPuncture
import MonopoleEquations.CuspNeckDensities.ConjCoordLocalFormNearPuncture
import MonopoleEquations.CuspNeckDensities.ExpCoordLocalFormNearPuncture
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.PotentialSmoothness
noncomputable section
namespace MonopoleEquations.PeriodicInitialDensity

section
variable [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties]

lemma exists_contDiffAt_eventuallyEq_initialDensity (P : LengthIndependentData) (hP : P.IsAdmissible) {q0 : ℝ × ℝ × ℂ} (hq : q0 ∈ admissibleDomain P) : ∃ F : ℝ × ℝ × ℂ → ℝ,
    ContDiffAt ℝ ∞ F q0 ∧ ∀ᶠ q in 𝓝 q0, q ∈ admissibleDomain P ∧ initialDensity P.constants q.1 q.2.1 q.2.2 = F q := by
  have hred : latticeReduce q0.1 q0.2.2 = latticeRelativeCoord (realLatticeIndex q0.1 q0.2.2) (imagLatticeIndex q0.2.2) q0 := rfl
  by_cases h1 : ‖latticeRelativeCoord (realLatticeIndex q0.1 q0.2.2) (imagLatticeIndex q0.2.2) q0‖ < 1 / 2
  · by_cases h2 : ‖localCoordAtOne (exp (latticeRelativeCoord (realLatticeIndex q0.1 q0.2.2) (imagLatticeIndex q0.2.2) q0))‖ < Real.exp (-(q0.1 / 2))
    · exact ⟨_, eventuallyEq_potentialViaConjCoord_of_norm_lt_half P hP hq hred h1 h2⟩
    · exact ⟨_, eventuallyEq_potentialViaExpCoord_of_norm_lt_half P hP hq hred h1 (not_lt.1 h2)⟩
  · exact ⟨_, eventuallyEq_potentialViaExpCoord_of_half_le_norm P hP hq hred (not_lt.1 h1)⟩

theorem isOpen_initialDensityDomain (P : LengthIndependentData) (hP : P.IsAdmissible) :
    IsOpen {q : ℝ × ℝ × ℂ | P.baseModulus / 2 < q.1 ∧ q.2.2 ∈ offPunctures q.1 ∧ |q.2.1| * (P.constants.lengthOffset + cuspDepth P.constants q.1 q.2.2) < 1} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨F, -, hev⟩ := exists_contDiffAt_eventuallyEq_initialDensity P hP hq
  exact hev.mono fun _ h => h.1

theorem contDiffOn_initialDensity (P : LengthIndependentData) (hP : P.IsAdmissible) : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℂ => initialDensity P.constants q.1 q.2.1 q.2.2)
    {q | P.baseModulus / 2 < q.1 ∧ q.2.2 ∈ offPunctures q.1 ∧ |q.2.1| * (P.constants.lengthOffset + cuspDepth P.constants q.1 q.2.2) < 1} := by
  intro q hq
  obtain ⟨F, hF, hev⟩ := exists_contDiffAt_eventuallyEq_initialDensity P hP hq
  exact (hF.congr_of_eventuallyEq (hev.mono fun _ h => h.2)).contDiffWithinAt

end
end MonopoleEquations.PeriodicInitialDensity
