import MonopoleEquations.ConnectionsAndCurvature.EnergyDensityIntegrandContinuity
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CutoffEnergyDensityEstimate

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

section
variable (M : CompatibleMetric B) (ζ f : X → ℝ) (u : Configuration 𝒜 r s V)
def cutoffSqMomentDensity : 𝒜.LocalFamily ℝ := fun a x => 𝒜.localize ζ a x ^ 2 * M.antiholomorphicMomentDensity (1 / 4) f u a x
def cutoffSqTwistedCovDerivNormSq : 𝒜.LocalFamily ℝ := fun a x => 𝒜.localize ζ a x ^ 2 * ‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2
def cutoffDerivSqMulMatterNormSq : 𝒜.LocalFamily ℝ := fun a x =>
  (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 + 𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2) *
    ‖u.matterField a x‖ ^ 2
def weightedCutoffSqMomentDensity : 𝒜.LocalFamily ℝ := fun a x =>
  𝒜.localize ζ a x ^ 2 * Real.exp (-2 * (1 / 4) * 𝒜.localize f a x) * M.antiholomorphicMomentDensity (1 / 4) f u a x
def weightedSymbolErrorDensity : 𝒜.LocalFamily ℝ := fun a x => 𝒜.localize (fun p => ζ p ^ 2) a x *
    Real.exp (-2 * (1 / 4) * 𝒜.localize f a x) * (-‖principalSymbol P.symbol (M.twistedCovariantDeriv (1 / 4) f u a x)‖ ^ 2 +
      P.currentDivergenceError 1 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) +
      P.currentDivergenceError 2 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x))
def weightedCutoffGradInnerCurrent : 𝒜.LocalFamily ℝ := fun a x => Real.exp (-2 * (1 / 4) * 𝒜.localize f a x) *
    ⟪covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize (fun p => ζ p ^ 2) a) x,
      P.selfDualCurrent 1 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) + P.selfDualCurrent 2 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)⟫
def weightedMomentSymbolErrorDensity : 𝒜.LocalFamily ℝ := fun a x => 𝒜.localize (fun p => ζ p ^ 2) a x *
    Real.exp (-2 * (1 / 4) * 𝒜.localize f a x) * (M.antiholomorphicMomentDensity (1 / 4) f u a x -
      ‖principalSymbol P.symbol (M.twistedCovariantDeriv (1 / 4) f u a x)‖ ^ 2 +
      P.currentDivergenceError 1 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) +
      P.currentDivergenceError 2 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x))
end

theorem tsupport_sq_subset {ζ : X → ℝ} : tsupport (fun p => ζ p ^ 2) ⊆ tsupport ζ :=
  closure_mono fun p hp => Function.mem_support.2 fun h0 =>
    (Function.mem_support.1 hp) (by simp [h0])

theorem antiholomorphicPartNormSq_nonneg_and_le_momentDensity (M : CompatibleMetric B) {t : GaugeFactor r s → ℝ} {Ω : Set X} {f : X → ℝ} {u : Configuration 𝒜 r s V}
    (ht : ∀ φ, 0 ≤ t φ) (hsol : ∀ a, P.IsConformallyRescaledSolutionOn t (𝒜.localize f a) (M.frame a) (𝒜.chartTargetOver Ω a) (u.potential a) (u.matterField a)) :
    ∀ a, ∀ x ∈ 𝒜.chartTargetOver Ω a, 0 ≤ P.antiholomorphicPartNormSq (M.twistedCovariantDeriv (1 / 4) f u a x) ∧
      P.antiholomorphicPartNormSq (M.twistedCovariantDeriv (1 / 4) f u a x) ≤ M.antiholomorphicMomentDensity (1 / 4) f u a x := by
  intro a x hx
  refine ⟨antiholomorphicPartNormSq_nonneg _, ?_⟩
  have h := (hsol a).fieldStrength_eq x hx
  show _ ≤ P.antiholomorphicPartNormSq (M.twistedCovariantDeriv (1 / 4) f u a x) + ⟪selfDualFieldStrength (M.frame a) (u.potential a) x 1, P.momentMap (u.matterField a x) 1⟫ +
    ⟪selfDualFieldStrength (M.frame a) (u.potential a) x 2, P.momentMap (u.matterField a x) 2⟫
  rw [inner_selfDualFieldStrength_momentMap h 1, inner_selfDualFieldStrength_momentMap h 2]
  linarith [inner_couplingScale_self_nonneg ht (P.momentMap (u.matterField a x) 1), inner_couplingScale_self_nonneg ht (P.momentMap (u.matterField a x) 2)]

end CutoffEnergyDensityEstimate
end MonopoleEquations
