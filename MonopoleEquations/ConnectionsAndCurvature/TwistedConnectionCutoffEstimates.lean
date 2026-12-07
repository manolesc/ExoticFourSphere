import MonopoleEquations.ConnectionsAndCurvature.ParallelComplexStructureCurrents
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

def NormalizesImagI (p : ℍ) : Prop := (p.imJ = 0 ∧ p.imK = 0) ∨ (p.re = 0 ∧ p.imI = 0)

def TwistedConnectionCovariance : Prop := ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} {e e' : Frame} {U U' : Set RealFourSpace} {ψ} {k : RealFourSpace → SpinGaugeMonoid r s} {A A' : GaugePotential r s}
    {f f' : RealFourSpace → ℝ} {Ψ Ψ' : RealFourSpace → V} (c : ℝ), P.IsQuaternionicUnitary → IsTransition e U e' U' ψ k → (∀ x ∈ U, NormalizesImagI (k x).1) →
    ContDiffOn ℝ ∞ A' U' → ContDiffOn ℝ ∞ f' U' → ContDiffOn ℝ ∞ Ψ' U' →
    (∀ x ∈ U, A x = transitionPotential e ψ k A' x) → (∀ x ∈ U, f x = f' (ψ x)) →
    (∀ x ∈ U, Ψ x = P.positiveAction (k x) (Ψ' (ψ x))) →
  IsParallel e U ((P.twistedConnection e' A' (e'.scaledComplexGradient c f')).pullback ψ (SpinGaugeMonoid.frameChange k)) (P.twistedConnection e A (e.scaledComplexGradient c f))
    (fun x => P.positiveAction (k x)) ∧ ∀ x ∈ U,
  let B := covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x
  let B' := covariantDeriv e' (P.twistedConnection e' A' (e'.scaledComplexGradient c f')) Ψ' (ψ x)
  B = pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (P.positiveAction (k x)) B' ∧ ‖B‖ = ‖B'‖ ∧ ‖e.connectionFormJKPart x‖ = ‖e'.connectionFormJKPart (ψ x)‖ ∧
  P.selfDualCurrent 0 B (Ψ x) = pullbackTensorMap (SpinGaugeMonoid.frameChange k x) 1 (P.selfDualCurrent 0 B' (Ψ' (ψ x))) ∧
  P.selfDualCurrent 1 B (Ψ x) + P.selfDualCurrent 2 B (Ψ x) =
    pullbackTensorMap (SpinGaugeMonoid.frameChange k x) 1 (P.selfDualCurrent 1 B' (Ψ' (ψ x)) + P.selfDualCurrent 2 B' (Ψ' (ψ x))) ∧
  P.selfDualQuadraticForm 0 B = P.selfDualQuadraticForm 0 B' ∧ P.selfDualQuadraticForm 1 B + P.selfDualQuadraticForm 2 B = P.selfDualQuadraticForm 1 B' + P.selfDualQuadraticForm 2 B' ∧ P.antiholomorphicPartNormSq B = P.antiholomorphicPartNormSq B' ∧
  e.twistSelfDualCurvature (e.scaledComplexGradient c f) x 0 = e'.twistSelfDualCurvature (e'.scaledComplexGradient c f') (ψ x) 0 ∧
  ⟪selfDualFieldStrength e A x 0, P.momentMap (Ψ x) 0⟫ = ⟪selfDualFieldStrength e' A' (ψ x) 0, P.momentMap (Ψ' (ψ x)) 0⟫ ∧
  ⟪selfDualFieldStrength e A x 1, P.momentMap (Ψ x) 1⟫ + ⟪selfDualFieldStrength e A x 2, P.momentMap (Ψ x) 2⟫ =
    ⟪selfDualFieldStrength e' A' (ψ x) 1, P.momentMap (Ψ' (ψ x)) 1⟫ + ⟪selfDualFieldStrength e' A' (ψ x) 2, P.momentMap (Ψ' (ψ x)) 2⟫ ∧
  P.currentDivergenceError 0 (e.connectionFormJKPart x) B (Ψ x) = P.currentDivergenceError 0 (e'.connectionFormJKPart (ψ x)) B' (Ψ' (ψ x)) ∧
  P.currentDivergenceError 1 (e.connectionFormJKPart x) B (Ψ x) + P.currentDivergenceError 2 (e.connectionFormJKPart x) B (Ψ x) =
    P.currentDivergenceError 1 (e'.connectionFormJKPart (ψ x)) B' (Ψ' (ψ x)) + P.currentDivergenceError 2 (e'.connectionFormJKPart (ψ x)) B' (Ψ' (ψ x))

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

def LiftedPrincipalBundle.NormalizesImagIOn (B : LiftedPrincipalBundle P 𝒜) (Ω : Set X) : Prop :=
  ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a, NormalizesImagI (B.liftedTransition a b x).1

def CompatibleMetric.twistedCovariantDeriv (M : CompatibleMetric B) (c : ℝ) (f : X → ℝ) (u : Configuration 𝒜 r s V) : 𝒜.LocalFamily (CotangentTensor V) := fun a =>
  covariantDeriv (M.frame a) (P.twistedConnection (M.frame a) (u.potential a) ((M.frame a).scaledComplexGradient c (𝒜.localize f a))) (u.matterField a)

def CompatibleMetric.antiholomorphicMomentDensity (M : CompatibleMetric B) (c : ℝ) (f : X → ℝ) (u : Configuration 𝒜 r s V) : 𝒜.LocalFamily ℝ := fun a x =>
  P.antiholomorphicPartNormSq (M.twistedCovariantDeriv c f u a x) + ⟪selfDualFieldStrength (M.frame a) (u.potential a) x 1, P.momentMap (u.matterField a x) 1⟫ +
    ⟪selfDualFieldStrength (M.frame a) (u.potential a) x 2, P.momentMap (u.matterField a x) 2⟫

def CompatibleMetric.twistCurvatureComponentZero (M : CompatibleMetric B) (c : ℝ) (f : X → ℝ) : 𝒜.LocalFamily ℝ := fun a x =>
  (M.frame a).twistSelfDualCurvature ((M.frame a).scaledComplexGradient c (𝒜.localize f a)) x 0
end

def CutoffIntegrationByPartsIdentities : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {Ω : Set X} {η f : X → ℝ} {u : Configuration 𝒜 r s V} (c : ℝ),
    P.IsQuaternionicUnitary → IsOpen Ω → B.NormalizesImagIOn Ω → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η → tsupport η ⊆ Ω →
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f → M.IsSmoothConfiguration u →
  (𝒜.IsContinuous (fun a x => 𝒜.localize η a x * ‖M.twistedCovariantDeriv c f u a x‖ ^ 2) ∧
    𝒜.IsContinuous (fun a x => 𝒜.localize η a x * ‖M.twistedCovariantDeriv c f u a x‖) ∧
    𝒜.IsContinuous (fun a x => 𝒜.localize η a x * M.antiholomorphicMomentDensity c f u a x) ∧
    𝒜.IsContinuous (fun a x => 𝒜.localize η a x * P.antiholomorphicPartNormSq (M.twistedCovariantDeriv c f u a x)) ∧
    𝒜.IsContinuous (fun a x => 𝒜.localize η a x * M.twistCurvatureComponentZero c f a x) ∧
    𝒜.IsContinuous fun a x => 𝒜.localize η a x * ‖(M.frame a).connectionFormJKPart x‖) ∧
  M.frameGeometry.integral (fun a x => 𝒜.localize η a x * (‖M.twistedCovariantDeriv c f u a x‖ ^ 2 - M.twistCurvatureComponentZero c f a x * ‖u.matterField a x‖ ^ 2 +
      ∑ m, ⟪selfDualFieldStrength (M.frame a) (u.potential a) x m, P.momentMap (u.matterField a x) m⟫ - M.antiholomorphicMomentDensity c f u a x +
      P.currentDivergenceError 0 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv c f u a x) (u.matterField a x))) =
    -M.frameGeometry.integral (fun a x => ⟪covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize η a) x,
      P.selfDualCurrent 0 (M.twistedCovariantDeriv c f u a x) (u.matterField a x)⟫) ∧
  M.frameGeometry.integral (fun a x => 𝒜.localize η a x * Real.exp (-2 * c * 𝒜.localize f a x) * (M.antiholomorphicMomentDensity c f u a x -
      ‖principalSymbol P.symbol (M.twistedCovariantDeriv c f u a x)‖ ^ 2 + P.currentDivergenceError 1 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv c f u a x) (u.matterField a x) +
      P.currentDivergenceError 2 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv c f u a x) (u.matterField a x))) =
    -M.frameGeometry.integral fun a x => Real.exp (-2 * c * 𝒜.localize f a x) *
      ⟪covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize η a) x,
        P.selfDualCurrent 1 (M.twistedCovariantDeriv c f u a x) (u.matterField a x) + P.selfDualCurrent 2 (M.twistedCovariantDeriv c f u a x) (u.matterField a x)⟫

def CutoffWeightedEnergyEstimate : Prop := ∃ C : ℝ, 0 < C ∧ ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {t : GaugeFactor r s → ℝ} {Ω : Set X} {ζ f : X → ℝ}
    {u : Configuration 𝒜 r s V} {f₀ f₁ : ℝ}, P.IsQuaternionicUnitary → (∀ φ, 0 ≤ t φ) → IsOpen Ω → B.NormalizesImagIOn Ω →
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ζ → tsupport ζ ⊆ Ω → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f →
    (∀ p ∈ Ω, f₀ ≤ f p ∧ f p ≤ f₁) → M.IsSmoothConfiguration u →
    (∀ a, P.IsConformallyRescaledSolutionOn t (𝒜.localize f a) (M.frame a) (𝒜.chartTargetOver Ω a) (u.potential a) (u.matterField a)) →
  (∀ a, ∀ x ∈ 𝒜.chartTargetOver Ω a, 0 ≤ P.antiholomorphicPartNormSq (M.twistedCovariantDeriv (1 / 4) f u a x) ∧
    P.antiholomorphicPartNormSq (M.twistedCovariantDeriv (1 / 4) f u a x) ≤ M.antiholomorphicMomentDensity (1 / 4) f u a x) ∧
  M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2 * (‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2 / 2 -
      M.twistCurvatureComponentZero (1 / 4) f a x * ‖u.matterField a x‖ ^ 2 + P.weightedMomentMapNormSq t (u.matterField a x))) ≤
    C * Real.exp (f₁ - f₀) * M.frameGeometry.integral (fun a x =>
      (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 + 𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2) *
        ‖u.matterField a x‖ ^ 2) ∧
  ∀ ε, 0 < ε → M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2 * M.antiholomorphicMomentDensity (1 / 4) f u a x) ≤
    ε * M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2 * ‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2) +
    C * (1 + ε⁻¹) * Real.exp (f₁ - f₀) * M.frameGeometry.integral fun a x =>
      (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 + 𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2) *
        ‖u.matterField a x‖ ^ 2

end MonopoleEquations
