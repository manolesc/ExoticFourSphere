import MonopoleEquations.ThinTubeGluing.DeckPeriodicTubeFieldEquations
import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
import MonopoleEquations.BubblingCompactness.PerturbedSolutionStatements
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

def CoverCoordinateDeckProperties : Prop := branchedCoverMetric.orthonormalFrame.IsSmoothOn univ ∧ (∀ x, branchedCoverMetric.orthonormalFrame.volumeDensity x = branchedCoverMetric.volumeDensity (planeComplexCoord x) ∧ 0 < branchedCoverMetric.volumeDensity (planeComplexCoord x)) ∧
  Continuous (fun x => branchedCoverMetric.volumeDensity (planeComplexCoord x)) ∧ Continuous threeHalvesRadius ∧ ContDiffOn ℝ ∞ threeHalvesRadius {x | planeComplexCoord x ≠ 0} ∧
  (∀ x, threeHalvesRadius x = ‖planeComplexCoord x‖ ^ (3 / 2 : ℝ) ∧ 0 ≤ threeHalvesRadius x ∧ ofCoords (planeComplexCoord x) (x 1) (x 3) = x) ∧
  (∀ u δ μ, planeComplexCoord (ofCoords u δ μ) = u ∧ ofCoords u δ μ 1 = δ ∧ ofCoords u δ μ 3 = μ) ∧ (∀ u, ofCoords u 0 0 = complexEmbedding u) ∧
  ContDiff ℝ ∞ planeComplexCoord ∧ (ContDiff ℝ ∞ fun p : ℂ × ℝ × ℝ => ofCoords p.1 p.2.1 p.2.2) ∧
  (∀ ρ, IsOpen (tube ρ) ∧ Convex ℝ (tube ρ)) ∧
  (∀ a ρ, IsCompact (box a ρ) ∧ Convex ℝ (box a ρ) ∧ ∀ a' ρ' ρ'', a < a' → ρ < ρ' → ρ' < ρ'' →
    CompactNesting (box a ρ) (box a' ρ') (tube ρ'')) ∧
  (∀ a ρ₁ ρ₂, IsCompact (annularBox a ρ₁ ρ₂) ∧ ∀ a' ρ₁' ρ₂' U, a < a' → ρ₁' < ρ₁ → ρ₂ < ρ₂' → IsOpen U →
    annularBox a' ρ₁' ρ₂' ⊆ U → CompactNesting (annularBox a ρ₁ ρ₂) (annularBox a' ρ₁' ρ₂') U) ∧
  cubeRootOfUnity ^ 3 = 1 ∧ ‖cubeRootOfUnity‖ = 1 ∧
  (∀ L : DeckLattice, 0 < L.area ∧ 0 < L.mesh ∧ (∀ x, L.deckTransform 0 0 x = x) ∧
    (∀ a b a' b' x, L.deckTransform a b (L.deckTransform a' b' x) = L.deckTransform (a + a') (b + b') x) ∧
    (∀ a b x, threeHalvesRadius (L.deckTransform a b x) = threeHalvesRadius x ∧ branchedCoverMetric.volumeDensity (planeComplexCoord (L.deckTransform a b x)) = branchedCoverMetric.volumeDensity (planeComplexCoord x)) ∧
    (∀ a b, ContDiff ℝ ∞ (L.deckTransform a b) ∧ MeasurePreserving (L.deckTransform a b) volume volume ∧ Isometry (L.deckTransform a b)) ∧
    (∀ x, L.deckTransform 3 0 x = ofCoords (planeComplexCoord x) (x 1 + 3 * L.screwShift) (x 3)) ∧
    (∀ x, ∃! p : ℤ × ℤ, L.deckTransform p.1 p.2 x ∈ L.fundamentalCell) ∧ MeasurableSet L.fundamentalCell ∧
    ∀ x ∈ L.fundamentalCell, |x 1| ≤ L.mesh ∧ |x 3| ≤ L.mesh) ∧
  (ineffectiveKernel.Finite ∧ 1 ∈ ineffectiveKernel ∧ ∀ γ ∈ ineffectiveKernel, star γ ∈ ineffectiveKernel ∧ (∀ g, γ * g = g * γ) ∧ InfinitesimalGaugeAlgebra.adjointAction γ = 1 ∧ γ * γ = 1 ∧
    (∀ γ' ∈ ineffectiveKernel, γ * γ' ∈ ineffectiveKernel ∧ (‖γ - γ'‖ < 2 → γ = γ')) ∧ bifundamentalDoubletFirstRep.IsIneffectiveCentral (1, 1, γ) ∧
    (∀ v, fieldSymmetryAction (1, 1, γ) v = v) ∧ ∀ y, equationSymmetryAction (1, 1, γ) y = y)

def TwistedOrthonormalFrameProperties : Prop := ∀ κ R : ℝ, 1 ≤ R → (twistedOrthonormalFrame κ R).IsSmoothOn univ ∧ (∀ L ρ, IsTubeBackground L ρ (twistedOrthonormalFrame κ R) 0) ∧
  (∀ x, threeHalvesRadius x < R → twistedOrthonormalFrame κ R =ᶠ[𝓝 x] branchedCoverMetric.orthonormalFrame) ∧ (∀ x δ μ, twistedOrthonormalFrame κ R (ofCoords (planeComplexCoord x) δ μ) = twistedOrthonormalFrame κ R x) ∧
  ∀ (k : ℕ) (J : ℝ), ∃ C, ∀ κ' : ℝ, ∀ x, threeHalvesRadius x ≤ J → ∀ j ≤ k,
    ‖iteratedFDeriv ℝ j (fun y => twistedOrthonormalFrame κ' R y - branchedCoverMetric.orthonormalFrame y) x‖ ≤ C * |κ'|

def OrthonormalFrameIsTubeBackground : Prop := ∀ L ρ, IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame 0

def RightHandSideProperties : Prop := (∀ R₁ R₂ N, 1 ≤ R₁ → AnnularEquivariantPerturbation R₁ R₂ N →
    (ContDiff ℝ ∞ fun p : RealFourSpace × MatterSpace => rhsFromZetaFrame N p.1 p.2) ∧ (∀ x δ μ, rhsFromZetaFrame N (ofCoords (planeComplexCoord x) δ μ) = rhsFromZetaFrame N x) ∧
    (∀ x v, threeHalvesRadius x ≤ R₁ ∨ R₂ ≤ threeHalvesRadius x ∨ 10 ≤ ‖v‖ → rhsFromZetaFrame N x v = 0) ∧
    (∀ L ρ e N', IsTubeBackground L ρ e N' → IsTubeBackground L ρ e (N' + rhsFromZetaFrame N)) ∧
    (∀ om, JetBoundedBy 0 om N → ∀ x v, ‖rhsFromZetaFrame N x v‖ ≤ om (threeHalvesPow (planeComplexCoord x))) ∧
    (∀ om, JetBoundedBy 1 om N → ∀ x v, ‖fderiv ℝ (rhsFromZetaFrame N x) v‖ ≤ om (threeHalvesPow (planeComplexCoord x))) ∧
    (∀ k, ∃ C, JetBoundedBy k (fun _ => C) N ∧ ∀ p, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (fun p : RealFourSpace × MatterSpace => rhsFromZetaFrame N p.1 p.2) p‖ ≤ C) ∧
    ∀ (c : ℝ) N', AnnularEquivariantPerturbation R₁ R₂ N' → AnnularEquivariantPerturbation R₁ R₂ (c • N + N') ∧ rhsFromZetaFrame (c • N + N') = c • rhsFromZetaFrame N + rhsFromZetaFrame N') ∧
  (∀ R₁ R₂ R₁' R₂' N, R₁' ≤ R₁ → R₂ ≤ R₂' → AnnularEquivariantPerturbation R₁ R₂ N → AnnularEquivariantPerturbation R₁' R₂' N) ∧
  (∀ R₁ R₂ (e : ℂ → BoundedPolynomialMap), 2 ≤ R₁ → AdmissiblePerturbation R₁ R₂ (-Real.pi) e → AnnularEquivariantPerturbation R₁ R₂ (fibreCutoffPolynomial e) ∧
    (∀ x v, ‖v‖ < 3 → rhsFromZetaFrame (fibreCutoffPolynomial e) x =ᶠ[𝓝 v] (polynomialToBranchedFrame e (planeComplexCoord x)).eval)) ∧
  (∀ R₁ R₂ (N : ℕ) (e : Fin N → ℂ → BoundedPolynomialMap) (k : ℕ), (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) →
    ∃ C, ∀ l : RealCoordinateSpace N, JetBoundedBy k (fun _ => C * ‖l‖) (fibreCutoffPolynomial (linearCombination l e)) ∧ ∀ s : ℝ, fibreCutoffPolynomial (linearCombination (s • l) e) = s • fibreCutoffPolynomial (linearCombination l e)) ∧
  (∀ x v, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), framedDistSeedOrbit x (bifundamentalDoubletFirstRep.groupAction g v) = framedDistSeedOrbit x v) ∧ (∀ x v w, |framedDistSeedOrbit x v - framedDistSeedOrbit x w| ≤ ‖v - w‖) ∧
  (ContinuousOn (fun p : RealFourSpace × MatterSpace => framedDistSeedOrbit p.1 p.2) {p | planeComplexCoord p.1 ≠ 0}) ∧
  (∀ (L : DeckLattice) x v, ∀ h ∈ unitary (GaugeAmbientAlgebra 2 2), (planeComplexCoord x ≠ 0 → framedDistSeedOrbit x (bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle h) v) = framedDistSeedOrbit (L.screwMotion x) v) ∧
    framedDistSeedOrbit (L.translation x) v = framedDistSeedOrbit x v) ∧
  (∀ x v δ, framedDistSeedOrbit x v < δ ↔ NearBasePointOrbit δ (toZetaFrame x v)) ∧ (∀ x v, ‖v‖ ≤ 7 / 4 + framedDistSeedOrbit x v) ∧
  ∀ y x v, framedDistSeedOrbit x (bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord x)) v) = distSeedOrbit v

def NormalizedIntegralProperties : Prop := ∀ (L : DeckLattice) (ρ : ℝ) (u : RealFourSpace → ℝ), ContinuousOn u (tube ρ) → (∀ x ∈ tube ρ, 0 ≤ u x) →
  ∀ ρ₁ ρ₂, ρ₂ < ρ → 0 ≤ L.normalizedIntegral ρ₁ ρ₂ u ∧
  IntegrableOn (fun x => u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) (L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}) ∧
  (∀ ρ', ρ₁ ≤ ρ' → ρ' ≤ ρ₂ → L.normalizedIntegral ρ₁ ρ₂ u = L.normalizedIntegral ρ₁ ρ' u + L.normalizedIntegral ρ' ρ₂ u) ∧
  (∀ u', ContinuousOn u' (tube ρ) → (∀ x, ρ₁ ≤ threeHalvesRadius x → threeHalvesRadius x < ρ₂ → u x ≤ u' x) → L.normalizedIntegral ρ₁ ρ₂ u ≤ L.normalizedIntegral ρ₁ ρ₂ u') ∧
  (∀ u' (c : ℝ), ContinuousOn u' (tube ρ) → L.normalizedIntegral ρ₁ ρ₂ (fun x => c * u x + u' x) = c * L.normalizedIntegral ρ₁ ρ₂ u + L.normalizedIntegral ρ₁ ρ₂ u') ∧
  (∀ w : ℂ → ℝ, (∀ x ∈ tube ρ, u x = w (planeComplexCoord x)) →
    L.normalizedIntegral ρ₁ ρ₂ u = ∫ z in {z : ℂ | ρ₁ ≤ ‖threeHalvesPow z‖ ∧ ‖threeHalvesPow z‖ < ρ₂}, w z * branchedCoverMetric.volumeDensity z) ∧
  (IsDeckInvariant L ρ u → L.mesh ≤ 1 / 10 → ∀ a, 1 ≤ a → a ≤ 4 →
    L.normalizedIntegral ρ₁ ρ₂ u ≤ ∫ x in annularBox a ρ₁ ρ₂, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x) ∧
    (∫ x in annularBox a ρ₁ ρ₂, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ≤ 100 * L.normalizedIntegral ρ₁ ρ₂ u) ∧
  (IsDeckInvariant L ρ u → ∀ δ μ a b, 0 < a → 0 < b →
    (∫ x in {x : RealFourSpace | |x 1 - δ| ≤ a ∧ |x 3 - μ| ≤ b ∧ ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x ≤ ρ₂}, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ≤
      4 * (a + L.mesh) * (b + L.mesh) * L.normalizedIntegral ρ₁ ρ₂ u)

def EquivariantJetBoxComparison : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (L : DeckLattice) (ρ : ℝ) (κ : W →L[ℝ] W) (f : RealFourSpace → W), (∀ w, ‖κ w‖ = ‖w‖) → ContDiffOn ℝ ∞ f (tube ρ) →
  (∀ x ∈ tube ρ, f x = κ (f (L.screwMotion x)) ∧ f x = f (L.translation x)) → ∀ k,
  IsDeckInvariant L ρ (jetNormSq k f) ∧ (∀ j, IsDeckInvariant L ρ fun x => ‖iteratedFDeriv ℝ j f x‖) ∧
  (L.mesh ≤ 1 / 10 → ∀ ρ₁ ρ₂ a, ρ₂ < ρ → 1 ≤ a → a ≤ 4 → integralJetNormSq (annularBox a ρ₁ ρ₂) k f ≤ 100 * integralJetNormSq (annularBox 1 ρ₁ ρ₂) k f ∧
    integralJetNormSq (box a ρ₂) k f ≤ 100 * integralJetNormSq (box 1 ρ₂) k f) ∧
  ∀ u : RealFourSpace → ℝ, IsDeckInvariant L ρ u → ∀ x ∈ tube ρ, ∃ y ∈ L.fundamentalCell, threeHalvesRadius y = threeHalvesRadius x ∧ u y = u x

def DeformationOperatorCalculus : Prop := SatisfiesAnticommutationRelations deformationSymbol ∧ ∀ (e : Frame) (U : Set RealFourSpace) (N : RealFourSpace → MatterSpace → EquationSpace) (c : RealFourSpace → FieldSpace), e.IsSmoothOn U →
  ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (U ×ˢ univ) → ContDiffOn ℝ ∞ c U →
  (∀ x ∈ U, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N x v)) →
  (∃ b : RealFourSpace → FieldSpace →L[ℝ] DeformationTarget, ContDiffOn ℝ ∞ b U ∧ ∀ v, ∀ x ∈ U, DifferentiableAt ℝ v x →
    deformationOperator e N c v x = symbolFrameOperator e deformationSymbol b v x) ∧
  ContDiffOn ℝ ∞ (periodicFieldEquations e c) U ∧ ContDiffOn ℝ ∞ (frameDefectDensity e c) U ∧
  (∀ v, ContDiffOn ℝ ∞ v U → ContDiffOn ℝ ∞ (deformationOperator e N c v) U ∧ ContDiffOn ℝ ∞ (periodicLinearizedEquations e N c v) U ∧
    ContDiffOn ℝ ∞ (balancedGaugeCondition e c v) U ∧ ∀ x ∈ U,
      ‖deformationOperator e N c v x‖ ^ 2 = ‖balancedGaugeCondition e c v x‖ ^ 2 + ‖periodicLinearizedEquations e N c v x‖ ^ 2 ∧
      periodicFieldEquations e (c + v) x = periodicFieldEquations e c x + periodicLinearizedEquations e 0 c v x + bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings (v x) (v x) ∧
      periodicLinearizedEquations e N c v x = periodicLinearizedEquations e 0 c v x - fderiv ℝ (N x) (c x).snd (v x).snd ∧
      ∀ (χ : RealFourSpace → ℝ) w, ContDiffOn ℝ ∞ χ U → ContDiffOn ℝ ∞ w U →
        deformationOperator e N c (fun y => χ y • v y + w y) x =
          χ x • deformationOperator e N c v x + ∑ i, e.directionalDeriv i χ x • deformationSymbol i (v x) + deformationOperator e N c w x) ∧
  (∀ ξ, ContDiffOn ℝ ∞ ξ U → ContDiffOn ℝ ∞ (infinitesimalGaugeAction e c ξ) U ∧
    (SolvesOn e N U c → ∀ x ∈ U, periodicLinearizedEquations e N c (infinitesimalGaugeAction e c ξ) x = 0)) ∧
  ∀ g, IsSmoothUnitaryOn g U → ContDiffOn ℝ ∞ (fieldGaugeTransform e g c) U ∧ (SolvesOn e N U c → SolvesOn e N U (fieldGaugeTransform e g c)) ∧
    (∀ x ∈ U, frameDefectDensity e (fieldGaugeTransform e g c) x = frameDefectDensity e c x ∧ ‖antiSelfDualFieldStrength e (potentialPart (fieldGaugeTransform e g c)) x‖ = ‖antiSelfDualFieldStrength e (potentialPart c) x‖ ∧
      ∀ c' : RealFourSpace → FieldSpace, fieldGaugeTransform e g c' x - fieldGaugeTransform e g c x = fieldSymmetryAction (1, 1, g x) (c' x - c x)) ∧
    (∀ g', IsSmoothUnitaryOn g' U → EqOn (fieldGaugeTransform e g' (fieldGaugeTransform e g c)) (fieldGaugeTransform e (fun x => g' x * g x) c) U) ∧
    (∀ γ ∈ ineffectiveKernel, EqOn (fieldGaugeTransform e (fun x => γ * g x) c) (fieldGaugeTransform e g c) U ∧ EqOn (fieldGaugeTransform e (fun _ => γ) c) c U) ∧
    ∀ v, ContDiffOn ℝ ∞ v U → ∀ x ∈ U,
      ‖deformationOperator e N (fieldGaugeTransform e g c) (fun y => fieldSymmetryAction (1, 1, g y) (v y)) x‖ = ‖deformationOperator e N c v x‖

def DeformationOperatorDeckEquivariance : Prop := ∀ (L : DeckLattice) (ρ : ℝ) (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace), IsTubeBackground L ρ e N →
  (∀ ρ' ≤ ρ, IsTubeBackground L ρ' e N) ∧ ∀ h ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ c : RealFourSpace → FieldSpace, ContDiffOn ℝ ∞ c (tube ρ) → IsDeckEquivariantField L ρ h c →
  IsDeckInvariant L ρ (frameDefectDensity e c) ∧ IsDeckInvariant L ρ (fun x => ‖antiSelfDualFieldStrength e (potentialPart c) x‖ ^ 2) ∧ IsDeckInvariant L ρ (fun x => ‖(c x).snd‖) ∧
  IsDeckInvariant L ρ (fun x => if planeComplexCoord x = 0 then 0 else framedDistSeedOrbit x (c x).snd) ∧ (∀ γ ∈ ineffectiveKernel, IsDeckEquivariantField L ρ (γ * h) c) ∧
  (∀ d t, ∀ x ∈ tube ρ, (LocalConfiguration.FieldJetBound bifundamentalDoubletFirstRep ⟨tube ρ, e, potentialPart c, spinorPart c⟩ d (L.screwMotion x) t ∨
      LocalConfiguration.FieldJetBound bifundamentalDoubletFirstRep ⟨tube ρ, e, potentialPart c, spinorPart c⟩ d (L.translation x) t) → LocalConfiguration.FieldJetBound bifundamentalDoubletFirstRep ⟨tube ρ, e, potentialPart c, spinorPart c⟩ d x (100 * t)) ∧
  (∀ v, ContDiffOn ℝ ∞ v (tube ρ) → IsDeckEquivariantField L ρ h v → IsDeckInvariant L ρ (fun x => ‖v x‖ ^ 2) ∧
    IsDeckInvariant L ρ (fun x => ‖deformationOperator e N c v x‖ ^ 2) ∧ IsDeckInvariant L ρ (fun x => ‖periodicLinearizedEquations e N c v x‖ ^ 2) ∧ IsDeckEquivariantGaugeAlgebra L ρ h (balancedGaugeCondition e c v)) ∧
  (∀ ξ, ContDiffOn ℝ ∞ ξ (tube ρ) → IsDeckEquivariantGaugeAlgebra L ρ h ξ → IsDeckEquivariantField L ρ h (infinitesimalGaugeAction e c ξ)) ∧
  ∀ h' ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ g, IsDeckGaugeIntertwiner L ρ h h' g → IsDeckEquivariantField L ρ h' (fieldGaugeTransform e g c) ∧
    IsDeckGaugeIntertwiner L ρ h' h (fun x => star (g x)) ∧
    ∀ h'' g', IsDeckGaugeIntertwiner L ρ h' h'' g' → IsDeckGaugeIntertwiner L ρ h h'' fun x => g' x * g x

def PlaneLiftCompatibility : Prop := ∀ (c : ℂ → FieldSpace), ContDiff ℝ ∞ c → ContDiff ℝ ∞ (pullback c) ∧
  (∀ x, periodicFieldEquations branchedCoverMetric.orthonormalFrame (pullback c) x = fieldEquations firstRepCouplings branchedCoverMetric c (planeComplexCoord x)) ∧
  (∀ h, IsThreefoldEquivariant h c ↔ ∀ L ρ, IsDeckEquivariantField L ρ h (pullback c)) ∧
  (∀ g, IsSmoothUnitaryGauge univ g → fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => g (planeComplexCoord x)) (pullback c) = pullback (planarGaugeAction branchedCoverMetric g c)) ∧
  (∀ x, 1 < threeHalvesRadius x → planarDefectDensity 1 3 branchedCoverMetric c (planeComplexCoord x) ≤ 2 * frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback c) x) ∧ Continuous (planarDefectDensity 1 3 branchedCoverMetric c) ∧
  (∀ x δ μ, frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback c) (ofCoords (planeComplexCoord x) δ μ) = frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback c) x) ∧
  ∀ R₁ R₂ (e : ℂ → BoundedPolynomialMap), 2 ≤ R₁ → AdmissiblePerturbation R₁ R₂ (-Real.pi) e → (∀ u, R₁ ≤ ‖threeHalvesPow u‖ → ‖(c u).snd‖ ≤ 2) →
    (∀ x, periodicFieldEquations branchedCoverMetric.orthonormalFrame (pullback c) x - rhsFromZetaFrame (fibreCutoffPolynomial e) x (c (planeComplexCoord x)).snd = perturbedEquations firstRepCouplings branchedCoverMetric (polynomialToBranchedFrame e) c (planeComplexCoord x)) ∧
    ∀ v, ContDiff ℝ ∞ v → ∀ x, periodicLinearizedEquations branchedCoverMetric.orthonormalFrame (rhsFromZetaFrame (fibreCutoffPolynomial e)) (pullback c) (pullback v) x = perturbedLinearization firstRepCouplings branchedCoverMetric (polynomialToBranchedFrame e) c v (planeComplexCoord x) ∧
      balancedGaugeCondition branchedCoverMetric.orthonormalFrame (pullback c) (pullback v) x = gaugeFixingCondition firstRepCouplings branchedCoverMetric c v (planeComplexCoord x)

def DeformationOperatorContinuousInBackground : Prop := ∀ (k : ℕ) (J θ' : ℝ) (N₀ : RealFourSpace → MatterSpace → EquationSpace) (z : RealFourSpace → FieldSpace), 0 < θ' →
  (ContDiff ℝ ∞ fun p : RealFourSpace × MatterSpace => N₀ p.1 p.2) → ContDiff ℝ ∞ z → ∃ θ > 0, ∀ (L : DeckLattice) (ρ : ℝ) e N (c : RealFourSpace → FieldSpace),
  J < ρ → IsTubeBackground L ρ e N → IsCloseToModel (k + 1) θ J N₀ L e N → ContDiffOn ℝ ∞ c (tube ρ) → JetNormLeOn (box 4 J) k θ (c - z) →
  ∃ (a : RealFourSpace → (RealFourSpace →L[ℝ] FieldSpace) →L[ℝ] DeformationTarget) (b : RealFourSpace → FieldSpace →L[ℝ] DeformationTarget), ContDiffOn ℝ ∞ a (tube ρ) ∧
    ContDiffOn ℝ ∞ b (tube ρ) ∧ (∀ x ∈ box 4 J, jetNormSq k a x ≤ θ' ∧ jetNormSq k b x ≤ θ') ∧
    ∀ v, ∀ x ∈ tube ρ, DifferentiableAt ℝ v x → deformationOperator e N c v x = deformationOperator branchedCoverMetric.orthonormalFrame N₀ z v x - firstOrderOp a b v x

def ShrinkingPeriodLimitFactorsThroughPlane : Prop := ∀ (ι W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (l : Ultrafilter ι) (L : ι → DeckLattice) (ρ : ι → ℝ) (f : ι → RealFourSpace → W), Tendsto ρ l atTop →
  Tendsto (fun n => (L n).mesh) l (𝓝 0) →
  (∀ᶠ n in (l : Filter ι), ∀ x ∈ tube (ρ n), f n ((L n).deckTransform 3 0 x) = f n x ∧ f n ((L n).translation x) = f n x) →
  LocallyUniformContDiffBounded (l : Filter ι) univ f → ∃ g : ℂ → W, ContDiff ℝ ∞ g ∧ TendstoSmoothLocally (l : Filter ι) univ f fun x => g (planeComplexCoord x)

def SmallEnergyNearBasePoint : Prop := ∀ K δ : ℝ, 0 < δ → ∃ η > 0, ∀ (D : LocalConfiguration 2 2 RepresentationSpace) NF ND, D.domain = ball 0 1 →
  D.IsPerturbedSolution bifundamentalDoubletFirstRep firstRepCouplings NF ND 12 K →
  (∀ ρ < 1, (∫ y in ball 0 ρ, (‖covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor y‖ ^ 2 + ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 + distSeedOrbit (D.spinor y) ^ 2) *
    D.frame.volumeDensity y) ≤ η) → distSeedOrbit (D.spinor 0) < δ

end MonopoleEquations
