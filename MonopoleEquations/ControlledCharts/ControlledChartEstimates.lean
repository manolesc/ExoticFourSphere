import MonopoleEquations.ControlledCharts.TubeAndCornerChartProperties
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

def ComplexSecondDerivDepthLeLogSumSq : Prop := ∀ᶠ k in smallRadiusThenLargeLength, ∀ᶠ s1 in atTop, ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ c : ConstantChoice, c.parameters = k → c.initialDepth = s1 →
  ∀ E, ∀ u ∈ genericLocus, ∀ v, |⟪complexSecondDeriv (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫| ≤ C₁ * ⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫
def ConstantChoice.lowerQuadraticForm (c : ConstantChoice) (u : ComplexTwoSpace) (v : RealFourSpace) : ℝ := 7 / 8 * ⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ +
  ∑ D, ⟪complexSymmProduct (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) v, v⟫ / (c.lengthOffset + c.depth D u) ^ 2
def LowerQuadraticFormBound : Prop := ∀ᶠ c in constantChoiceFilter, ∀ u ∈ genericLocus, ∀ v,
  c.lowerQuadraticForm u v ≤ ⟪complexSecondDeriv ((fun u => c.potential 0 u + c.overlapCorrection u) ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ ∧ (v ≠ 0 → 0 < c.lowerQuadraticForm u v)
def OverlapCorrectionBoundShallowNeighbors : Prop := ∀ᶠ c in constantChoiceFilter, ∀ D, ∀ u ∈ genericLocus, c.terminalDepth ≤ c.depth D u → (∀ j, c.depth (neighborFace D j) u ≤ c.depthBound) →
  ∀ v, |⟪complexSecondDeriv (c.overlapCorrection ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫| ≤ c.lowerQuadraticForm u v / 2
def OverlapCorrectionBoundDeepNeighbor : Prop := ∀ᶠ c in constantChoiceFilter, ∀ D j, ∀ u ∈ genericLocus, c.terminalDepth ≤ c.depth D u → c.depthBound < c.depth (neighborFace D j) u →
  ∀ v, |⟪complexSecondDeriv (c.overlapCorrection ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫| ≤ c.lowerQuadraticForm u v / 2
def PotentialZeroPosDef : Prop := ∀ᶠ c in constantChoiceFilter, ∀ u ∈ genericLocus, complexSecondDeriv (c.potential 0 ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators
def BasePotentialStrictlySubharmonic : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∀ D (w : ℂ), w ≠ 0 → w ≠ 1 → 0 < Laplacian.laplacian (fun w : ℂ => c.basePotential 0 D w) w

def IsSmoothWithDerivBound {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (k : ℕ) (S : Set E) (f : E → A) (C : ℝ) : Prop :=
  ∀ x ∈ S, IsSmoothNear f x ∧ ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ C
def ExistsInverseNearId : Prop := ∀ k : ℕ, ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (Ph : RealFourSpace → RealFourSpace) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → Ph 0 = 0 →
  IsSmoothWithDerivBound (k + 1) (ball 0 2) (fun x => Ph x - x) ε → ∃ G : RealFourSpace → RealFourSpace, G 0 = 0 ∧
    IsSmoothWithDerivBound k (ball 0 1) (fun y => G y - y) (C * ε) ∧ ∀ y ∈ ball (0 : RealFourSpace) 1, G y ∈ ball (0 : RealFourSpace) (3 / 2) ∧ Ph (G y) = y
def ExpChartDerivBound : Prop := ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (K : Set ℂ) (β₀ : ℝ) (Ψ : ComplexTwoSpace → A),
  IsCompact K → 0 < β₀ → (∀ w ∈ cthickening β₀ K, IsSmoothNear Ψ (0, w)) → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
  ∀ (p : ComplexTwoSpace) (α β : ℝ), p.2 ∈ K → 0 ≤ α → 0 ≤ β → β ≤ β₀ / 2 → β ≤ 1 → ‖p.1‖ * Real.exp (2 * α) ≤ δ →
    IsSmoothWithDerivBound 20 (ball 0 2) (Ψ ∘ scaledExpChart p α β ∘ realFourSpaceToComplexPair) (C * (1 + (1 + α) ^ 20 * ‖p.1‖ * Real.exp (2 * α))) ∧
    ((∀ w ∈ cthickening β₀ K, Ψ (0, w) = 0) →
      IsSmoothWithDerivBound 20 (ball 0 2) (Ψ ∘ scaledExpChart p α β ∘ realFourSpaceToComplexPair) (C * ((1 + α) ^ 20 * ‖p.1‖ * Real.exp (2 * α))))
def PotentialPullbackPerturbation : Prop := ∀ B : ℝ, 1 ≤ B → ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 1 ≤ C ∧
  ∀ (um b : RealFourSpace → ℝ) (G : RealFourSpace → RealFourSpace) (ε W : ℝ), 0 ≤ ε → ε ≤ ε₀ → 0 ≤ W → IsSmoothWithDerivBound 18 (ball 0 2) um B →
    (∀ x ∈ ball (0 : RealFourSpace) 2, ∀ v, B⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv um x v, v⟫) →
    IsSmoothWithDerivBound 17 (ball 0 1) (fun y => G y - y) ε → MapsTo G (ball 0 1) (ball 0 2) → IsSmoothWithDerivBound 12 (ball 0 1) b W →
    let v : RealFourSpace → ℝ := fun y => um (G y) + Real.log |(fderiv ℝ G y).det|
    IsSmoothWithDerivBound 16 (ball 0 1) v C ∧ (∀ y ∈ ball (0 : RealFourSpace) 1, (∀ z, C⁻¹ * ‖z‖ ^ 2 ≤ ⟪complexSecondDeriv v y z, z⟫) ∧
      (fderiv ℝ G y).IsInvertible ∧ (complexLinearPart (fderiv ℝ G y).inverse).IsInvertible) ∧
    IsSmoothWithDerivBound 12 (ball 0 1) (fun y => b y • (complexLinearPart (fderiv ℝ G y).inverse ∘L fderiv ℝ G y - 1)) (C * ε * W) ∧
    IsSmoothWithDerivBound 12 (ball 0 1) (fun y => b y • (adjointConj (complexLinearPart (fderiv ℝ G y).inverse).inverse (complexSecondDeriv um (G y)) - complexSecondDeriv v y))
      (C * ε * W) ∧
    IsSmoothWithDerivBound 12 (ball 0 1) (fun y => b y * (potentialLogVolume um (G y) - potentialLogVolume v y)) (C * ε * W)
def TubeModelPotentialBound : Prop := ∀ᶠ c in constantChoiceFilter, ∀ K : Set ℂ, IsCompact K → (∀ w ∈ K, w ≠ 0 ∧ w ≠ 1) →
  ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ 1 ∧ (∀ w ∈ cthickening (4 * β₀) K, w ≠ 0 ∧ w ≠ 1) ∧ ∀ β, 0 < β → β ≤ β₀ →
  ∃ S C t₀ : ℝ, 1 ≤ C ∧ 0 < t₀ ∧ ∀ (D : TubeFace) (t : ℝ) (p : ComplexTwoSpace), 0 ≤ t → t ≤ t₀ → p ∈ c.deepLocus D → p.2 ∈ K →
    S ≤ tubeLogWeight c.initialDepth D p → tubeChart c.parameters D p ∈ c.potentialDomain t →
    let Φ := scaledExpChart p (c.radius * (c.lengthOffset + tubeLogWeight c.initialDepth D p)) β
    IsSmoothWithDerivBound 18 (ball 0 2) (volumeFormPullback (c.tubeModelPotential t D) Φ ∘ realFourSpaceToComplexPair) C ∧
    IsSmoothWithDerivBound 13 (ball 0 2) (fun x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D (Φ (realFourSpaceToComplexPair x))) - Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D p)) C ∧
    (∀ j, IsSmoothWithDerivBound 13 (ball 0 2) (fun x => Real.log (c.lengthOffset + c.neighbourDepth D j (Φ (realFourSpaceToComplexPair x)).2)) C) ∧
    ∀ x ∈ ball (0 : RealFourSpace) 2, (∀ v, C⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (volumeFormPullback (c.tubeModelPotential t D) Φ ∘ realFourSpaceToComplexPair) x v, v⟫) ∧
      Φ (realFourSpaceToComplexPair x) ∈ c.deepLocus D ∧ tubeChart c.parameters D (Φ (realFourSpaceToComplexPair x)) ∈ c.enlargedRegion t ∧ c.terminalDepth + 1 ≤ tubeLogWeight c.initialDepth D (Φ (realFourSpaceToComplexPair x)) ∧
      ‖fderiv ℝ (fun x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D (Φ (realFourSpaceToComplexPair x)))) x‖ ≤ 1 / (2 * 10 ^ 5) ∧
      ∀ j, ‖fderiv ℝ (fun x => Real.log (c.lengthOffset + c.neighbourDepth D j (Φ (realFourSpaceToComplexPair x)).2)) x‖ ≤ 1 / (2 * 10 ^ 5)
def GluedStructureEqOffErrorZone : Prop := ∀ᶠ c in constantChoiceFilter, ∀ᶠ L in atTop, ∀ u ∈ c.enlargedRegion (scaleParameter c L),
  (∀ D, 2 * errorZoneDepth L < c.depth D u → AnalyticAt ℂ (tubeChart c.parameters D) (tubeChartInv c.parameters D u)) →
  c.gluedStructureMap L (complexPairToRealFourSpace u) = 1 ∧ c.gluedMetricOperator L (complexPairToRealFourSpace u) = complexSecondDeriv (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u) ∧
    (complexSecondDeriv (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators → c.gluedLogVolume L (complexPairToRealFourSpace u) = potentialLogVolume (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u))
def ExistsControlledChartBoundedDepth : Prop := ∀ᶠ c in constantChoiceFilter, ∀ S : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L in atTop, ∀ u ∈ genericLocus, (∀ D, c.depth D u ≤ S) →
  ∃ Φ, IsControlledHolomorphicChart c L u Φ C 0
def ExistsControlledChartDeepFace : Prop := ∀ᶠ c in constantChoiceFilter, ∀ S : ℝ, ∃ S' C : ℝ, 1 ≤ C ∧ ∀ᶠ L in atTop, ∀ D, ∀ u ∈ c.potentialDomain (scaleParameter c L),
  S' < c.depth D u → (∀ j, c.depth (neighborFace D j) u ≤ S) → ∃ Φ, IsControlledHolomorphicChart c L u Φ C (C * Real.exp (-(errorZoneDepth L / 4)))
def ExistsChartDeepInTwoFaces : Prop := ∀ᶠ c in constantChoiceFilter, ∃ S C : ℝ, 1 ≤ C ∧ ∀ᶠ L in atTop, ∀ D j, ∀ u ∈ c.potentialDomain (scaleParameter c L),
  S < c.depth D u → S < c.depth (neighborFace D j) u → ∃ Φ, IsControlledHolomorphicChart c L u Φ C 0
def ExistsChartEverywhere : Prop := ∀ᶠ c in constantChoiceFilter, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L in atTop, ∀ u ∈ c.potentialDomain (scaleParameter c L),
  ∃ Φ, IsControlledHolomorphicChart c L u Φ C (C * Real.exp (-(errorZoneDepth L / 4)))
def ToricPotentialBoundedStrictlyPsh : Prop := ∀ A r : ℝ, 1 ≤ A → 0 < r → r ≤ 1 / 10 ^ 6 → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (t l₁ l₂ m₁ m₂ : ℝ) (b : Bool), 0 ≤ t → 0 ≤ l₁ → 0 ≤ l₂ → m₁ ∈ Icc (1 : ℝ) 2 → m₂ ∈ Icc (1 : ℝ) 2 →
    t * (A + l₁) < 4 / 5 → t * (A + l₂) < 4 / 5 → (b → t * (A + l₁ + l₂) < 4 / 5) →
    let y₁ : RealFourSpace → ℝ := fun x => l₁ - m₁ * r * (A + l₁) * x 0
    let y₂ : RealFourSpace → ℝ := fun x => l₂ - m₂ * r * (A + l₂) * x 2
    let u : RealFourSpace → ℝ := fun x => 2 * Real.log (A + l₁) + 2 * Real.log (A + l₂) + selfInteractionTerm A t (y₁ x) + selfInteractionTerm A t (y₂ x) +
      if b then farInteractionTerm A t (y₁ x + y₂ x) else farInteractionTerm A t (y₁ x) + farInteractionTerm A t (y₂ x)
    IsSmoothWithDerivBound 18 (ball 0 2) u C ∧ ∀ x ∈ ball (0 : RealFourSpace) 2, ∀ v, C⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv u x v, v⟫
end MonopoleEquations.BubbleGluing
