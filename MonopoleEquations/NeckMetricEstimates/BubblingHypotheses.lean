import MonopoleEquations.NeckMetricEstimates.BubblingData
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

def IsRegularFibreDataAt (D : HolomorphicFibreData) (z : ℂ) : Prop := IsSmoothNear D.coord z ∧ IsSmoothNear D.logDensity z ∧ (fderiv ℝ D.coord z).IsInvertible ∧
  ∃ ph : ℂ → ℂ, IsSmoothNear ph z ∧ ∀ᶠ y in 𝓝 z, D.phaseDifferential y = fderiv ℝ ph y

def FibreDataCarrySpec : Prop :=
  (∀ D z, IsRegularFibreDataAt D z → ∀ᶠ y in 𝓝 z, IsRegularFibreDataAt D y) ∧ (∀ D D' φ z, IsRegularFibreDataAt D z → CarriesHolomorphicallyAt D D' φ z → ∀ᶠ y in 𝓝 z, CarriesHolomorphicallyAt D D' φ y) ∧
  (∀ D D' D'' φ φ' z, IsRegularFibreDataAt D z → IsRegularFibreDataAt D' (φ z) → CarriesHolomorphicallyAt D D' φ z → CarriesHolomorphicallyAt D' D'' φ' (φ z) → CarriesHolomorphicallyAt D D'' (φ' ∘ φ) z) ∧
  (∀ D D' z, IsRegularFibreDataAt D z → CarriesHolomorphicallyAt D D' id z → IsRegularFibreDataAt D' z ∧ CarriesHolomorphicallyAt D' D id z) ∧
  (∀ D D' φ z, IsRegularFibreDataAt D z → IsRegularFibreDataAt D' (φ z) → CarriesHolomorphicallyAt D D' φ z → (fderiv ℝ φ z).IsInvertible)

namespace BubblingData
variable (K : BubblingData)
def withBaseData (D : HolomorphicFibreData) (b : ℂ → ℝ) : BubblingData := { K with baseData := { K.baseData with baseData := fun _ => D, depth := b } }
def IsAdmissibleHeightDepth (p ah b : ℝ) : Prop := 1 < ah ∧ 0 ≤ b ∧ b ≤ K.gluing.depth / 2 ∧ ah + b / 2 < 3 / 5 * K.widthOfDepth p b
def NumericalHypotheses : Prop := 1 ≤ K.constants.lengthOffset ∧ 0 < K.kappa ∧ K.kappa ≤ 1 / 10 ^ 6 ∧ 100 * K.constants.lengthOffset ≤ K.kappa * √K.gluing.depth ∧ 100 ≤ K.kappa * √K.gluing.depth
def IsRegularPoint (p σ : ℝ) (x : RealFourSpace) : Prop :=
  IsRegularFibreDataAt (K.baseData.baseData σ) (realFourSpaceToComplexPair x).2 ∧ IsSmoothNear K.baseData.depth (realFourSpaceToComplexPair x).2 ∧ (∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, 0 ≤ K.baseData.depth y) ∧ K.IsAdmissibleHeightDepth p (height x) (K.baseDepth x)
def comparisonForm (p σ : ℝ) (x v : RealFourSpace) : ℝ :=
  ⟪complexSymmProduct (fderiv ℝ height x ∘L (K.widthShiftedCoframe p σ x).inverse) (fderiv ℝ height x ∘L (K.widthShiftedCoframe p σ x).inverse) v, v⟫ / height x ^ 2 +
    Real.exp ((K.baseData.baseData σ).logDensity (realFourSpaceToComplexPair x).2) * ‖secondComplexCoord v‖ ^ 2
def IsUniformlyPositive (p σ : ℝ) (x : RealFourSpace) (c : ℝ) : Prop := K.blendedMetricMatrix p σ x ∈ posDefComplexLinearOperators ∧ (∀ v, c * K.comparisonForm p σ x v ≤ ⟪K.blendedMetricMatrix p σ x v, v⟫) ∧
  ((K.complexSecondDerivMatrix p σ x ∈ posDefComplexLinearOperators ∧ K.widthShiftedCoframe p σ x = K.coframe σ x ∧ ∀ v, c * K.comparisonForm p σ x v ≤ ⟪K.complexSecondDerivMatrix p σ x v, v⟫) ∨
    ∀ᶠ z : ℝ × RealFourSpace in 𝓝 (p, x), K.interpolationWeight z.1 z.2 = 0)
def baseMapLift (φ : ℂ → ℂ) (x : RealFourSpace) : RealFourSpace := complexPairToRealFourSpace ((realFourSpaceToComplexPair x).1, φ (realFourSpaceToComplexPair x).2)
end BubblingData

def ProfileJetBounds : Prop := (∀ K : BubblingData, K.NumericalHypotheses → ∀ p ah b, K.IsAdmissibleHeightDepth p ah b →
    IsSmoothNear (fun z : ℝ × ℝ × ℝ => K.potentialPerturbation z.1 z.2) (p, ah, b) ∧ IsSmoothNear (fun z : ℝ × ℝ => K.widthOfDepth z.1 z.2) (p, b) ∧
    K.fullWidth ≤ K.widthOfDepth p b ∧ K.widthOfDepth p b ≤ K.fullWidth * K.gluing.depth ^ 3 ∧ (p ≤ 0 ∨ K.kappa * K.gluing.depth ≤ K.constants.lengthOffset + b → K.widthOfDepth p b = K.fullWidth) ∧
    (K.constants.lengthOffset + b ≤ K.kappa * √K.gluing.depth → K.widthOfDepth p b = K.widthOfDepth p 0)) ∧
  ∀ (κ : ℝ) (k : ℕ), ∃ C : ℝ, ∀ K : BubblingData, K.NumericalHypotheses → K.kappa = κ → ∀ p a₀ b₀, 2 < a₀ → 0 ≤ b₀ →
    let S := {t : ℝ × ℝ | |t.1 - 1| ≤ 1 / 2 ∧ |t.2 - 1| ≤ 1 / 2 ∧
      K.IsAdmissibleHeightDepth p (a₀ * t.1) ((K.constants.lengthOffset + b₀) * t.2 - K.constants.lengthOffset)}
    JetBoundedOn k C S (fun t => K.potentialPerturbation p (a₀ * t.1, (K.constants.lengthOffset + b₀) * t.2 - K.constants.lengthOffset) + 2 * Real.log a₀ - 2 * Real.log K.constants.lengthOffset) ∧
    JetBoundedOn k C S (fun t => Real.log (K.widthOfDepth p ((K.constants.lengthOffset + b₀) * t.2 - K.constants.lengthOffset)) - Real.log (K.widthOfDepth p b₀)) ∧
    JetBoundedOn k C S (fun t => K.depthCutoff ((K.constants.lengthOffset + b₀) * t.2 - K.constants.lengthOffset))

def ProfileConvexity : Prop := ∃ c > 0, ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, ∀ K : BubblingData, K.NumericalHypotheses → K.kappa = κ → ∀ p ah b, K.IsAdmissibleHeightDepth p ah b →
  (p ≤ 0 ∨ K.constants.lengthOffset + b ≤ κ * √K.gluing.depth ∨ κ * K.gluing.depth ≤ K.constants.lengthOffset + b ∨ ah ≤ 2 * κ * K.widthOfDepth p b →
    ∀ s t : ℝ, c * (s ^ 2 / ah ^ 2 + t ^ 2 / (K.constants.lengthOffset + b) ^ 2) ≤
      fderiv ℝ (fderiv ℝ fun q : ℝ × ℝ => K.interpolatedPotential p q.1 q.2) (ah, b) (s, t) (s, t)) ∧
  (K.constants.lengthOffset + b ≤ κ * √K.gluing.depth → c / ah ^ 2 ≤ fderiv ℝ (fderiv ℝ (K.potentialPerturbation p)) (ah, b) (1, 0) (1, 0) ∧
    |fderiv ℝ (K.potentialPerturbation p) (ah, b) (1, 0)| ≤ C / ah ∧ |fderiv ℝ (K.potentialPerturbation p) (ah, b) (0, 1)| ≤ C / K.gluing.depth ∧
    |fderiv ℝ (fderiv ℝ (K.potentialPerturbation p)) (ah, b) (1, 0) (0, 1)| ≤ C / (K.gluing.depth * ah) ∧
    |fderiv ℝ (fderiv ℝ (K.potentialPerturbation p)) (ah, b) (0, 1) (0, 1)| ≤ C / K.gluing.depth)

def CoframeSpec : Prop := ∀ (K : BubblingData) p σ x, K.NumericalHypotheses → K.IsRegularPoint p σ x →
  (∃ ph : ℂ → ℂ, IsSmoothNear ph (realFourSpaceToComplexPair x).2 ∧ (∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, (K.baseData.baseData σ).phaseDifferential y = fderiv ℝ ph y) ∧
    IsCoordinatePrimitive (K.coframe σ) (fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2, (K.baseData.baseData σ).coord (realFourSpaceToComplexPair y).2)) x) ∧
  (K.widthShiftedCoframe p σ x).IsInvertible ∧ (K.widthShiftedCoframe p σ x).det = (fderiv ℝ (K.baseData.baseData σ).coord (realFourSpaceToComplexPair x).2).det ∧
  IsSmoothNear (K.potential p σ) x ∧ IsSmoothNear (K.widthShiftedCoframe p σ) x ∧ IsSmoothNear (K.blendedMetricMatrix p σ) x ∧ (∀ᶠ y in 𝓝 x, K.IsAdmissibleHeightDepth p (BubblingData.height y) (K.baseDepth y) →  K.IsRegularPoint p σ y) ∧
  0 ≤ K.interpolationWeight p x ∧ K.interpolationWeight p x ≤ 1 ∧ (∀ v w, ⟪K.blendedMetricMatrix p σ x v, w⟫ = ⟪v, K.blendedMetricMatrix p σ x w⟫) ∧
  ∀ v, K.blendedMetricMatrix p σ x (complexStructure v) = complexStructure (K.blendedMetricMatrix p σ x v)

def CovariantUnderBaseDataChange : Prop := ∀ (K : BubblingData) (D D' : HolomorphicFibreData) (b b' : ℂ → ℝ) (φ : ℂ → ℂ) p x (a : ℝ) (c : ℝ), K.NumericalHypotheses →
  (K.withBaseData D b).IsRegularPoint p 0 x → (K.withBaseData D' b').IsRegularPoint p 0 (BubblingData.baseMapLift φ x) → CarriesHolomorphicallyAt D D' φ (realFourSpaceToComplexPair x).2 →
  (∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, b' (φ y) = b y) →
  let Φ : RealFourSpace → RealFourSpace := fun y => BubblingData.baseMapLift φ y + complexPairToRealFourSpace (a * Complex.I, 0)
  IsSmoothNear Φ x ∧ ((K.withBaseData D b).IsUniformlyPositive p 0 x c ↔ (K.withBaseData D' b').IsUniformlyPositive p 0 (Φ x) c) ∧ ((K.withBaseData D b).IsUniformlyPositive p 0 x c →
    CarriesFrameFunctionAtPoint ((K.withBaseData D b).frame p 0) ((K.withBaseData D' b').frame p 0) ((K.withBaseData D b).logVolumeRatio p 0) ((K.withBaseData D' b').logVolumeRatio p 0) Φ 1 x)

def cuspBaseData (K : BubblingData) (ζ : ℂ → ℂ) (b : ℂ → ℝ) : HolomorphicFibreData :=
  ⟨ζ, fun y => selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹ (b y), fderiv ℝ fun y => ((-(b y) / 2 : ℝ) : ℂ)⟩
def PositivityNearCusps : Prop := ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ A : ℝ, ∃ c > 0, ∀ K : BubblingData, K.NumericalHypotheses → K.kappa = κ → K.constants.lengthOffset = A →
  ∀ (ζ : ℂ → ℂ) (b : ℂ → ℝ) p x, (K.withBaseData (cuspBaseData K ζ b) b).IsRegularPoint p 0 x → (∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, b y = -2 * (ζ y).re) →
    (K.withBaseData (cuspBaseData K ζ b) b).shiftedHeight x < 11 / 20 * (K.withBaseData (cuspBaseData K ζ b) b).widthAt p x → (K.withBaseData (cuspBaseData K ζ b) b).IsUniformlyPositive p 0 x c

def chartBaseData (Zh ph : ℝ × ℂ → ℂ) (Uh : ℝ × ℂ → ℝ) (κ : ℂ → ℝ) (σ : ℝ) : HolomorphicFibreData :=
  ⟨fun y => Zh (σ, y), fun y => Uh (σ, y), fderiv ℝ fun y => ph (σ, y) + κ y * Complex.I⟩
def PositivityAwayFromCusps : Prop := ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ A CB : ℝ, 1 ≤ CB → ∃ c > 0, ∃ L₀ : ℝ, ∀ K : BubblingData, K.NumericalHypotheses → K.kappa = κ →
  K.constants.lengthOffset = A → L₀ ≤ K.gluing.depth → ∀ σ₀ Wd z₀ m ψ Zh ph Uh bh κ', AdaptedChart K.constants K.gluing K.baseData CB σ₀ Wd z₀ m ψ Zh ph Uh bh κ' →
  (∀ z ∈ K.gluing.cuspComplement, 0 ≤ K.baseData.depth z) → ∀ σ ∈ Wd, ∀ p x, (realFourSpaceToComplexPair x).2 ∈ ball (0 : ℂ) 1 → K.baseData.depth (ψ (realFourSpaceToComplexPair x).2) ≤ 10 * (A + CB) →
  K.gluing.depth ^ (1 / 20 : ℝ) < BubblingData.height x → K.IsAdmissibleHeightDepth p (BubblingData.height x) (K.baseData.depth (ψ (realFourSpaceToComplexPair x).2)) →
    (K.withBaseData (chartBaseData Zh ph Uh κ' σ) (K.baseData.depth ∘ ψ)).IsRegularPoint p 0 x ∧ (K.withBaseData (chartBaseData Zh ph Uh κ' σ) (K.baseData.depth ∘ ψ)).IsUniformlyPositive p 0 x c

def BubblingData.StandingHypotheses (K : BubblingData) (D : ℝ × ℝ → ℂ) (CB : ℝ) : Prop := K.NumericalHypotheses ∧ K.gluing.IsAdmissible ∧ K.gluing.params = K.constants.parameters ∧ 1 ≤ CB ∧
  1000 * (K.constants.lengthOffset + CB) ≤ K.kappa * √K.gluing.depth ∧ 0 ≤ K.constants.initialDepth ∧ K.constants.initialDepth + 10 ≤ K.constants.lengthOffset ∧ BaseGeometry K.constants K.gluing D K.baseData CB
def BubblingData.UniformlyPositive (K : BubblingData) (c : ℝ) : Prop := 0 < c ∧ ∀ p σ, ∀ x ∈ K.gluingRegion p, K.IsRegularPoint p σ x ∧ K.IsUniformlyPositive p σ x c
def PositivityEverywhere : Prop := ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ A CB : ℝ, ∃ c > 0, ∃ L₀ : ℝ, ∀ (K : BubblingData) D, K.StandingHypotheses D CB → K.kappa = κ →
  K.constants.lengthOffset = A → L₀ ≤ K.gluing.depth → K.UniformlyPositive c

def FrameSmoothAndDeckInvariant : Prop := ∀ (K : BubblingData) (D : ℝ × ℝ → ℂ) (CB c : ℝ), K.StandingHypotheses D CB → K.UniformlyPositive c →
  IsOpen {z : ℝ × RealFourSpace | z.2 ∈ K.gluingRegion z.1} ∧
  (∀ p σ, ∀ x ∈ K.gluingRegion p, IsSmoothNear (fun z : (ℝ × ℝ) × RealFourSpace => K.frame z.1.1 z.1.2 z.2) ((p, σ), x) ∧
    IsSmoothNear (fun z : (ℝ × ℝ) × RealFourSpace => K.logVolumeRatio z.1.1 z.1.2 z.2) ((p, σ), x) ∧ (K.frame p σ x).IsInvertible) ∧
  (∀ p σ j k m, ∀ x ∈ K.gluingRegion p, K.deckTranslation j k m x ∈ K.gluingRegion p ∧
    CarriesFrameFunctionAtPoint (K.frame p σ) (K.frame p σ) (K.logVolumeRatio p σ) (K.logVolumeRatio p σ) (K.deckTranslation j k m) 1 x) ∧
  ∀ p σ σ', ∀ x ∈ K.gluingRegion p, CB ≤ K.baseDepth x → CarriesFrameFunctionAtPoint (K.frame p σ) (K.frame p σ') (K.logVolumeRatio p σ) (K.logVolumeRatio p σ') id 1 x
def ReflectionsReverseFrame : Prop := ∀ (K : BubblingData) (D : ℝ × ℝ → ℂ) (CB c : ℝ), K.StandingHypotheses D CB → K.UniformlyPositive c →
  ∀ p σ σ', ∀ x ∈ K.gluingRegion p, 9 / 20 * K.widthAt p x < K.shiftedHeight x → ∀ z', K.gluing.IsReflection (realFourSpaceToComplexPair x).2 z' →
    CB + 1 ≤ K.baseDepth x ∨ (K.baseData.deformationTime ≤ σ ∧ σ' = σ ∧ ∀ θ n j k, |n| ≤ 1 → (realFourSpaceToComplexPair x).2 ≠ D (θ, n) + K.gluing.torusLattice j k) →
    ∃ r : ℂ → ℂ, r (realFourSpaceToComplexPair x).2 = z' ∧ IsSmoothNear r (realFourSpaceToComplexPair x).2 ∧ (∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, K.gluing.IsReflection y (r y)) ∧
      IsSmoothNear (K.foldMap p r) x ∧ ∀ᶠ y in 𝓝 x, K.foldMap p r y ∈ K.gluingRegion p ∧ ∀ τ τ', (τ = σ ∧ τ' = σ' ∨ CB + 1 ≤ K.baseDepth x) →
        CarriesFrameFunctionAtPoint (K.frame p τ) (K.frame p τ') (K.logVolumeRatio p τ) (K.logVolumeRatio p τ') (K.foldMap p r) (-1) y
def FrameCarriedToHorizontalPosTube : Prop := ∀ (K : BubblingData) (D : ℝ × ℝ → ℂ) (CB c : ℝ), K.StandingHypotheses D CB → K.UniformlyPositive c →
  ∀ p j, ∀ x ∈ K.gluingRegion p, (realFourSpaceToComplexPair x).2 ∈ K.gluing.sheetRegion j → BubblingData.height x < K.kappa * K.gluing.depth → IsSmoothNear (K.tubeCoordHorizontalDeck j) x ∧
    CarriesFrameFunctionAtPoint (K.frame p 0) (potentialFrame (K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) .horizontalDeck ∘ realFourSpaceToComplexPair)) (K.logVolumeRatio p 0)
      (potentialLogVolume (K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) .horizontalDeck ∘ realFourSpaceToComplexPair)) (K.tubeCoordHorizontalDeck j) 1 x
def FrameCarriedToHorizontalNegTube : Prop := ∀ (K : BubblingData) (D : ℝ × ℝ → ℂ) (CB c : ℝ), K.StandingHypotheses D CB → K.UniformlyPositive c →
  ∀ p σ j k, ∀ x ∈ K.gluingRegion p, (realFourSpaceToComplexPair x).2 ∈ K.gluing.latticeDiskRegion j k → σ = 0 ∨ CB ≤ K.baseDepth x →
    BubblingData.height x < K.kappa * K.gluing.depth ∨ 3 * K.kappa * K.gluing.depth < K.constants.lengthOffset + K.baseDepth x → IsSmoothNear (K.tubeCoordHorizontalNeg j k) x ∧
    CarriesFrameFunctionAtPoint (K.frame p σ) (potentialFrame (K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) .horizontalNeg ∘ realFourSpaceToComplexPair)) (K.logVolumeRatio p σ)
      (potentialLogVolume (K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) .horizontalNeg ∘ realFourSpaceToComplexPair)) (K.tubeCoordHorizontalNeg j k) (-1) x
def FrameCarriedToProductModel : Prop := (∀ (K : BubblingData) (D : ℝ × ℝ → ℂ) (CB c : ℝ), K.StandingHypotheses D CB → K.UniformlyPositive c →
    ∀ p σ, K.baseData.deformationTime ≤ σ → ∀ x ∈ K.gluingRegion p,
    |((K.baseData.baseData σ).coord (realFourSpaceToComplexPair x).2).re| < π / K.baseData.periodScale σ - K.baseData.stripMargin → 2 * K.kappa * K.gluing.depth < BubblingData.height x ∨ p ≤ 0 →
    IsSmoothNear (K.productCoord p σ) x ∧ CarriesFrameFunctionAtPoint (K.frame p σ) (potentialFrame (TubeModelGeometry.logCosPotential (K.baseData.periodScale σ) (π / K.widthOfDepth p 0))) (K.logVolumeRatio p σ)
      (fun w => potentialLogVolume (TubeModelGeometry.logCosPotential (K.baseData.periodScale σ) (π / K.widthOfDepth p 0)) w + K.productOffset p σ) (K.productCoord p σ) 1 x) ∧
  ∀ A CB : ℝ, ∃ C, ∀ (K : BubblingData) D, K.StandingHypotheses D CB → K.constants.lengthOffset = A →
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => K.productOffset z.1 z.2) ∧ ∀ p σ, K.baseData.deformationTime ≤ σ → |K.productOffset p σ| ≤ C

end MonopoleEquations.BubbleGluing
