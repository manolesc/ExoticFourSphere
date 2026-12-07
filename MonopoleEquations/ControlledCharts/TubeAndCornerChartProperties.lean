import MonopoleEquations.ControlledCharts.BubbleGluingConstruction
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

def IsHolomorphicWithSignAt (Φ : ComplexTwoSpace → ComplexTwoSpace) (σ : ℝ) (p : ComplexTwoSpace) : Prop :=
  (σ = 1 ∧ AnalyticAt ℂ Φ p ∧ complexDerivDet Φ p ≠ 0) ∨
  (σ = -1 ∧ ∃ Ψ : ComplexTwoSpace → ComplexTwoSpace, Φ =ᶠ[𝓝 p] conjComplexPair ∘ Ψ ∧ AnalyticAt ℂ Ψ p ∧ complexDerivDet Ψ p ≠ 0)
structure LogAbsDetFDerivPullbackProperties : Prop where
  det_fderiv_real_eq_det_fderiv : ∀ (Φ : ComplexTwoSpace → ComplexTwoSpace) x, (fderiv ℝ (realMapOfComplexPairMap Φ) x).det = (fderiv ℝ Φ (realFourSpaceToComplexPair x)).det
  logAbsDetFDeriv_comp : ∀ (Φ Ψ : ComplexTwoSpace → ComplexTwoSpace) p, IsSmoothLocalDiffeomorphAt Ψ p → IsSmoothLocalDiffeomorphAt Φ (Ψ p) → logAbsDetFDeriv (Φ ∘ Ψ) p = logAbsDetFDeriv Φ (Ψ p) + logAbsDetFDeriv Ψ p ∧
    ∀ u, volumeFormPullback u (Φ ∘ Ψ) p = volumeFormPullback (volumeFormPullback u Φ) Ψ p
  isSmoothNear_of_isSmoothLocalDiffeomorphAt : ∀ (Φ : ComplexTwoSpace → ComplexTwoSpace) p, IsSmoothLocalDiffeomorphAt Φ p → IsSmoothNear (logAbsDetFDeriv Φ) p ∧ IsSmoothNear (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p) ∧
    (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p)).IsInvertible
  isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt : ∀ (Φ : ComplexTwoSpace → ComplexTwoSpace) σ p, IsHolomorphicWithSignAt Φ σ p → IsSmoothLocalDiffeomorphAt Φ p ∧ (∀ᶠ p' in 𝓝 p, IsHolomorphicWithSignAt Φ σ p') ∧
    complexSecondDeriv (logAbsDetFDeriv Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = 0 ∧ (σ = 1 → logAbsDetFDeriv Φ p = 2 * logNorm (complexDerivDet Φ p) ∧
      complexLinearPart (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p)) = fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p))
  isHolomorphicWithSignAt_comp : ∀ (Φ Ψ : ComplexTwoSpace → ComplexTwoSpace) σ σ' p, IsHolomorphicWithSignAt Ψ σ p → IsHolomorphicWithSignAt Φ σ' (Ψ p) → IsHolomorphicWithSignAt (Φ ∘ Ψ) (σ * σ') p
  complexSecondDeriv_pullbackPotential : ∀ (u : ComplexTwoSpace → ℝ) (Φ : ComplexTwoSpace → ComplexTwoSpace) σ p, IsHolomorphicWithSignAt Φ σ p → IsSmoothNear u (Φ p) → IsSmoothNear (volumeFormPullback u Φ) p ∧
    complexSecondDeriv (volumeFormPullback u Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p)) (complexSecondDeriv (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ p))) ∧
    complexSecondDeriv (u ∘ Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = complexSecondDeriv (volumeFormPullback u Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) ∧
    (complexSecondDeriv (volumeFormPullback u Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) ∈ posDefComplexLinearOperators ↔ complexSecondDeriv (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ p)) ∈ posDefComplexLinearOperators) ∧
    (complexSecondDeriv (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ p)) ∈ posDefComplexLinearOperators → potentialLogVolume (volumeFormPullback u Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = potentialLogVolume (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ p)))
  mem_posDefComplexLinearOperators_iff : ∀ (u : RealFourSpace → ℝ) x, IsSmoothNear u x → ((∀ v, v ≠ 0 → 0 < ⟪complexSecondDeriv u x v, v⟫) ↔ complexSecondDeriv u x ∈ posDefComplexLinearOperators) ∧
    (complexSecondDeriv u x ∈ posDefComplexLinearOperators → (∀ᶠ y in 𝓝 x, complexSecondDeriv u y ∈ posDefComplexLinearOperators) ∧ IsSmoothNear (potentialFrame u) x ∧ IsSmoothNear (potentialLogVolume u) x)
structure CarriesFrameFunctionProperties : Prop where
  potentialFrame_of_holomorphic_pullback : ∀ (u u' : ComplexTwoSpace → ℝ) (Φ : ComplexTwoSpace → ComplexTwoSpace) σ p, IsHolomorphicWithSignAt Φ σ p → IsSmoothNear u' (Φ p) → u =ᶠ[𝓝 p] volumeFormPullback u' Φ →
    complexSecondDeriv (u' ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ p)) ∈ posDefComplexLinearOperators →
    CarriesFrameFunctionAt (potentialFrame (u ∘ realFourSpaceToComplexPair)) (potentialFrame (u' ∘ realFourSpaceToComplexPair)) (potentialLogVolume (u ∘ realFourSpaceToComplexPair)) (potentialLogVolume (u' ∘ realFourSpaceToComplexPair)) (realMapOfComplexPairMap Φ) σ (complexPairToRealFourSpace p)
  trans : ∀ {e e' e'' f f' f'' φ ψ σ σ' x}, CarriesFrameFunctionAt e e' f f' φ σ x → CarriesFrameFunctionAt e' e'' f' f'' ψ σ' (φ x) →
    (∀ᶠ y in 𝓝 (φ x), (e' y).IsInvertible) → CarriesFrameFunctionAt e e'' f f'' (ψ ∘ φ) (σ * σ') x
  symm : ∀ {e e' f f' φ ψ σ x}, CarriesFrameFunctionAt e e' f f' φ σ x → IsSmoothNear ψ (φ x) → ψ (φ x) = x →
    (∀ᶠ y in 𝓝 (φ x), φ (ψ y) = y) → (∀ᶠ y in 𝓝 x, (e y).IsInvertible) →
    (∀ᶠ y in 𝓝 (φ x), (e' y).IsInvertible) → CarriesFrameFunctionAt e' e f' f ψ σ (φ x)
  congr : ∀ {e e' f f' φ φ' σ x}, CarriesFrameFunctionAt e e' f f' φ σ x → φ' =ᶠ[𝓝 x] φ → CarriesFrameFunctionAt e e' f f' φ' σ x
def baseFace (D : TubeFace) : TubeFace := if isVertical D then .vertical else .horizontal
structure FaceSymmetryProperties : Prop where
  faceSymmetry_holomorphic_invariant : ∀ D, ∀ u ∈ genericLocus, faceSymmetry D u ∈ genericLocus ∧ IsHolomorphicWithSignAt (faceSymmetry D) 1 u ∧ volumeFormPullback logVolumeDensity (faceSymmetry D) u = logVolumeDensity u ∧
    complexSecondDeriv (logSumSqTwoForms ∘ faceSymmetry D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) = complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)
  tubeChart_eq_faceSymmetry_comp : ∀ k D, tubeChart k D = faceSymmetry D ∘ tubeChart k (baseFace D) ∧ tubeDomain k D = tubeDomain k (baseFace D) ∧ faceChart D = faceSymmetry D ∘ faceChart (baseFace D)
  tubeLogDensityRatio_eq_baseFace : ∀ k, TubeAtlas k → ∀ D, ∀ p ∈ tubeDomain k D, tubeLogDensityRatio k D p = tubeLogDensityRatio k (baseFace D) p ∧ IsSmoothNear (tubeLogDensityRatio k D) p
  isOpen_genericLocus_and_potentials_smooth : IsOpen genericLocus ∧ ∀ u ∈ genericLocus, IsSmoothNear logSumSqTwoForms u ∧ IsSmoothNear logVolumeDensity u ∧ complexSecondDeriv (logVolumeDensity ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) = complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) ∧
    complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators
  planePotential_invariant_strictSubharmonic : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear pantsLogDensity w ∧ pantsLogDensity ((starRingEnd ℂ) w) = pantsLogDensity w ∧ pantsLogDensity (1 - w) = pantsLogDensity w ∧
    pantsLogDensity w⁻¹ - 4 * logNorm w = pantsLogDensity w ∧ 0 < Laplacian.laplacian pantsLogDensity w
def transitionAnnuli (k : Parameters) : Set ℂ := {w | (k.cutoffRadius ≤ ‖w - 1‖ ∧ ‖w - 1‖ ≤ 2 * k.cutoffRadius) ∨ (1 / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 1 / 2) ∨
  (2 ≤ ‖w‖ ∧ ‖w‖ ≤ 4)}
def TubeChartProperties : Prop := ∀ᶠ k in smallRadiusThenLargeLength, ∀ D : TubeFace,
  (∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (tubeCoordChangeFactor k D) (0, w) ∧ IsSmoothNear (tubeCoordChangeSnd k D) (0, w) ∧ tubeCoordChangeFactor k D (0, w) = 1 ∧
    tubeCoordChangeSnd k D (0, w) = w ∧ IsSmoothLocalDiffeomorphAt (tubeCoordChange k D) (0, w) ∧
    ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.1 ≠ 0 → rawFaceChart D p ∈ genericLocus ∧ IsHolomorphicWithSignAt (faceChart D) 1 p ∧ p ∈ tubeDomain k D ∧
      tubeChart k D p = faceChart D (tubeCoordChange k D p)) ∧
  (∀ p ∈ tubeDomain k D, p.2 ∉ transitionAnnuli k → IsHolomorphicWithSignAt (tubeChart k D) 1 p) ∧
  ∀ w ∈ transitionAnnuli k, ∀ j, endDepth D j w < depthThreshold k
def LogSumSqExtendsAcrossDivisor : Prop := ∀ D : TubeFace, ∃ uh : ComplexTwoSpace → ℝ, ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear uh (0, w) ∧
  complexSecondDeriv (uh ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (0, w)) ∈ posDefComplexLinearOperators ∧
  ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.1 ≠ 0 → complexSecondDeriv (logSumSqTwoForms ∘ faceChart D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = complexSecondDeriv (uh ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p)
def TubeLogDensityRatioExtends : Prop := ∀ᶠ k in smallRadiusThenLargeLength, ∀ D : TubeFace, ∃ R : ComplexTwoSpace → ℝ, ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear R (0, w) ∧
  R (0, w) = 0 ∧ ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.1 ≠ 0 → R p = tubeLogDensityRatio k D p
def cornerCoordinates (D : TubeFace) (j : Fin 3) (z : ComplexTwoSpace) : ComplexTwoSpace :=
  if isVertical D then ![(z.1, 2 * z.2 / (2 + z.2)), (z.1, z.2⁻¹ + 1 / 2), (z.1 * z.2, (2 - z.2 ^ 2) / (2 + z.2 ^ 2))] j
  else ![(z.1, z.2), (z.1 * z.2, z.2⁻¹), (z.1, (2 + z.2) / (2 - z.2))] j
def neighborFaceMultiplicity (D : TubeFace) (j : Fin 3) : ℝ := faceMultiplicity (neighborFace D j)
def cornerChart (k : Parameters) (D : TubeFace) (j : Fin 3) : ComplexTwoSpace → ComplexTwoSpace := tubeChart k D ∘ cornerCoordinates D j
def CornerChartProperties : Prop := ∀ᶠ c in constantChoiceFilter, ∀ (D : TubeFace) (j : Fin 3),
  (∀ z : ComplexTwoSpace, z.1 ≠ 0 → z.2 ≠ 0 → c.initialDepth + 1 < -(faceMultiplicity D * logNorm z.1) → c.initialDepth + 1 < -(neighborFaceMultiplicity D j * logNorm z.2) →
    cornerCoordinates D j z ∈ c.deepLocus D ∧ IsHolomorphicWithSignAt (cornerCoordinates D j) 1 z ∧ IsHolomorphicWithSignAt (cornerChart c.parameters D j) 1 z ∧ cornerChart c.parameters D j z ∈ genericLocus ∧
    tubeLogWeight c.initialDepth D (cornerCoordinates D j z) = -(faceMultiplicity D * logNorm z.1) ∧ endDepth D j (cornerCoordinates D j z).2 = -(neighborFaceMultiplicity D j * logNorm z.2) ∧
    c.depth D (cornerChart c.parameters D j z) = -(faceMultiplicity D * logNorm z.1) ∧ c.depth (neighborFace D j) (cornerChart c.parameters D j z) = -(neighborFaceMultiplicity D j * logNorm z.2) ∧
    (∀ E, E ≠ D → E ≠ neighborFace D j → c.depth E (cornerChart c.parameters D j z) = 0) ∧ (∀ i, i ≠ j → c.neighbourDepth D i (cornerCoordinates D j z).2 = 0) ∧
    ∀ z' : ComplexTwoSpace, cornerCoordinates D j z' = cornerCoordinates D j z → z' = z ∨ z' = -z) ∧
  (∀ p ∈ c.deepLocus D, c.initialDepth + 1 < endDepth D j p.2 → ∃ z : ComplexTwoSpace, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ cornerCoordinates D j z = p ∧
    tubeLogWeight c.initialDepth D p = -(faceMultiplicity D * logNorm z.1) ∧ endDepth D j p.2 = -(neighborFaceMultiplicity D j * logNorm z.2)) ∧
  (∀ u ∈ genericLocus, ∀ E, E ≠ D → 2 * c.initialDepth + 3 ≤ c.depth D u → c.depth E u ≠ 0 → ∃ i, E = neighborFace D i) ∧
  neighborFace D j ≠ D ∧ (∀ i, neighborFace D i = neighborFace D j → i = j) ∧ ∃ j', neighborFace (neighborFace D j) j' = D ∧ cornerInTriangle (neighborFace D j) j' = cornerInTriangle D j
def CornerErrorTermExpansion : Prop := ∀ᶠ k in smallRadiusThenLargeLength, ∀ (D : TubeFace) (j : Fin 3), ∃ (Rc : ComplexTwoSpace → ℝ) (κ : ℝ), IsSmoothNear Rc 0 ∧ Rc 0 = 0 ∧
  ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 →
    volumeFormPullback logVolumeDensity (cornerChart k D j) z = Rc z + κ - 2 * logNorm z.1 - 2 * logNorm z.2 ∧ pantsEndLogDensity D j (cornerCoordinates D j z).2 = Rc (0, z.2) ∧
    tubeLogDensityRatio k D (cornerCoordinates D j z) = Rc z - Rc (0, z.2) ∧ extendByZero k (neighborFace D j) (tubeLogDensityRatio k (neighborFace D j)) (cornerChart k D j z) = Rc z - Rc (z.1, 0) ∧
    ∀ j', neighborFace (neighborFace D j) j' = D → extendByZero k (neighborFace D j) (fun p => pantsEndLogDensity (neighborFace D j) j' p.2) (cornerChart k D j z) = Rc (z.1, 0)
def PotentialsSmooth : Prop := ∀ᶠ c in constantChoiceFilter,
  (∀ u ∈ genericLocus, IsSmoothNear c.overlapCorrection u ∧ ((∀ D, c.depth D u < c.terminalDepth) → c.overlapCorrection =ᶠ[𝓝 u] fun _ => 0)) ∧
  (∀ t : ℝ, 0 ≤ t → IsOpen (c.potentialDomain t) ∧ IsOpen (c.enlargedRegion t) ∧ c.potentialDomain t ⊆ c.enlargedRegion t ∧
    ∀ u ∈ c.enlargedRegion t, IsSmoothNear (fun z : ℝ × ComplexTwoSpace => c.potential z.1 z.2) (t, u)) ∧
  (∀ (t : ℝ) D (w : ℂ), 0 ≤ t → w ≠ 0 → w ≠ 1 → (∀ j, t * (c.lengthOffset + c.neighbourDepth D j w) < 1) →
    IsSmoothNear (fun z : ℝ × ℂ => c.basePotential z.1 D z.2) (t, w)) ∧
  ∀ (t : ℝ) D, 0 ≤ t → ∀ p ∈ c.deepLocus D, tubeChart c.parameters D p ∈ c.enlargedRegion t → IsSmoothNear (c.tubeModelPotential t D) p
def PullbackPotentialEqTubeModel : Prop := ∀ᶠ c in constantChoiceFilter, ∀ (t : ℝ) D, ∀ p ∈ c.deepLocus D,
  (c.terminalDepth + 1 ≤ tubeLogWeight c.initialDepth D p ∨ ∀ j, c.neighbourDepth D j p.2 ≤ c.terminalDepth) →
  volumeFormPullback (c.potential t) (tubeChart c.parameters D) p = c.tubeModelPotential t D p + (1 - smoothStep (tubeLogWeight c.initialDepth D p - c.terminalDepth)) * tubeLogDensityRatio c.parameters D p
def CornerToricForm : Prop := ∀ᶠ c in constantChoiceFilter, ∀ (D : TubeFace) (j : Fin 3), ∃ κ : ℝ, ∀ (t : ℝ) (z : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 →
  c.terminalDepth + 1 ≤ -(faceMultiplicity D * logNorm z.1) → c.terminalDepth + 1 ≤ -(neighborFaceMultiplicity D j * logNorm z.2) →
  volumeFormPullback (c.potential t) (cornerChart c.parameters D j) z = κ - 2 * logNorm z.1 - 2 * logNorm z.2 + selfInteractionTerm c.lengthOffset t (-(faceMultiplicity D * logNorm z.1)) +
    selfInteractionTerm c.lengthOffset t (-(neighborFaceMultiplicity D j * logNorm z.2)) + if cornerInTriangle D j then farInteractionTerm c.lengthOffset t (-(faceMultiplicity D * logNorm z.1) + -(neighborFaceMultiplicity D j * logNorm z.2))
      else farInteractionTerm c.lengthOffset t (-(faceMultiplicity D * logNorm z.1)) + farInteractionTerm c.lengthOffset t (-(neighborFaceMultiplicity D j * logNorm z.2))
end MonopoleEquations.BubbleGluing
