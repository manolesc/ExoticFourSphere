import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
import MonopoleEquations.NeckMetricEstimates.UniformBoundsInverseSqrt
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations

def complexStructureCLM : RealFourSpace →L[ℝ] RealFourSpace := leftRightMulCLM (imaginaryUnits 0) 1

def complexSecondDeriv (u : RealFourSpace → ℝ) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  (1 / 2 : ℝ) • (fderiv ℝ (gradient u) x - complexStructureCLM ∘L fderiv ℝ (gradient u) x ∘L complexStructureCLM)

def complexSymmProduct (α β : RealFourSpace →L[ℝ] ℝ) : RealFourSpace →L[ℝ] RealFourSpace :=
  let a := (InnerProductSpace.toDual ℝ RealFourSpace).symm α
  let b := (InnerProductSpace.toDual ℝ RealFourSpace).symm β
  (1 / 4 : ℝ) • (α.smulRight b + β.smulRight a - (α ∘L complexStructureCLM).smulRight (complexStructureCLM b) - (β ∘L complexStructureCLM).smulRight (complexStructureCLM a))

def posDefComplexLinearOperators : Set (RealFourSpace →L[ℝ] RealFourSpace) := {H | H ∈ posDefOperators ∧ ∀ v, H (complexStructure v) = complexStructure (H v)}

def frameOfMetric (θ H : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) : Frame := fun x => (θ x).inverse ∘L inverseSqrt (H x)

def potentialFrame (u : RealFourSpace → ℝ) : Frame := fun x => inverseSqrt (complexSecondDeriv u x)

def realMapOfComplexPairMap (Φ : ℂ × ℂ → ℂ × ℂ) : RealFourSpace → RealFourSpace := complexPairToRealFourSpace ∘ Φ ∘ realFourSpaceToComplexPair

def conjComplexPair (z : ℂ × ℂ) : ℂ × ℂ := ((starRingEnd ℂ) z.1, (starRingEnd ℂ) z.2)

def complexDerivDet (Φ : ℂ × ℂ → ℂ × ℂ) (z : ℂ × ℂ) : ℂ :=
  (fderiv ℂ Φ z (1, 0)).1 * (fderiv ℂ Φ z (0, 1)).2 - (fderiv ℂ Φ z (0, 1)).1 * (fderiv ℂ Φ z (1, 0)).2

structure ComplexSecondDerivCalculus : Prop where
  inner_complexSecondDeriv_eq : ∀ {u x}, IsSmoothNear u x → ∀ v w, ⟪complexSecondDeriv u x v, w⟫ =
    (fderiv ℝ (fderiv ℝ u) x v w + fderiv ℝ (fderiv ℝ u) x (complexStructure v) (complexStructure w)) / 2
  complexSecondDeriv_selfAdjoint_complexLinear : ∀ {u x}, IsSmoothNear u x → (∀ v w, ⟪complexSecondDeriv u x v, w⟫ = ⟪v, complexSecondDeriv u x w⟫) ∧ ∀ v, complexSecondDeriv u x (complexStructure v) = complexStructure (complexSecondDeriv u x v)
  isSmoothNear_complexSecondDeriv : ∀ {u x}, IsSmoothNear u x → IsSmoothNear (complexSecondDeriv u) x
  contDiffOn_parametric : ∀ {u : ℝ → RealFourSpace → ℝ} {U : Set RealFourSpace}, IsOpen U →
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => u z.1 z.2) (univ ×ˢ U) →
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => complexSecondDeriv (u z.1) z.2) (univ ×ˢ U)
  complexSecondDeriv_congr_eventuallyEq : ∀ {u u' x}, u =ᶠ[𝓝 x] u' → complexSecondDeriv u =ᶠ[𝓝 x] complexSecondDeriv u'
  inner_complexSymmProduct_apply : ∀ α β v w, ⟪complexSymmProduct α β v, w⟫ =
    (α v * β w + β v * α w + α (complexStructure v) * β (complexStructure w) + β (complexStructure v) * α (complexStructure w)) / 4
  norm_complexSymmProduct_le : ∀ α β, ‖complexSymmProduct α β‖ ≤ ‖α‖ * ‖β‖
  exists_bilinear_complexSymmProduct : ∃ L : (RealFourSpace →L[ℝ] ℝ) →L[ℝ] (RealFourSpace →L[ℝ] ℝ) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace), ∀ α β, L α β = complexSymmProduct α β
  complexSecondDeriv_const_add_linear : ∀ (c : ℝ) (L : RealFourSpace →L[ℝ] ℝ) x, complexSecondDeriv (fun y => c + L y) x = 0
  complexSecondDeriv_add_sub : ∀ {u u' x}, IsSmoothNear u x → IsSmoothNear u' x → complexSecondDeriv (fun y => u y + u' y) x = complexSecondDeriv u x + complexSecondDeriv u' x ∧
    complexSecondDeriv (fun y => u y - u' y) x = complexSecondDeriv u x - complexSecondDeriv u' x
  complexSecondDeriv_const_mul : ∀ {u x} (c : ℝ), IsSmoothNear u x → complexSecondDeriv (fun y => c * u y) x = c • complexSecondDeriv u x
  complexSecondDeriv_mul : ∀ {u u' x}, IsSmoothNear u x → IsSmoothNear u' x → complexSecondDeriv (fun y => u y * u' y) x =
    u x • complexSecondDeriv u' x + u' x • complexSecondDeriv u x + (2 : ℝ) • complexSymmProduct (fderiv ℝ u x) (fderiv ℝ u' x)
  complexSecondDeriv_comp : ∀ {u x} {χ : ℝ → ℝ}, IsSmoothNear u x → IsSmoothNear χ (u x) → complexSecondDeriv (χ ∘ u) x =
    deriv χ (u x) • complexSecondDeriv u x + deriv (deriv χ) (u x) • complexSymmProduct (fderiv ℝ u x) (fderiv ℝ u x)
  norm_complexSecondDeriv_le : ∀ {u x}, IsSmoothNear u x → ‖complexSecondDeriv u x‖ ≤ ‖iteratedFDeriv ℝ 2 u x‖
  complexSecondDeriv_slowlyVarying : ∀ {u u' χ x} (v : RealFourSpace), IsSmoothNear u x → IsSmoothNear u' x → IsSmoothNear χ x →
    (1 - χ x) * ⟪complexSecondDeriv u x v, v⟫ + χ x * ⟪complexSecondDeriv u' x v, v⟫ -
      (|u' x - u x| * ‖iteratedFDeriv ℝ 2 χ x‖ + 2 * ‖fderiv ℝ χ x‖ * ‖fderiv ℝ u' x - fderiv ℝ u x‖) * ‖v‖ ^ 2 ≤
    ⟪complexSecondDeriv (fun y => (1 - χ y) * u y + χ y * u' y) x v, v⟫
  inner_complexSecondDeriv_comp_of_normalizes : ∀ {u : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {x}, IsSmoothNear φ x → IsSmoothNear u (φ x) → (∀ᶠ y in 𝓝 x, NormalizesComplexStructure (fderiv ℝ φ y)) →
    ∀ v w, ⟪complexSecondDeriv (u ∘ φ) x v, w⟫ = ⟪complexSecondDeriv u (φ x) (fderiv ℝ φ x v), fderiv ℝ φ x w⟫
  hasUniformDerivBounds_complexSecondDeriv : ∀ {ι : Type} (k : ℕ) (S : ι → Set RealFourSpace) (w : ι → ℝ) (u : ι → RealFourSpace → ℝ), HasUniformDerivBounds (k + 2) S w u →
    HasUniformDerivBounds k S w fun i => complexSecondDeriv (u i)
  hasUniformDerivBounds_weighted : ∀ {ι : Type} (k : ℕ) (S : ι → Set RealFourSpace) (w : ι → ℝ) (u : ι → RealFourSpace → ℝ), (∀ i, ∀ x ∈ S i, IsSmoothNear (u i) x) →
    HasUniformDerivBounds (k + 1) S w (fun i => fderiv ℝ (u i)) → HasUniformDerivBounds k S w fun i => complexSecondDeriv (u i)

structure HolomorphicMapCalculus : Prop where
  smooth_complexLinear_realMap_of_analyticAt : ∀ {Φ : ℂ × ℂ → ℂ × ℂ} {x : RealFourSpace}, AnalyticAt ℂ Φ (realFourSpaceToComplexPair x) →
    IsSmoothNear (realMapOfComplexPairMap Φ) x ∧ (∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ (realMapOfComplexPairMap Φ) y (complexStructure v) = complexStructure (fderiv ℝ (realMapOfComplexPairMap Φ) y v)) ∧
    (∀ v, fderiv ℝ (realMapOfComplexPairMap Φ) x v = complexPairToRealFourSpace (fderiv ℂ Φ (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair v))) ∧
    (fderiv ℝ (realMapOfComplexPairMap Φ) x).det = ‖complexDerivDet Φ (realFourSpaceToComplexPair x)‖ ^ 2 ∧
    AnalyticAt ℂ (complexDerivDet Φ) (realFourSpaceToComplexPair x)
  exists_clm_realMapOfConj_anticomm : ∃ L : RealFourSpace →L[ℝ] RealFourSpace, (L : RealFourSpace → RealFourSpace) = realMapOfComplexPairMap conjComplexPair ∧ IsOrientedOrthogonalNormalizingIf L True ∧ ∀ v, L (complexStructure v) = -complexStructure (L v)
  smooth_antilinear_conjComp_of_analyticAt : ∀ {Φ : ℂ × ℂ → ℂ × ℂ} {x : RealFourSpace}, AnalyticAt ℂ Φ (realFourSpaceToComplexPair x) →
    IsSmoothNear (realMapOfComplexPairMap (conjComplexPair ∘ Φ)) x ∧
    (∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ (realMapOfComplexPairMap (conjComplexPair ∘ Φ)) y (complexStructure v) = -complexStructure (fderiv ℝ (realMapOfComplexPairMap (conjComplexPair ∘ Φ)) y v)) ∧
    (fderiv ℝ (realMapOfComplexPairMap (conjComplexPair ∘ Φ)) x).det = ‖complexDerivDet Φ (realFourSpaceToComplexPair x)‖ ^ 2
  complexSecondDeriv_of_analyticAt : ∀ {h : ℂ × ℂ → ℂ} {x : RealFourSpace}, AnalyticAt ℂ h (realFourSpaceToComplexPair x) →
    IsSmoothNear (h ∘ realFourSpaceToComplexPair) x ∧ complexSecondDeriv (fun y => (h (realFourSpaceToComplexPair y)).re) x = 0 ∧ complexSecondDeriv (fun y => (h (realFourSpaceToComplexPair y)).im) x = 0 ∧
    (h (realFourSpaceToComplexPair x) ≠ 0 → IsSmoothNear (fun y => Real.log ‖h (realFourSpaceToComplexPair y)‖) x ∧ complexSecondDeriv (fun y => Real.log ‖h (realFourSpaceToComplexPair y)‖) x = 0) ∧
    ∀ v, ⟪complexSecondDeriv (fun y => ‖h (realFourSpaceToComplexPair y)‖ ^ 2) x v, v⟫ = 2 * ‖fderiv ℂ h (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair v)‖ ^ 2
  inner_complexSecondDeriv_log_sum_sq : ∀ {n : ℕ} {h : Fin n → ℂ × ℂ → ℂ} {x : RealFourSpace}, (∀ i, AnalyticAt ℂ (h i) (realFourSpaceToComplexPair x)) →
    (∃ i, h i (realFourSpaceToComplexPair x) ≠ 0) → IsSmoothNear (fun y => Real.log (∑ i, ‖h i (realFourSpaceToComplexPair y)‖ ^ 2)) x ∧
    ∀ v, ⟪complexSecondDeriv (fun y => Real.log (∑ i, ‖h i (realFourSpaceToComplexPair y)‖ ^ 2)) x v, v⟫ =
      (∑ i, ∑ j, ‖h i (realFourSpaceToComplexPair x) * fderiv ℂ (h j) (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair v) -
        h j (realFourSpaceToComplexPair x) * fderiv ℂ (h i) (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair v)‖ ^ 2) / (∑ i, ‖h i (realFourSpaceToComplexPair x)‖ ^ 2) ^ 2
  complexSecondDeriv_toric : ∀ {g : ℝ × ℝ → ℝ} {x : RealFourSpace}, IsSmoothNear g (x 0, x 2) → ∀ v w : RealFourSpace,
    ⟪complexSecondDeriv (fun y => g (y 0, y 2)) x v, w⟫ = (fderiv ℝ (fderiv ℝ g) (x 0, x 2) (v 0, v 2) (w 0, w 2) +
      fderiv ℝ (fderiv ℝ g) (x 0, x 2) (v 1, v 3) (w 1, w 3)) / 2
  inner_complexSecondDeriv_coord_eq_traceSecondDeriv : ∀ {g : ℂ → ℝ} {x : RealFourSpace}, (IsSmoothNear g (realFourSpaceToComplexPair x).1 → ∀ v, ⟪complexSecondDeriv (fun y => g (realFourSpaceToComplexPair y).1) x v, v⟫ =
      Laplacian.laplacian g (realFourSpaceToComplexPair x).1 / 2 * ‖(realFourSpaceToComplexPair v).1‖ ^ 2) ∧
    (IsSmoothNear g (realFourSpaceToComplexPair x).2 → ∀ v, ⟪complexSecondDeriv (fun y => g (realFourSpaceToComplexPair y).2) x v, v⟫ =
      Laplacian.laplacian g (realFourSpaceToComplexPair x).2 / 2 * ‖(realFourSpaceToComplexPair v).2‖ ^ 2)

structure FrameOfMetricCalculus : Prop where
  isInvertible_frameOfMetric : ∀ {θ H x}, (θ x).IsInvertible → H x ∈ posDefOperators → (frameOfMetric θ H x).IsInvertible ∧
    (∀ v w, ⟪(frameOfMetric θ H).coframe x v, (frameOfMetric θ H).coframe x w⟫ = ⟪H x (θ x v), θ x w⟫) ∧
    (frameOfMetric θ H).volumeDensity x = √(H x).det * |(θ x).det|
  frameOfMetric_isSmoothOn : ∀ {θ H U}, IsOpen U → ContDiffOn ℝ ∞ θ U → ContDiffOn ℝ ∞ H U →
    (∀ x ∈ U, (θ x).IsInvertible ∧ H x ∈ posDefOperators) → (frameOfMetric θ H).IsSmoothOn U
  contDiffOn_parametric : ∀ {θ H : ℝ → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {U : Set RealFourSpace}, IsOpen U →
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => θ z.1 z.2) (univ ×ˢ U) →
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => H z.1 z.2) (univ ×ˢ U) →
    (∀ s, ∀ x ∈ U, (θ s x).IsInvertible ∧ H s x ∈ posDefOperators) →
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => frameOfMetric (θ z.1) (H z.1) z.2) (univ ×ˢ U)
  potentialFrame_eq_frameOfMetric : ∀ u, potentialFrame u = frameOfMetric (fun _ => 1) (complexSecondDeriv u)
  pullbackFrame_frameOfMetric : ∀ θ H (φ : RealFourSpace → RealFourSpace) x, (fderiv ℝ φ x).IsInvertible → (θ (φ x)).IsInvertible →
    pullbackFrame (frameOfMetric θ H) φ x = frameOfMetric (fun y => θ (φ y) ∘L fderiv ℝ φ y) (H ∘ φ) x
  isOrientedOrthogonal_frameChangeDerivative : ∀ {θ H θ' H'} {φ : RealFourSpace → RealFourSpace} {x} (A : RealFourSpace →L[ℝ] RealFourSpace) (nj : Prop), (θ x).IsInvertible →
    (θ' (φ x)).IsInvertible → H x ∈ posDefOperators → H' (φ x) ∈ posDefOperators → θ' (φ x) ∘L fderiv ℝ φ x = A ∘L θ x →
    (∀ v w, ⟪H' (φ x) (A v), A w⟫ = ⟪H x v, w⟫) → 0 < A.det →
    (nj → NormalizesComplexStructure A ∧ H x ∈ posDefComplexLinearOperators ∧ H' (φ x) ∈ posDefComplexLinearOperators) → IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (frameOfMetric θ H) (frameOfMetric θ' H') φ x) nj
  frameChange_potentialFrame_of_pluriharmonic : ∀ {u u' r : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {x}, IsSmoothNear φ x → IsSmoothNear u' (φ x) → IsSmoothNear r x → complexSecondDeriv r x = 0 →
    (∀ᶠ y in 𝓝 x, NormalizesComplexStructure (fderiv ℝ φ y)) → (u =ᶠ[𝓝 x] fun y => u' (φ y) + r y) → complexSecondDeriv u x ∈ posDefOperators →
    complexSecondDeriv u' (φ x) ∈ posDefOperators → IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (potentialFrame u) (potentialFrame u') φ x) True ∧
    (potentialFrame u).volumeDensity x = (potentialFrame u').volumeDensity (φ x) * (fderiv ℝ φ x).det
  frameOfMetric_convex_comb : ∀ H ∈ posDefComplexLinearOperators, ∀ H' ∈ posDefComplexLinearOperators, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • H + t • H' ∈ posDefComplexLinearOperators

def ConnectionCoeffCoordinateFormula : Prop := ∀ (e : Frame) (U : Set RealFourSpace), e.IsSmoothOn U → ∀ x ∈ U, ∀ i j k,
  let g : RealFourSpace → RealFourSpace → RealFourSpace → ℝ := fun v w y => ⟪e.coframe y v, e.coframe y w⟫
  e.connectionCoeff i j k x = e.coframe x (fderiv ℝ (e.basisVector j) x (e.basisVector i x)) k +
    (fderiv ℝ (g (e.basisVector j x) (e.basisVector k x)) x (e.basisVector i x) + fderiv ℝ (g (e.basisVector i x) (e.basisVector k x)) x (e.basisVector j x) -
      fderiv ℝ (g (e.basisVector i x) (e.basisVector j x)) x (e.basisVector k x)) / 2

def PotentialFrameConnectionForm : Prop := ∀ (u : RealFourSpace → ℝ) (U : Set RealFourSpace), IsOpen U → ContDiffOn ℝ ∞ u U → (∀ x ∈ U, complexSecondDeriv u x ∈ posDefOperators) →
  (potentialFrame u).IsSmoothOn U ∧ ∀ x ∈ U, (potentialFrame u).connectionFormJKPart x = 0 ∧
    (potentialFrame u).connectionFormICoeff x + (potentialFrame u).scaledComplexGradient (1 / 4) (fun y => Real.log ((potentialFrame u).volumeDensity y)) x = 0

def PotentialFrameParallelComplexStructure : Prop := ∀ (u : RealFourSpace → ℝ) (x : RealFourSpace) (c : ℝ), IsSmoothNear u x → complexSecondDeriv u x ∈ posDefOperators →
  (potentialFrame u).IsApproxParallelComplexStructureAt (fun y => Real.log ((potentialFrame u).volumeDensity y) - u y + c) 0 x

def NearPotentialFrameBounds : Prop := ∀ {ι : Type} (k : ℕ) (S : ι → Set RealFourSpace) (w : ι → ℝ) (θ H : ι → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (c : ℝ),
  0 < c → HasUniformDerivBounds k S 1 θ → HasUniformDerivBounds k S 1 H → (∀ i, ∀ x ∈ S i, ∀ v, c * ‖v‖ ≤ ‖θ i x v‖) →
  (∀ i, ∀ x ∈ S i, H i x ∈ posDefOperators ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ⟪H i x v, v⟫) →
  HasUniformDerivBounds k S 1 (fun i => frameOfMetric (θ i) (H i)) ∧
  (∃ c' > 0, ∀ i, ∀ x ∈ S i, ∀ v, c' * ‖v‖ ≤ ‖frameOfMetric (θ i) (H i) x v‖) ∧
  (∃ C, 1 ≤ C ∧ ∀ i, FrameBoundedOn (frameOfMetric (θ i) (H i)) (S i) k C) ∧
  ∀ (u f : ι → RealFourSpace → ℝ) (a : ι → ℝ), 2 ≤ k → (∀ i, ∀ x ∈ S i, IsSmoothNear (u i) x) → HasUniformDerivBounds 2 S 1 (fun i => complexSecondDeriv (u i)) →
    (∀ i, ∀ x ∈ S i, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (u i) x v, v⟫) → HasUniformDerivBounds 2 S 1 f →
    HasUniformDerivBounds 2 S 1 (fun i y => u i y - a i) →
    HasUniformDerivBounds 2 S w (fun i y => θ i y - 1) → HasUniformDerivBounds 2 S w (fun i y => H i y - complexSecondDeriv (u i) y) →
    HasUniformDerivBounds 2 S w (fun i y => f i y - (Real.log ((potentialFrame (u i)).volumeDensity y) - u i y + a i)) →
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ S i, (frameOfMetric (θ i) (H i)).IsApproxParallelComplexStructureAt (f i) (C * w i) x

end MonopoleEquations
