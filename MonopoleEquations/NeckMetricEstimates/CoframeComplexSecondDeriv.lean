import MonopoleEquations.NeckMetricEstimates.OrientationReversingLoop
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations

def coframeDeriv (θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (u : RealFourSpace → ℝ) (x : RealFourSpace) : RealFourSpace →L[ℝ] ℝ := fderiv ℝ u x ∘L (θ x).inverse
def coframeSecondDeriv (θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (u : RealFourSpace → ℝ) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  fderiv ℝ (fun y => (InnerProductSpace.toDual ℝ RealFourSpace).symm (coframeDeriv θ u y)) x ∘L (θ x).inverse
def coframeComplexSecondDeriv (θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (u : RealFourSpace → ℝ) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  (1 / 2 : ℝ) • (coframeSecondDeriv θ u x - complexStructureCLM ∘L coframeSecondDeriv θ u x ∘L complexStructureCLM)
def IsCoordinatePrimitive (θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (Φ : RealFourSpace → RealFourSpace) (x : RealFourSpace) : Prop :=
  IsSmoothNear Φ x ∧ (∀ᶠ y in 𝓝 x, θ y = fderiv ℝ Φ y) ∧ (θ x).IsInvertible
def halfLogDetSub (H : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (u : RealFourSpace → ℝ) (x : RealFourSpace) : ℝ := Real.log (H x).det / 2 - u x

structure CoframeComplexSecondDerivCalculus : Prop where
  exists_eventuallyEq_comp : ∀ {θ Φ x} {u : RealFourSpace → ℝ}, IsCoordinatePrimitive θ Φ x → IsSmoothNear u x → ∃ ut : RealFourSpace → ℝ, IsSmoothNear ut (Φ x) ∧ u =ᶠ[𝓝 x] ut ∘ Φ
  eq_complexSecondDeriv_of_eventuallyEq_comp : ∀ {θ Φ x} {u ut : RealFourSpace → ℝ}, IsCoordinatePrimitive θ Φ x → IsSmoothNear ut (Φ x) → u =ᶠ[𝓝 x] ut ∘ Φ →
    (∀ᶠ y in 𝓝 x, coframeComplexSecondDeriv θ u y = complexSecondDeriv ut (Φ y) ∧ coframeDeriv θ u y = fderiv ℝ ut (Φ y)) ∧ ∀ᶠ y in 𝓝 x, IsCoordinatePrimitive θ Φ y
  coframeComplexSecondDeriv_one : ∀ u, coframeComplexSecondDeriv (fun _ => 1) u = complexSecondDeriv u
  eventuallyEq_of_eventuallyEq : ∀ {θ θ' u u' x}, θ =ᶠ[𝓝 x] θ' → u =ᶠ[𝓝 x] u' → coframeComplexSecondDeriv θ u =ᶠ[𝓝 x] coframeComplexSecondDeriv θ' u'
  selfAdjoint_and_comm_complexStructure : ∀ {θ Φ x u}, IsCoordinatePrimitive θ Φ x → IsSmoothNear u x →
    (∀ v w, ⟪coframeComplexSecondDeriv θ u x v, w⟫ = ⟪v, coframeComplexSecondDeriv θ u x w⟫) ∧ ∀ v, coframeComplexSecondDeriv θ u x (complexStructure v) = complexStructure (coframeComplexSecondDeriv θ u x v)
  map_add : ∀ {θ Φ x u u'}, IsCoordinatePrimitive θ Φ x → IsSmoothNear u x → IsSmoothNear u' x →
    coframeComplexSecondDeriv θ (fun y => u y + u' y) x = coframeComplexSecondDeriv θ u x + coframeComplexSecondDeriv θ u' x
  comp_binary_eq : ∀ {θ Φ x a b} {P : ℝ × ℝ → ℝ}, IsCoordinatePrimitive θ Φ x → IsSmoothNear a x → IsSmoothNear b x → IsSmoothNear P (a x, b x) →
    coframeComplexSecondDeriv θ (fun y => P (a y, b y)) x =
      fderiv ℝ P (a x, b x) (1, 0) • coframeComplexSecondDeriv θ a x + fderiv ℝ P (a x, b x) (0, 1) • coframeComplexSecondDeriv θ b x +
      fderiv ℝ (fderiv ℝ P) (a x, b x) (1, 0) (1, 0) • complexSymmProduct (coframeDeriv θ a x) (coframeDeriv θ a x) +
      (2 * fderiv ℝ (fderiv ℝ P) (a x, b x) (1, 0) (0, 1)) • complexSymmProduct (coframeDeriv θ a x) (coframeDeriv θ b x) +
      fderiv ℝ (fderiv ℝ P) (a x, b x) (0, 1) (0, 1) • complexSymmProduct (coframeDeriv θ b x) (coframeDeriv θ b x)
  pullback_comp_eq : ∀ {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {u : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {x}, IsSmoothNear φ x → (fderiv ℝ φ x).IsInvertible →
    IsSmoothNear θ (φ x) → (θ (φ x)).IsInvertible → IsSmoothNear u (φ x) →
    coframeComplexSecondDeriv (fun y => θ (φ y) ∘L fderiv ℝ φ y) (u ∘ φ) x = coframeComplexSecondDeriv θ u (φ x) ∧
    coframeDeriv (fun y => θ (φ y) ∘L fderiv ℝ φ y) (u ∘ φ) x = coframeDeriv θ u (φ x)
  holomorphic_coord_change : ∀ {θ Φ θ' Φ'} {u u' r : RealFourSpace → ℝ} {φ T : RealFourSpace → RealFourSpace} {x}, IsCoordinatePrimitive θ Φ x → IsCoordinatePrimitive θ' Φ' (φ x) → IsSmoothNear φ x →
    IsSmoothNear u' (φ x) → IsSmoothNear T (Φ x) → (∀ᶠ y in 𝓝 (Φ x), NormalizesComplexStructure (fderiv ℝ T y)) → (fderiv ℝ T (Φ x)).IsInvertible →
    (∀ᶠ y in 𝓝 x, Φ' (φ y) = T (Φ y)) → IsSmoothNear r (Φ x) → complexSecondDeriv r (Φ x) = 0 →
    (∀ᶠ y in 𝓝 x, u y = u' (φ y) + r (Φ y)) →
    θ' (φ x) ∘L fderiv ℝ φ x = fderiv ℝ T (Φ x) ∘L θ x ∧ 0 < (fderiv ℝ T (Φ x)).det ∧
    (∀ v w, ⟪coframeComplexSecondDeriv θ' u' (φ x) (fderiv ℝ T (Φ x) v), fderiv ℝ T (Φ x) w⟫ = ⟪coframeComplexSecondDeriv θ u x v, w⟫) ∧
    (coframeComplexSecondDeriv θ u x).det = (coframeComplexSecondDeriv θ' u' (φ x)).det * (fderiv ℝ T (Φ x)).det ^ 2
  isSmoothNear_parametric : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : E × RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    {u : E × RealFourSpace → ℝ} {p : E × RealFourSpace}, IsSmoothNear θ p → IsSmoothNear u p → (θ p).IsInvertible →
    IsSmoothNear (fun z : E × RealFourSpace => coframeComplexSecondDeriv (fun y => θ (z.1, y)) (fun y => u (z.1, y)) z.2) p ∧
    IsSmoothNear (fun z : E × RealFourSpace => coframeDeriv (fun y => θ (z.1, y)) (fun y => u (z.1, y)) z.2) p
  hasUniformDerivBounds : ∀ {ι : Type} (k : ℕ) (S : ι → Set (ℝ × RealFourSpace)) (w : ι → ℝ) (θ : ι → ℝ × RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace))
    (u : ι → ℝ × RealFourSpace → ℝ) (c : ℝ), 0 < c → HasUniformDerivBounds (k + 1) S 1 θ → (∀ i, ∀ p ∈ S i, ∀ v, c * ‖v‖ ≤ ‖θ i p v‖) →
    HasUniformDerivBounds (k + 2) S w u →
    HasUniformDerivBounds k S w (fun i z => coframeComplexSecondDeriv (fun y => θ i (z.1, y)) (fun y => u i (z.1, y)) z.2) ∧
    HasUniformDerivBounds k S w fun i z => coframeDeriv (fun y => θ i (z.1, y)) (fun y => u i (z.1, y)) z.2
  isApproxParallelComplexStructureAt_frameOfMetric : ∀ {θ Φ x u} (c : ℝ), IsCoordinatePrimitive θ Φ x → IsSmoothNear u x → coframeComplexSecondDeriv θ u x ∈ posDefOperators →
    (frameOfMetric θ (coframeComplexSecondDeriv θ u)).IsApproxParallelComplexStructureAt (fun y => halfLogDetSub (coframeComplexSecondDeriv θ u) u y + c) 0 x
  log_volumeDensity_potentialFrame_sub : ∀ u x, complexSecondDeriv u x ∈ posDefOperators → Real.log ((potentialFrame u).volumeDensity x) - u x = halfLogDetSub (complexSecondDeriv u) u x

structure ComplexSymmProductProperties : Prop where
  selfAdjoint_comm_symm : ∀ α β, (∀ v w, ⟪complexSymmProduct α β v, w⟫ = ⟪v, complexSymmProduct α β w⟫) ∧ (∀ v, complexSymmProduct α β (complexStructure v) = complexStructure (complexSymmProduct α β v)) ∧
    complexSymmProduct α β = complexSymmProduct β α
  inner_self_eq_sq_add_sq : ∀ α v, ⟪complexSymmProduct α α v, v⟫ = (α v ^ 2 + α (complexStructure v) ^ 2) / 2
  sq_inner_le_mul_inner_self : ∀ α β v, ⟪complexSymmProduct α β v, v⟫ ^ 2 ≤ ⟪complexSymmProduct α α v, v⟫ * ⟪complexSymmProduct β β v, v⟫
  inner_self_eq_norm_sq_of_re : ∀ (l : RealFourSpace →L[ℝ] ℂ) (α : RealFourSpace →L[ℝ] ℝ), (∀ v, α v = (l v).re) →
    ((∀ v, l (complexStructure v) = Complex.I * l v) ∨ ∀ v, l (complexStructure v) = -(Complex.I * l v)) →
    ∀ v, ⟪complexSymmProduct α α v, v⟫ = ‖l v‖ ^ 2 / 2
  inner_map_eq_comp : ∀ (α β : RealFourSpace →L[ℝ] ℝ) (A : RealFourSpace →L[ℝ] RealFourSpace), NormalizesComplexStructure A → ∀ v w,
    ⟪complexSymmProduct α β (A v), A w⟫ = ⟪complexSymmProduct (α ∘L A) (β ∘L A) v, w⟫
  quadratic_form_le : ∀ (α β : RealFourSpace →L[ℝ] ℝ) (p q r p' r' : ℝ), (∀ s t : ℝ, p' * s ^ 2 + r' * t ^ 2 ≤ p * s ^ 2 + 2 * q * s * t + r * t ^ 2) →
    ∀ v, p' * ⟪complexSymmProduct α α v, v⟫ + r' * ⟪complexSymmProduct β β v, v⟫ ≤ ⟪(p • complexSymmProduct α α + (2 * q) • complexSymmProduct α β + r • complexSymmProduct β β) v, v⟫

end MonopoleEquations
