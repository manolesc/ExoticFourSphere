import MonopoleEquations.BundlePairOrientation.OrientationSign
import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
open InnerProductScale

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' W₁ W₁' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁']
structure TransitionCocycle.IsBundleMorphism (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (L : 𝒜.LocalFamily (W →L[ℝ] W')) : Prop where
  isSmooth : 𝒜.IsSmooth L
  comp_transition_eq : ∀ a b, ∀ x ∈ 𝒜.overlap a b, L a x ∘L κ a b x = κ' a b x ∘L L b (𝒜.transition a b x)
def IsPointwiseMultiplication {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (Λ : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (L : 𝒜.LocalFamily (W →L[ℝ] W')) : Prop :=
  ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (Λ u).1 a x = L a x (u.1 a x)
def IsFirstOrderWithSymbol (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (γ : Fin 4 → W →L[ℝ] W')
    (P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) : Prop :=
  ∃ B : 𝒜.LocalFamily (W →L[ℝ] W'), 𝒜.IsSmooth B ∧
    ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (P u).1 a x = ∑ i, γ i ((G.frame a).directionalDeriv i (u.1 a) x) + B a x (u.1 a x)
def orthogonalSumMap (f : W →L[ℝ] W') (g : W₁ →L[ℝ] W₁') : OrthogonalSum W W₁ →L[ℝ] OrthogonalSum W' W₁' :=
  orthogonalSumProd (f ∘L orthogonalSumFst W W₁) (g ∘L orthogonalSumSnd W W₁)
end

structure BundlePairWithSymbol {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X) (W W' : Type)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] where
  sourceCocycle : TransitionCocycle 𝒜 W
  targetCocycle : TransitionCocycle 𝒜 W'
  symbol : Fin 4 → W →L[ℝ] W'
  adjointSymbol : Fin 4 → W' →L[ℝ] W

namespace BundlePairWithSymbol
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' W₁ W₁' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁'] (C : BundlePairWithSymbol 𝒜 W W')
structure IsAnticommutingSymbol (G : OrthonormalFrameMetric 𝒜) : Prop where
  isOrthogonalCocycle_source : C.sourceCocycle.IsOrthogonalCocycle
  isOrthogonalCocycle_target : C.targetCocycle.IsOrthogonalCocycle
  inner_symbol_eq_inner_adjointSymbol : ∀ i v w, ⟪C.symbol i v, w⟫ = ⟪v, C.adjointSymbol i w⟫
  adjointSymbol_comp_symbol_add_swap : ∀ i j v, C.adjointSymbol i (C.symbol j v) + C.adjointSymbol j (C.symbol i v) = if i = j then (2 : ℝ) • v else 0
  symbol_comp_adjointSymbol_add_swap : ∀ i j w, C.symbol i (C.adjointSymbol j w) + C.symbol j (C.adjointSymbol i w) = if i = j then (2 : ℝ) • w else 0
  isConstantBundleMap_principalSymbol : (C.sourceCocycle.cotangentTensor G).IsConstantBundleMap C.targetCocycle (principalSymbol C.symbol)
open Classical in
def index (G : OrthonormalFrameMetric 𝒜) : ℤ :=
  if h : ∃ P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections, IsFirstOrderWithSymbol G C.symbol P then algebraicIndex h.choose else 0
open Classical in
def orientationSignOfFamilies (G : OrthonormalFrameMetric 𝒜) (k : ℕ) (L : 𝒜.LocalFamily (W →L[ℝ] W)) (L' : 𝒜.LocalFamily (W' →L[ℝ] W')) : ℤ :=
  if ∀ (σ : InnerProductScale C.sourceCocycle.smoothSections) (σ' : InnerProductScale C.targetCocycle.smoothSections) (P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections)
    (a : C.sourceCocycle.smoothSections ≃ₗ[ℝ] C.sourceCocycle.smoothSections) (b : C.targetCocycle.smoothSections ≃ₗ[ℝ] C.targetCocycle.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → IsFirstOrderWithSymbol G C.symbol P →
    IsPointwiseMultiplication a.toLinearMap L → IsPointwiseMultiplication b.toLinearMap L' → orientationSign σ σ' k P a b = 1 then 1 else -1
def adjoint : BundlePairWithSymbol 𝒜 W' W := ⟨C.targetCocycle, C.sourceCocycle, C.adjointSymbol, C.symbol⟩
def orthogonalSum (C₁ : BundlePairWithSymbol 𝒜 W₁ W₁') : BundlePairWithSymbol 𝒜 (OrthogonalSum W W₁) (OrthogonalSum W' W₁') :=
  ⟨C.sourceCocycle.orthogonalSum C₁.sourceCocycle, C.targetCocycle.orthogonalSum C₁.targetCocycle, fun i => orthogonalSumMap (C.symbol i) (C₁.symbol i), fun i => orthogonalSumMap (C.adjointSymbol i) (C₁.adjointSymbol i)⟩
structure IsIso (C₁ : BundlePairWithSymbol 𝒜 W₁ W₁') (L : 𝒜.LocalFamily (W →L[ℝ] W₁)) (L' : 𝒜.LocalFamily (W' →L[ℝ] W₁')) : Prop where
  isBundleMap_source : C.sourceCocycle.IsBundleMorphism C₁.sourceCocycle L
  isBundleMap_target : C.targetCocycle.IsBundleMorphism C₁.targetCocycle L'
  isInvertible_apply : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (L a x).IsInvertible ∧ (L' a x).IsInvertible
  comp_symbol_eq_symbol_comp : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i, L' a x ∘L C.symbol i = C₁.symbol i ∘L L a x
structure IsLocalComplexStructure (Ω : Set X) (π : W →L[ℝ] W) (π' : W' →L[ℝ] W') (J : 𝒜.LocalFamily (W →L[ℝ] W))
    (J' : 𝒜.LocalFamily (W' →L[ℝ] W')) : Prop where
  isOpen : IsOpen Ω
  idempotent : π * π = π ∧ π' * π' = π'
  isConstantBundleMap_projection : C.sourceCocycle.IsConstantBundleMap C.sourceCocycle π ∧ C.targetCocycle.IsConstantBundleMap C.targetCocycle π'
  projection_comp_symbol_eq_symbol_comp : ∀ i, π' ∘L C.symbol i = C.symbol i ∘L π
  contDiffOn : ∀ a, ContDiffOn ℝ ∞ (J a) (𝒜.chartTargetOver Ω a) ∧ ContDiffOn ℝ ∞ (J' a) (𝒜.chartTargetOver Ω a)
  mul_cocycle_eq_cocycle_mul : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a, J a x * C.sourceCocycle a b x = C.sourceCocycle a b x * J b (𝒜.transition a b x) ∧
    J' a x * C.targetCocycle a b x = C.targetCocycle a b x * J' b (𝒜.transition a b x)
  sq_eq_neg_projection : ∀ a, ∀ x ∈ 𝒜.chartTargetOver Ω a, J a x * J a x = -π ∧ J a x * π = J a x ∧ π * J a x = J a x ∧
    J' a x * J' a x = -π' ∧ J' a x * π' = J' a x ∧ π' * J' a x = J' a x
  comp_symbol_eq_symbol_comp : ∀ a, ∀ x ∈ 𝒜.chartTargetOver Ω a, ∀ i, J' a x ∘L C.symbol i = C.symbol i ∘L J a x
end BundlePairWithSymbol

def BundleMapsActOnSections : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (L : 𝒜.LocalFamily (W →L[ℝ] W')),
  κ.IsOrthogonalCocycle → κ'.IsOrthogonalCocycle → κ.IsBundleMorphism κ' L → (∃ Λ : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, IsPointwiseMultiplication Λ L) ∧
  (∀ Λ Λ' : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, IsPointwiseMultiplication Λ L → IsPointwiseMultiplication Λ' L → Λ = Λ') ∧
  (∀ (Λ : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) σ σ', IsPointwiseMultiplication Λ L → IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → IsOrderZero σ σ' Λ) ∧
  ((∀ a, ∀ x ∈ 𝒜.chartTarget a, (L a x).IsInvertible) → κ'.IsBundleMorphism κ (fun a x => (L a x).inverse) ∧
    ∃ s : κ.smoothSections ≃ₗ[ℝ] κ'.smoothSections, IsPointwiseMultiplication s.toLinearMap L ∧ IsPointwiseMultiplication s.symm.toLinearMap fun a x => (L a x).inverse)
def MetricConnectionsExist : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ κ : TransitionCocycle 𝒜 W, κ.IsOrthogonalCocycle → ∃ Γ, κ.IsMetricConnection G Γ
def OperatorsWithSymbolExist : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (C : BundlePairWithSymbol 𝒜 W W'), BundlePairWithSymbol.IsAnticommutingSymbol C G →
  (∃ P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections, IsFirstOrderWithSymbol G C.symbol P) ∧ C.adjoint.IsAnticommutingSymbol G ∧
  ∀ P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections, IsFirstOrderWithSymbol G C.symbol P → ∃ Ps : C.targetCocycle.smoothSections →ₗ[ℝ] C.sourceCocycle.smoothSections, IsFirstOrderWithSymbol G C.adjointSymbol (-Ps) ∧
    ∀ u v, G.integral (fun a x => ⟪(P u).1 a x, v.1 a x⟫) = G.integral fun a x => ⟪u.1 a x, (Ps v).1 a x⟫
def OperatorsWithSymbolElliptic : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (C : BundlePairWithSymbol 𝒜 W W'), BundlePairWithSymbol.IsAnticommutingSymbol C G →
  C.adjoint.index G = -C.index G ∧
  ∀ P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections, IsFirstOrderWithSymbol G C.symbol P → algebraicIndex P = C.index G ∧
    (∀ σ σ', IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → IsEllipticOrderOne σ σ' P) ∧
    ∀ Ps : C.targetCocycle.smoothSections →ₗ[ℝ] C.sourceCocycle.smoothSections,
      (∀ u v, G.integral (fun a x => ⟪(P u).1 a x, v.1 a x⟫) = G.integral fun a x => ⟪u.1 a x, (Ps v).1 a x⟫) →
      FiniteDimensional ℝ (LinearMap.ker P) ∧ FiniteDimensional ℝ (LinearMap.ker Ps) ∧
      C.index G = (Module.finrank ℝ (LinearMap.ker P) : ℤ) - Module.finrank ℝ (LinearMap.ker Ps)
def IsoIntertwinesModOrderZero : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (C : BundlePairWithSymbol 𝒜 W W'), BundlePairWithSymbol.IsAnticommutingSymbol C G →
  ∀ (W₁ : Type) [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁],
  ∀ (W₁' : Type) [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁'] [FiniteDimensional ℝ W₁'],
  ∀ (C₁ : BundlePairWithSymbol 𝒜 W₁ W₁'), BundlePairWithSymbol.IsAnticommutingSymbol C₁ G →
  ∀ L L', C.IsIso C₁ L L' →
  ∀ (P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections) (P₁ : C₁.sourceCocycle.smoothSections →ₗ[ℝ] C₁.targetCocycle.smoothSections) (s : C.sourceCocycle.smoothSections →ₗ[ℝ] C₁.sourceCocycle.smoothSections)
    (r : C.targetCocycle.smoothSections →ₗ[ℝ] C₁.targetCocycle.smoothSections), IsFirstOrderWithSymbol G C.symbol P → IsFirstOrderWithSymbol G C₁.symbol P₁ → IsPointwiseMultiplication s L → IsPointwiseMultiplication r L' →
    IsZerothOrderDiffOp (r ∘ₗ P - P₁ ∘ₗ s)
def OrientationSignWellDefined : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (C : BundlePairWithSymbol 𝒜 W W'), BundlePairWithSymbol.IsAnticommutingSymbol C G →
  ∀ L L' (k : ℕ), C.IsIso C L L' →
  ∀ (σ : InnerProductScale C.sourceCocycle.smoothSections) (σ' : InnerProductScale C.targetCocycle.smoothSections) (P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' →
    IsFirstOrderWithSymbol G C.symbol P →
    (∀ a b, IsPointwiseMultiplication a.toLinearMap L → IsPointwiseMultiplication b.toLinearMap L' →
      PreservesModOrderZero σ σ' P a b ∧ orientationSign σ σ' k P a b = C.orientationSignOfFamilies G k L L') ∧
    ∀ (α : σ.CompletedLevel (k + 1) ≃L[ℝ] σ.CompletedLevel (k + 1)) (β : σ'.CompletedLevel k ≃L[ℝ] σ'.CompletedLevel k),
      (∀ u v : C.sourceCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, v.1 a x = L a x (u.1 a x)) → α (σ.toCompletedLevel _ u) = σ.toCompletedLevel _ v) →
      (∀ u v : C.targetCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, v.1 a x = L' a x (u.1 a x)) → β (σ'.toCompletedLevel _ u) = σ'.toCompletedLevel _ v) →
      IsFiniteRankLimit (conjugate α β (σ.continuousExtension σ' (k + 1) k P) - σ.continuousExtension σ' (k + 1) k P) ∧
      orientationActionSign (σ.continuousExtension σ' (k + 1) k P) α β = C.orientationSignOfFamilies G k L L'
def OrientationSignHomomorphism : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (C : BundlePairWithSymbol 𝒜 W W'), BundlePairWithSymbol.IsAnticommutingSymbol C G →
  ∀ k : ℕ,
  (C.IsIso C (fun _ _ => 1) (fun _ _ => 1) ∧ C.orientationSignOfFamilies G k (fun _ _ => 1) (fun _ _ => 1) = 1) ∧
  (C.IsIso C (fun _ _ => -1) (fun _ _ => -1) ∧
    C.orientationSignOfFamilies G k (fun _ _ => -1) (fun _ _ => -1) = if Even (C.index G) then 1 else -1) ∧
  ∀ L L', C.IsIso C L L' → (C.orientationSignOfFamilies G k L L' = 1 ∨ C.orientationSignOfFamilies G k L L' = -1) ∧
    (∀ L₁ L₁', 𝒜.EqOnTargets L₁ L → 𝒜.EqOnTargets L₁' L' → C.IsIso C L₁ L₁' ∧ C.orientationSignOfFamilies G k L₁ L₁' = C.orientationSignOfFamilies G k L L') ∧
    ∀ L₁ L₁', C.IsIso C L₁ L₁' → C.IsIso C (fun a x => L a x * L₁ a x) (fun a x => L' a x * L₁' a x) ∧
      C.orientationSignOfFamilies G k (fun a x => L a x * L₁ a x) (fun a x => L' a x * L₁' a x) =
        C.orientationSignOfFamilies G k L L' * C.orientationSignOfFamilies G k L₁ L₁'
def IndexSignIsoInvariant : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (C : BundlePairWithSymbol 𝒜 W W'), BundlePairWithSymbol.IsAnticommutingSymbol C G →
  ∀ (W₁ : Type) [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁],
  ∀ (W₁' : Type) [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁'] [FiniteDimensional ℝ W₁'],
  ∀ (C₁ : BundlePairWithSymbol 𝒜 W₁ W₁'), BundlePairWithSymbol.IsAnticommutingSymbol C₁ G →
  ∀ s r, C.IsIso C₁ s r → C₁.index G = C.index G ∧
  C₁.IsIso C (fun a x => (s a x).inverse) (fun a x => (r a x).inverse) ∧
  ∀ L L' L₁ L₁' (k : ℕ), C.IsIso C L L' → (∀ a, ∀ x ∈ 𝒜.chartTarget a, L₁ a x ∘L s a x = s a x ∘L L a x ∧
    L₁' a x ∘L r a x = r a x ∘L L' a x) → C₁.IsIso C₁ L₁ L₁' ∧ C₁.orientationSignOfFamilies G k L₁ L₁' = C.orientationSignOfFamilies G k L L'
def IndexSignAdditive : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (C : BundlePairWithSymbol 𝒜 W W'), BundlePairWithSymbol.IsAnticommutingSymbol C G →
  ∀ (W₁ : Type) [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁],
  ∀ (W₁' : Type) [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁'] [FiniteDimensional ℝ W₁'],
  ∀ (C₁ : BundlePairWithSymbol 𝒜 W₁ W₁'), BundlePairWithSymbol.IsAnticommutingSymbol C₁ G →
  (C.orthogonalSum C₁).IsAnticommutingSymbol G ∧
  (C.orthogonalSum C₁).index G = C.index G + C₁.index G ∧
  ∀ L L' L₁ L₁' (k : ℕ), C.IsIso C L L' → C₁.IsIso C₁ L₁ L₁' →
    (C.orthogonalSum C₁).IsIso (C.orthogonalSum C₁) (fun a x => orthogonalSumMap (L a x) (L₁ a x)) (fun a x => orthogonalSumMap (L' a x) (L₁' a x)) ∧
    (C.orthogonalSum C₁).orientationSignOfFamilies G k (fun a x => orthogonalSumMap (L a x) (L₁ a x)) (fun a x => orthogonalSumMap (L' a x) (L₁' a x)) =
      C.orientationSignOfFamilies G k L L' * C₁.orientationSignOfFamilies G k L₁ L₁'
def ComplexStructureIndexEvenSignOne : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (C : BundlePairWithSymbol 𝒜 W W'), BundlePairWithSymbol.IsAnticommutingSymbol C G →
  ∀ J J', C.IsIso C J J' →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, J a x * J a x = -1 ∧ J' a x * J' a x = -1) → Even (C.index G) ∧
  ∀ L L' (k : ℕ), C.IsIso C L L' →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, L a x * J a x = J a x * L a x ∧ L' a x * J' a x = J' a x * L' a x) →
    C.orientationSignOfFamilies G k L L' = 1
def LocalComplexStructureSignOne : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (C : BundlePairWithSymbol 𝒜 W W'), BundlePairWithSymbol.IsAnticommutingSymbol C G →
  ∀ (Ω K : Set X) π π' J J' L L' (k : ℕ), C.IsLocalComplexStructure Ω π π' J J' →
  C.IsIso C L L' → IsClosed K → K ⊆ Ω →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, L a x * (1 - π) = 1 - π ∧ L a x * π = π * L a x ∧
    L' a x * (1 - π') = 1 - π' ∧ L' a x * π' = π' * L' a x ∧
    ((𝒜.chart a).symm x ∉ K → L a x = 1 ∧ L' a x = 1)) →
  (∀ a, ∀ x ∈ 𝒜.chartTargetOver Ω a, L a x * J a x = J a x * L a x ∧ L' a x * J' a x = J' a x * L' a x) →
  C.orientationSignOfFamilies G k L L' = 1
end MonopoleEquations
