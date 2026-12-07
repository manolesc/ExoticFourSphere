import MonopoleEquations.ConnectionsAndCurvature.FiniteAtlasOrthonormalFrame
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

def TransitionCocycle.smoothSections (κ : TransitionCocycle 𝒜 W) : Submodule ℝ (𝒜.LocalFamily W) where
  carrier := {u | κ.IsSmoothSection u ∧ ∀ a x, x ∉ 𝒜.chartTarget a → u a x = 0}
  add_mem' := fun {u v} hu hv => ⟨⟨fun a => (hu.1.1 a).add (hv.1.1 a), fun a b x hx => by
    simp only [Pi.add_apply, map_add, ← hu.1.2 a b x hx, ← hv.1.2 a b x hx]⟩, fun a x hx => by
    simp [hu.2 a x hx, hv.2 a x hx]⟩
  zero_mem' := ⟨⟨fun _ => contDiffOn_const, fun a b x _ => by simp⟩, fun _ _ _ => rfl⟩
  smul_mem' := fun c u hu => ⟨⟨fun a => (hu.1.1 a).const_smul c, fun a b x hx => by
    simp only [Pi.smul_apply, map_smul, ← hu.1.2 a b x hx]⟩, fun a x hx => by simp [hu.2 a x hx]⟩

structure CompactShrinking (𝒜 : FiniteAtlas X) where
  compactPiece : Fin 𝒜.numCharts → Set RealFourSpace
  isCompact : ∀ a, IsCompact (compactPiece a)
  subset_chartTarget : ∀ a, compactPiece a ⊆ 𝒜.chartTarget a
  exists_mem_interior : ∀ p, ∃ a, p ∈ (𝒜.chart a).source ∧ 𝒜.chart a p ∈ interior (compactPiece a)

def CompactShrinking.jetNormSq (K : CompactShrinking 𝒜) (k : ℕ) (u : 𝒜.LocalFamily W) : ℝ := ∑ a, integralJetNormSq (K.compactPiece a) k (u a)

def IsEquivalentToCoordinateNorm {κ : TransitionCocycle 𝒜 W} (σ : InnerProductScale κ.smoothSections) : Prop := ∀ (K : CompactShrinking 𝒜) (k : ℕ), ∃ C, 0 < C ∧
  ∀ u : κ.smoothSections, σ.innerForm k u u ≤ C * K.jetNormSq k u.1 ∧ K.jetNormSq k u.1 ≤ C * σ.innerForm k u u

def ZerothInnerEqIntegral [MeasurableSpace X] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (σ : InnerProductScale κ.smoothSections) : Prop :=
  ∀ u v : κ.smoothSections, σ.innerForm 0 u v = G.integral fun a x => ⟪u.1 a x, v.1 a x⟫

def IsCovariantDerivInnerProductScale [MeasurableSpace X] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (Γ : Fin 𝒜.numCharts → Connection W) (σ : InnerProductScale κ.smoothSections) : Prop :=
  ∀ k (u v : κ.smoothSections), σ.innerForm k u v = ∑ j ∈ Finset.range (k + 1),
    G.integral fun a x => ⟪iteratedCovariantDerivTensor (G.frame a) (Γ a) j (u.1 a) x, iteratedCovariantDerivTensor (G.frame a) (Γ a) j (v.1 a) x⟫

def IsFirstOrderRepresentedBy {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections)
    (A : 𝒜.LocalFamily ((RealFourSpace →L[ℝ] W) →L[ℝ] W')) (B : 𝒜.LocalFamily (W →L[ℝ] W')) : Prop :=
  ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (P u).1 a x = firstOrderOp (A a) (B a) (u.1 a) x

def IsFirstOrderDiffOp {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) : Prop :=
  ∃ A B, 𝒜.IsSmooth A ∧ 𝒜.IsSmooth B ∧ IsFirstOrderRepresentedBy P A B

def IsZerothOrderDiffOp {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) : Prop :=
  ∃ B : 𝒜.LocalFamily (W →L[ℝ] W'), 𝒜.IsSmooth B ∧ ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (P u).1 a x = B a x (u.1 a x)

def IsPointwiseBilinearRepresentedBy {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''} (Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections)
    (B : 𝒜.LocalFamily (W →L[ℝ] W' →L[ℝ] W'')) : Prop :=
  ∀ u v a, ∀ x ∈ 𝒜.chartTarget a, (Q u v).1 a x = B a x (u.1 a x) (v.1 a x)

def IsPointwiseBilinear {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''} (Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) : Prop :=
  ∃ B, 𝒜.IsSmooth B ∧ IsPointwiseBilinearRepresentedBy Q B

def IsAnticommutingSymbolOp (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) : Prop :=
  ∃ (γ : Fin 4 → W →L[ℝ] W') (B : 𝒜.LocalFamily (W →L[ℝ] W')), 𝒜.IsSmooth B ∧
    (∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0) ∧
    ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (P u).1 a x = ∑ i, γ i ((G.frame a).directionalDeriv i (u.1 a) x) + B a x (u.1 a x)

open Classical in
def TransitionCocycle.extendByZero (κ : TransitionCocycle 𝒜 W) (a : Fin 𝒜.numCharts) (f : RealFourSpace → W) : 𝒜.LocalFamily W := fun b x =>
  if x ∈ 𝒜.overlap b a then κ b a x (f (𝒜.transition b a x)) else 0

structure IsSquarePartitionOfUnity (𝒜 : FiniteAtlas X) (χ : 𝒜.LocalFamily ℝ) : Prop where
  contDiff : ∀ a, ContDiff ℝ ∞ (χ a)
  hasCompactSupport : ∀ a, HasCompactSupport (χ a)
  tsupport_subset : ∀ a, tsupport (χ a) ⊆ 𝒜.chartTarget a
  sum_sq_eq_one : ∀ b, ∀ x ∈ 𝒜.chartTarget b, ∑ a, ((TransitionCocycle.trivial 𝒜 ℝ).extendByZero a (χ a) b x) ^ 2 = 1
end

def AtlasShrinkingExists : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  (∃ χ, IsSquarePartitionOfUnity 𝒜 χ) ∧ Nonempty (CompactShrinking 𝒜) ∧
  (∀ K : CompactShrinking 𝒜, ∃ K' : CompactShrinking 𝒜, ∀ a, CompactNesting (K.compactPiece a) (K'.compactPiece a) (𝒜.chartTarget a)) ∧
  (∀ a b, IsOpen (𝒜.overlap a b) ∧ ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b) ∧ Set.MapsTo (𝒜.transition a b) (𝒜.overlap a b) (𝒜.overlap b a) ∧
    ∀ x ∈ 𝒜.overlap a b, 𝒜.transition b a (𝒜.transition a b x) = x)

def ChartJetNormBound : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W), TransitionCocycle.IsOrthogonalCocycle κ →
  ∀ (K : CompactShrinking 𝒜) (a : Fin 𝒜.numCharts) (L : Set RealFourSpace) (k : ℕ), IsCompact L →
  L ⊆ 𝒜.chartTarget a → ∃ C, ∀ u : κ.smoothSections, integralJetNormSq L k (u.1 a) ≤ C * K.jetNormSq k u.1 ∧
    ∀ x ∈ L, jetNormSq k (u.1 a) x ≤ C * K.jetNormSq (k + 4) u.1

def ExtensionByZeroProperties : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W), TransitionCocycle.IsOrthogonalCocycle κ →
  ∀ (a : Fin 𝒜.numCharts) (L : Set RealFourSpace), IsCompact L → L ⊆ 𝒜.chartTarget a →
  (∀ f : RealFourSpace → W, ContDiff ℝ ∞ f → tsupport f ⊆ L → κ.extendByZero a f ∈ κ.smoothSections ∧
    ∀ x ∈ 𝒜.chartTarget a, κ.extendByZero a f a x = f x) ∧
  (∀ (K : CompactShrinking 𝒜) (k : ℕ), ∃ C, ∀ f : RealFourSpace → W, ContDiff ℝ ∞ f → tsupport f ⊆ L →
    K.jetNormSq k (κ.extendByZero a f) ≤ C * integralJetNormSq L k f) ∧
  (∀ (χ : 𝒜.LocalFamily ℝ), IsSquarePartitionOfUnity 𝒜 χ → ∀ u : κ.smoothSections,
    ∑ b, κ.extendByZero b (fun x => (χ b x) ^ 2 • u.1 b x) = u.1)

def IntegralOfCompatibleFamily : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ G : OrthonormalFrameMetric 𝒜, IsFiniteMeasure G.frameVolumeMeasure ∧
  (∀ f : 𝒜.LocalFamily ℝ, 𝒜.IsCompatible f → (∀ a, ContinuousOn (f a) (𝒜.chartTarget a)) → Continuous (𝒜.globalize f) ∧
    Integrable (𝒜.globalize f) G.frameVolumeMeasure ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, 𝒜.globalize f ((𝒜.chart a).symm x) = f a x) ∧
  (∀ (f : 𝒜.LocalFamily ℝ) (a : Fin 𝒜.numCharts) (L : Set RealFourSpace), 𝒜.IsCompatible f → (∀ a, ContinuousOn (f a) (𝒜.chartTarget a)) →
    IsCompact L → L ⊆ 𝒜.chartTarget a → (∀ p, 𝒜.globalize f p ≠ 0 → p ∈ (𝒜.chart a).source ∧ 𝒜.chart a p ∈ L) →
    G.integral f = ∫ x in L, f a x * (G.frame a).volumeDensity x) ∧
  (∀ K : CompactShrinking 𝒜, ∃ C, 0 < C ∧ ∀ f : 𝒜.LocalFamily ℝ, 𝒜.IsCompatible f → (∀ a, ContinuousOn (f a) (𝒜.chartTarget a)) →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ f a x) →
    G.integral f ≤ C * ∑ a, ∫ x in K.compactPiece a, f a x ∧ ∑ a, ∫ x in K.compactPiece a, f a x ≤ C * G.integral f)

def InnerCovariantDerivIsCompatible : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W), TransitionCocycle.IsOrthogonalCocycle κ →
  ∀ (G : OrthonormalFrameMetric 𝒜) (Γ : Fin 𝒜.numCharts → Connection W), κ.IsMetricConnection G Γ →
  ∀ (j : ℕ) (u v : 𝒜.LocalFamily W), κ.IsSmoothSection u → κ.IsSmoothSection v →
  𝒜.IsCompatible fun a x => ⟪iteratedCovariantDerivTensor (G.frame a) (Γ a) j (u a) x, iteratedCovariantDerivTensor (G.frame a) (Γ a) j (v a) x⟫

def ExistsCoordinateScale : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W), TransitionCocycle.IsOrthogonalCocycle κ →
  (∀ G : OrthonormalFrameMetric 𝒜, ∃ σ : InnerProductScale κ.smoothSections, IsEquivalentToCoordinateNorm σ ∧ ZerothInnerEqIntegral G σ) ∧
  ∀ σ τ : InnerProductScale κ.smoothSections, IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm τ → σ.IsEquivalent τ

def CoordinateScaleCompactInjective : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W), TransitionCocycle.IsOrthogonalCocycle κ →
  ∀ σ : InnerProductScale κ.smoothSections, IsEquivalentToCoordinateNorm σ → σ.HasCompactEmbedding ∧ σ.HasInjectiveInclusion

def CoordinateScaleComplete : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W), TransitionCocycle.IsOrthogonalCocycle κ →
  ∀ σ : InnerProductScale κ.smoothSections, IsEquivalentToCoordinateNorm σ → σ.IsCompleteAllLevels

def CoordinateScaleDifferentialBounds : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W), TransitionCocycle.IsOrthogonalCocycle κ →
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] (κ' : TransitionCocycle 𝒜 W'), TransitionCocycle.IsOrthogonalCocycle κ' →
  ∀ (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' →
  ∀ (P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (k : ℕ), (IsFirstOrderDiffOp P → σ.IsBoundedLinear σ' (k + 1) k P) ∧ (IsZerothOrderDiffOp P → σ.IsBoundedLinear σ' k k P) ∧
    ∀ G : OrthonormalFrameMetric 𝒜, IsAnticommutingSymbolOp G P → IsFirstOrderDiffOp P ∧
      ∃ C, ∀ u, σ.levelNorm (k + 1) u ≤ C * (σ'.levelNorm k (P u) + σ.levelNorm k u)

def CoordinateScaleBilinearBounds : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W), TransitionCocycle.IsOrthogonalCocycle κ →
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] (κ' : TransitionCocycle 𝒜 W'), TransitionCocycle.IsOrthogonalCocycle κ' →
  ∀ (W'' : Type) [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W''] (κ'' : TransitionCocycle 𝒜 W''), TransitionCocycle.IsOrthogonalCocycle κ'' →
  ∀ (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections)
  (σ'' : InnerProductScale κ''.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → IsEquivalentToCoordinateNorm σ'' → ∀ Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections,
  IsPointwiseBilinear Q → ∀ m j, 7 ≤ m → j ≤ m → σ.IsBoundedBilinear σ' σ'' m j j Q ∧ σ.IsBoundedBilinear σ' σ'' j m j Q

def ExistsAdaptedMollifier : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W), TransitionCocycle.IsOrthogonalCocycle κ →
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] (κ' : TransitionCocycle 𝒜 W'), TransitionCocycle.IsOrthogonalCocycle κ' →
  ∀ (G : OrthonormalFrameMetric 𝒜) (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections),
  IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → ZerothInnerEqIntegral G σ → ZerothInnerEqIntegral G σ' → ∀ P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, IsFirstOrderDiffOp P →
  ∃ J Js J' Js', InnerProductScale.IsAdaptedMollifier σ σ' P J Js J' Js'

def FirstOrderSymmetricIsElliptic : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W), TransitionCocycle.IsOrthogonalCocycle κ →
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] (κ' : TransitionCocycle 𝒜 W'), TransitionCocycle.IsOrthogonalCocycle κ' →
  ∀ (G : OrthonormalFrameMetric 𝒜) (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections),
  IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → ZerothInnerEqIntegral G σ → ZerothInnerEqIntegral G σ' → ∀ (P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (Ps : κ'.smoothSections →ₗ[ℝ] κ.smoothSections),
  IsAnticommutingSymbolOp G P → IsAnticommutingSymbolOp G Ps → (∀ u v, σ'.innerForm 0 (P u) v = σ.innerForm 0 u (Ps v)) →
  σ.IsAdmissible ∧ σ'.IsAdmissible ∧ InnerProductScale.IsElliptic σ σ' P Ps ∧ InnerProductScale.HasEllipticRegularity σ σ' 1 P

def ContDiffFamilyDifferentialOperator : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W), TransitionCocycle.IsOrthogonalCocycle κ →
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] (κ' : TransitionCocycle 𝒜 W'), TransitionCocycle.IsOrthogonalCocycle κ' →
  ∀ (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' →
  ∀ (P : ℝ → κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (A : ℝ → 𝒜.LocalFamily ((RealFourSpace →L[ℝ] W) →L[ℝ] W')) (B : ℝ → 𝒜.LocalFamily (W →L[ℝ] W')),
  (∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => A z.1 a z.2) (Set.univ ×ˢ 𝒜.chartTarget a)) →
  (∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => B z.1 a z.2) (Set.univ ×ˢ 𝒜.chartTarget a)) →
  (∀ t, IsFirstOrderRepresentedBy (P t) (A t) (B t)) → ∀ k, ContDiff ℝ ∞ (fun t => σ.continuousExtension σ' (k + 1) k (P t)) ∧
    ((∀ t, A t = 0) → ContDiff ℝ ∞ fun t => σ.continuousExtension σ' k k (P t))

def ContDiffFamilyBilinearAndSection : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W), TransitionCocycle.IsOrthogonalCocycle κ →
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] (κ' : TransitionCocycle 𝒜 W'), TransitionCocycle.IsOrthogonalCocycle κ' →
  ∀ (W'' : Type) [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W''] (κ'' : TransitionCocycle 𝒜 W''), TransitionCocycle.IsOrthogonalCocycle κ'' →
  ∀ (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections)
  (σ'' : InnerProductScale κ''.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → IsEquivalentToCoordinateNorm σ'' →
  (∀ (Q : ℝ → κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) (B : ℝ → 𝒜.LocalFamily (W →L[ℝ] W' →L[ℝ] W'')),
    (∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => B z.1 a z.2) (Set.univ ×ˢ 𝒜.chartTarget a)) →
    (∀ t, IsPointwiseBilinearRepresentedBy (Q t) (B t)) → ∀ m j, 7 ≤ m → j ≤ m →
    ContDiff ℝ ∞ fun t => σ.bilinearExtension σ' σ'' m j j (Q t)) ∧
  ∀ f : ℝ → κ.smoothSections, (∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (f z.1).1 a z.2) (Set.univ ×ˢ 𝒜.chartTarget a)) →
    ∀ k, ContDiff ℝ ∞ fun t => σ.toCompletedLevel k (f t)
end MonopoleEquations
