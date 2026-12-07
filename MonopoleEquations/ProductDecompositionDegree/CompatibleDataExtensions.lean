import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.CompatibleDataExistence
open MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']

theorem exists_extendsFibreMap (hL : CompletedSpaceExtensionExists) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections}
    (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') (L : W →L[ℝ] W') (h : κ.IsConstantBundleMap κ' L)
    (k : ℕ) : ∃ T : σ.CompletedLevel k →L[ℝ] σ'.CompletedLevel k, ExtendsFibreMap σ σ' k k L T :=
  ((hL X 𝒜 W κ σ hκ hσ).2 W' κ' σ' hκ' hσ').1 L h k k le_rfl

theorem exists_extendsScaledL2Inner (hL : CompletedSpaceExtensionExists) {κ : TransitionCocycle 𝒜 W} {σ : InnerProductScale κ.smoothSections} (hκ : κ.IsOrthogonalCocycle) (hσ : IsEquivalentToCoordinateNorm σ)
    (G : OrthonormalFrameMetric 𝒜) (j k : ℕ) (c : ℝ) : ∃ p, ExtendsScaledL2Inner G σ j k c p :=
  ((hL X 𝒜 W κ σ hκ hσ).1 G j k).1 c

theorem exists_extendsBilinearFibreMap (hL : CompletedSpaceExtensionExists) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''} {σ : InnerProductScale κ.smoothSections}
    {σ' : InnerProductScale κ'.smoothSections} {σ'' : InnerProductScale κ''.smoothSections} (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (hκ'' : κ''.IsOrthogonalCocycle)
    (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') (hσ'' : IsEquivalentToCoordinateNorm σ'') (β : W →L[ℝ] W' →L[ℝ] W'')
    (hβ : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v w, β (κ a b x v) (κ' a b x w) = κ'' a b x (β v w)) :
    ∃ T : σ.CompletedLevel (7 + 1) →L[ℝ] σ'.CompletedLevel (7 + 1) →L[ℝ] σ''.CompletedLevel 7,
      ExtendsPointwiseBinaryMap σ σ' σ'' (7 + 1) (7 + 1) 7 (fun v w => β v w) fun x y => T x y :=
  (((hL X 𝒜 W κ σ hκ hσ).2 W' κ' σ' hκ' hσ').2.2 W'' κ'' σ'' hκ'' hσ'' β hβ).1

theorem extendsLocalOperator_continuousExtension (hE : ContinuousExtensionProperties) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections}
    {j k : ℕ} {f : 𝒜.LocalFamily W → 𝒜.LocalFamily W'} (P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (hP : ∀ u, 𝒜.EqOnTargets (P u).1 (f u.1))
    (hB : σ.IsBoundedLinear σ' j k P) : ExtendsLocalOperator σ σ' j k f (σ.continuousExtension σ' j k P) := fun u =>
  ⟨P u, hP u, (hE κ.smoothSections σ κ'.smoothSections σ' j k).2.2.2.2.2.2.2.1 P hB u⟩

theorem extendsLocalOperator_comp_extendsFibreMap {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''} {σ : InnerProductScale κ.smoothSections}
    {σ' : InnerProductScale κ'.smoothSections} {σ'' : InnerProductScale κ''.smoothSections} {j k : ℕ} {f : 𝒜.LocalFamily W → 𝒜.LocalFamily W'} {L : W' → W''}
    {T : σ.CompletedLevel j → σ'.CompletedLevel k} {T' : σ'.CompletedLevel k → σ''.CompletedLevel k} (hT : ExtendsLocalOperator σ σ' j k f T) (hT' : ExtendsFibreMap σ' σ'' k k L T') :
    ExtendsLocalOperator σ σ'' j k (fun u a x => L (f u a x)) fun z => T' (T z) := fun u => by
  obtain ⟨v, hv, hvT⟩ := hT u
  obtain ⟨w, hw, hwT⟩ := hT' v
  refine ⟨w, fun a x hx => ?_, by show T' (T _) = _; rw [hvT, hwT]⟩
  rw [hw a hx]; exact congrArg L (hv a hx)

end
end MonopoleEquations.CompatibleDataExistence
