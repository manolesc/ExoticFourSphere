import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter
noncomputable section
namespace MonopoleEquations.LinearizedDeformationComplex
open MonopoleEquations InnerProductScale

section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem denseRange_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) := (hE S σ S σ k k).2.2.1
theorem injective_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) := (hE S σ S σ k k).2.2.2.1

theorem eq_of_continuous_of_comp_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) {E : Type} [TopologicalSpace E] [T2Space E]
    {f g : σ.CompletedLevel k → E} (hf : Continuous f) (hg : Continuous g) (h : ∀ u, f (σ.toCompletedLevel k u) = g (σ.toCompletedLevel k u)) :
    f = g := (denseRange_toCompletedLevel hE σ k).equalizer hf hg (funext h)

theorem eq_of_continuous_uncurry_of_comp_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) {E : Type} [TopologicalSpace E]
    [T2Space E] {f g : σ.CompletedLevel j → σ'.CompletedLevel k → E} (hf : Continuous fun p : σ.CompletedLevel j × σ'.CompletedLevel k => f p.1 p.2)
    (hg : Continuous fun p : σ.CompletedLevel j × σ'.CompletedLevel k => g p.1 p.2)
    (h : ∀ u v, f (σ.toCompletedLevel j u) (σ'.toCompletedLevel k v) = g (σ.toCompletedLevel j u) (σ'.toCompletedLevel k v)) : ∀ x y, f x y = g x y := by
  have hd : DenseRange (Prod.map (σ.toCompletedLevel j) (σ'.toCompletedLevel k)) := (denseRange_toCompletedLevel hE σ j).prodMap (denseRange_toCompletedLevel hE σ' k)
  have := hd.equalizer hf hg (funext fun p => h p.1 p.2)
  intro x y; exact congrFun this (x, y)

theorem continuousLinearMap_ext_of_comp_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : σ.CompletedLevel k →L[ℝ] E} (h : ∀ u, f (σ.toCompletedLevel k u) = g (σ.toCompletedLevel k u)) : f = g :=
  DFunLike.coe_injective (eq_of_continuous_of_comp_toCompletedLevel hE σ k f.continuous g.continuous h)
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem smoothSections_ext_of_eqOnTargets (hM : LocalOperatorsExist) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u v : κ.smoothSections} (h : 𝒜.EqOnTargets u.1 v.1) : u = v :=
  (hM X 𝒜 W κ hκ W κ hκ).1 u v h

theorem apply_toCompletedLevel_of_extendsLocalOperator (hM : LocalOperatorsExist) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ' : κ'.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections}
    {σ' : InnerProductScale κ'.smoothSections} {j k : ℕ} {f : 𝒜.LocalFamily W → 𝒜.LocalFamily W'} {T : σ.CompletedLevel j → σ'.CompletedLevel k} (hT : ExtendsLocalOperator σ σ' j k f T)
    (u : κ.smoothSections) (v : κ'.smoothSections) (hv : 𝒜.EqOnTargets v.1 (f u.1)) : T (σ.toCompletedLevel j u) = σ'.toCompletedLevel k v := by
  obtain ⟨w, hw, e⟩ := hT u
  rw [e, smoothSections_ext_of_eqOnTargets hM hκ' (u := w) (v := v) (fun a x hx => (hw a hx).trans (hv a hx).symm)]

theorem apply_toCompletedLevel_eq_zero_of_extendsLocalOperator (hM : LocalOperatorsExist) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ' : κ'.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections}
    {σ' : InnerProductScale κ'.smoothSections} {j k : ℕ} {f : 𝒜.LocalFamily W → 𝒜.LocalFamily W'} {T : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k} (hT : ExtendsLocalOperator σ σ' j k f T)
    (u : κ.smoothSections) (hv : 𝒜.EqOnTargets (f u.1) 0) : T (σ.toCompletedLevel j u) = 0 := by
  rw [apply_toCompletedLevel_of_extendsLocalOperator hM hκ' hT u 0 (fun a x hx => by simpa using (hv a hx).symm), map_zero]
end
end MonopoleEquations.LinearizedDeformationComplex
