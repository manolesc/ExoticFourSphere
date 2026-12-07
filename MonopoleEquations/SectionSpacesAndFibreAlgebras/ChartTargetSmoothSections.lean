import MonopoleEquations.SectionSpacesAndFibreAlgebras.GeometricThickening
import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology Manifold RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueSmoothExtension
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem smoothSections_eq_of_eqOnTargets (hM : LocalOperatorsExist) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u v : κ.smoothSections} (h : 𝒜.EqOnTargets u.1 v.1) : u = v :=
  (hM X 𝒜 W κ hκ W κ hκ).1 u v h

theorem exists_smoothSection_eqOnTargets (hM : LocalOperatorsExist) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {f : 𝒜.LocalFamily W} (hf : κ.IsSmoothSection f) :
    ∃ u : κ.smoothSections, 𝒜.EqOnTargets u.1 f :=
  (hM X 𝒜 W κ hκ W κ hκ).2.1 f hf

theorem isSmooth_const {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (c : A) :
    𝒜.IsSmooth (fun _ _ => c : 𝒜.LocalFamily A) := fun _ => contDiffOn_const

theorem smoothSections_add_apply {κ : TransitionCocycle 𝒜 W} (u v : κ.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    (u + v).1 a x = u.1 a x + v.1 a x := rfl

theorem smoothSections_smul_apply {κ : TransitionCocycle 𝒜 W} (c : ℝ) (u : κ.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    (c • u).1 a x = c • u.1 a x := rfl

theorem exists_linearMap_of_pointwise (hM : LocalOperatorsExist) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ' : κ'.IsOrthogonalCocycle) (L : 𝒜.LocalFamily (W →L[ℝ] W'))
    (hS : ∀ u : κ.smoothSections, κ'.IsSmoothSection fun a x => L a x (u.1 a x)) :
    ∃ K : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (K u).1 a x = L a x (u.1 a x) := by
  let g : κ.smoothSections → κ'.smoothSections := fun u => Classical.choose (exists_smoothSection_eqOnTargets hM hκ' (hS u))
  have hg : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (g u).1 a x = L a x (u.1 a x) := fun u a x hx =>
    Classical.choose_spec (exists_smoothSection_eqOnTargets hM hκ' (hS u)) a hx
  refine ⟨{ toFun := g, map_add' := ?_, map_smul' := ?_ }, hg⟩
  · intro u v
    refine smoothSections_eq_of_eqOnTargets hM hκ' fun a x hx => ?_
    simp only [smoothSections_add_apply, hg _ a x hx, map_add]
  · intro c u
    refine smoothSections_eq_of_eqOnTargets hM hκ' fun a x hx => ?_
    simp only [smoothSections_smul_apply, hg _ a x hx, map_smul, RingHom.id_apply]

theorem exists_bilinearMap_of_const (hM : LocalOperatorsExist) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''} (hκ'' : κ''.IsOrthogonalCocycle)
    (β : W →L[ℝ] W' →L[ℝ] W'')
    (hS : ∀ (u : κ.smoothSections) (v : κ'.smoothSections), κ''.IsSmoothSection fun a x => β (u.1 a x) (v.1 a x)) :
    ∃ Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections, IsPointwiseBilinearRepresentedBy Q fun _ _ => β := by
  let g : κ.smoothSections → κ'.smoothSections → κ''.smoothSections := fun u v => Classical.choose (exists_smoothSection_eqOnTargets hM hκ'' (hS u v))
  have hg : ∀ u v a, ∀ x ∈ 𝒜.chartTarget a, (g u v).1 a x = β (u.1 a x) (v.1 a x) := fun u v a x hx =>
    Classical.choose_spec (exists_smoothSection_eqOnTargets hM hκ'' (hS u v)) a hx
  refine ⟨LinearMap.mk₂ ℝ g ?_ ?_ ?_ ?_, fun u v a x hx => ?_⟩
  · intro u u' v
    refine smoothSections_eq_of_eqOnTargets hM hκ'' fun a x hx => ?_
    simp only [smoothSections_add_apply, hg _ _ a x hx, map_add, ContinuousLinearMap.add_apply]
  · intro c u v
    refine smoothSections_eq_of_eqOnTargets hM hκ'' fun a x hx => ?_
    simp only [smoothSections_smul_apply, hg _ _ a x hx, map_smul, ContinuousLinearMap.smul_apply]
  · intro u v v'
    refine smoothSections_eq_of_eqOnTargets hM hκ'' fun a x hx => ?_
    simp only [smoothSections_add_apply, hg _ _ a x hx, map_add]
  · intro c u v
    refine smoothSections_eq_of_eqOnTargets hM hκ'' fun a x hx => ?_
    simp only [smoothSections_smul_apply, hg _ _ a x hx, map_smul]
  · simpa using hg u v a x hx

end WordValueSmoothExtension
end MonopoleEquations
