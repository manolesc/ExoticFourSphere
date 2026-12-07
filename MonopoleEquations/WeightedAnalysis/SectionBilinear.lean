import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace WeightedSectionBilinear
open WeightedPuncturedPlane

section
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

def pointwiseBilinear (β : ℂ → W →L[ℝ] W' →L[ℝ] W'') (f : ℂ → W) (g : ℂ → W') : ℂ → W'' :=
  fun z => β z (f z) (g z)

theorem isScaledDerivBounded_pointwiseBilinear (hT : ScaledDerivBoundedCalculus) {β : ℂ → W →L[ℝ] W' →L[ℝ] W''} {f : ℂ → W} {g : ℂ → W'}
    {p q r : ℝ} (hβ : IsScaledDerivBounded p β) (hf : IsScaledDerivBounded q f) (hg : IsScaledDerivBounded r g) : IsScaledDerivBounded (p + q + r) (pointwiseBilinear β f g) := by
  have h1 := (hT (W →L[ℝ] W' →L[ℝ] W'') W (W' →L[ℝ] W'')).2.2.2.2.2.1
    (ContinuousLinearMap.id ℝ (W →L[ℝ] W' →L[ℝ] W'')) p q β f hβ hf
  exact (hT (W' →L[ℝ] W'') W' W'').2.2.2.2.2.1 (ContinuousLinearMap.id ℝ (W' →L[ℝ] W''))
    (p + q) r _ g h1 hg

theorem pointwiseBilinear_mem (hT : ScaledDerivBoundedCalculus) {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {σ'' : W'' →L[ℝ] W''}
    {β : ℂ → W →L[ℝ] W' →L[ℝ] W''} {p : ℝ} (hβ : IsScaledDerivBounded p β)
    (he : ∀ z ∈ originComplement, ∀ v w, β z (σ v) (σ' w) = σ'' (β (-z) v w)) (u : rapidEquivariantSubmodule σ) (v : rapidEquivariantSubmodule σ') :
    pointwiseBilinear β u.1 v.1 ∈ rapidEquivariantSubmodule σ'' := by
  have hu : IsRapidlyDecaying u.1 ∧ u.1 0 = 0 ∧ ∀ z, u.1 z = σ (u.1 (-z)) := u.2
  have hv : IsRapidlyDecaying v.1 ∧ v.1 0 = 0 ∧ ∀ z, v.1 z = σ' (v.1 (-z)) := v.2
  refine ⟨fun r => ?_, by simp [pointwiseBilinear, hu.2.1], fun z => ?_⟩
  · have h := isScaledDerivBounded_pointwiseBilinear hT hβ (hu.1 (r - p)) (hv.1 0)
    rwa [show p + (r - p) + 0 = r by ring] at h
  · by_cases hz : z = 0
    · subst hz; simp [pointwiseBilinear, hu.2.1, hv.2.1]
    · simp only [pointwiseBilinear]
      rw [hu.2.2 z, hv.2.2 z, he z hz]

def sectionBilinear (hT : ScaledDerivBoundedCalculus) {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {σ'' : W'' →L[ℝ] W''}
    {β : ℂ → W →L[ℝ] W' →L[ℝ] W''} {p : ℝ} (hβ : IsScaledDerivBounded p β)
    (he : ∀ z ∈ originComplement, ∀ v w, β z (σ v) (σ' w) = σ'' (β (-z) v w)) :
    rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ'' :=
  LinearMap.mk₂ ℝ (fun u v => ⟨pointwiseBilinear β u.1 v.1, pointwiseBilinear_mem hT hβ he u v⟩)
    (fun u₁ u₂ v => Subtype.ext (funext fun z => by simp [pointwiseBilinear]))
    (fun c u v => Subtype.ext (funext fun z => by simp [pointwiseBilinear]))
    (fun u v₁ v₂ => Subtype.ext (funext fun z => by simp [pointwiseBilinear]))
    (fun c u v => Subtype.ext (funext fun z => by simp [pointwiseBilinear]))

theorem sectionBilinear_represents (hT : ScaledDerivBoundedCalculus) {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {σ'' : W'' →L[ℝ] W''}
    {β : ℂ → W →L[ℝ] W' →L[ℝ] W''} {p : ℝ} (hβ : IsScaledDerivBounded p β)
    (he : ∀ z ∈ originComplement, ∀ v w, β z (σ v) (σ' w) = σ'' (β (-z) v w)) : RepresentsBilinearMultiplication (sectionBilinear hT hβ he) β :=
  fun _ _ _ _ => rfl
end
end WeightedSectionBilinear
end MonopoleEquations
