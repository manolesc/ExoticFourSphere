import MonopoleEquations.WeightedAnalysis.DerivativeBoundByCovariantDeriv
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations.GaugeGroupL2Bounds
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem integrable_sq_norm_div_lengthScale_sq [Fact ScaledDerivBoundedCalculus] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ℂ → W) (hf : IsRapidlyDecaying f) :
    Integrable (fun z => ‖f z‖ ^ 2 / lengthScale z ^ 2) := by
  have := ((Fact.out : ScaledDerivBoundedCalculus) W W W).2.2.2.1 (-2) f (hf (-2)) |>.2.2.2.2 0 0 (by norm_num)
  have e : weightedNormIntegrand 0 0 f = fun z => ‖f z‖ ^ 2 / lengthScale z ^ 2 := funext (weightedDerivNorm_zero_zero f)
  rwa [e] at this

theorem inner_zero_eq_integral_of_isStandardScale {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {σ : W →L[ℝ] W} {s : InnerProductScale (rapidEquivariantSubmodule σ)}
    (hs : IsStandardScale s) (u : rapidEquivariantSubmodule σ) : s.innerForm 0 u u = ∫ z, ‖u.1 z‖ ^ 2 / lengthScale z ^ 2 := by
  rw [hs.inner_zero_eq_integral u u]
  simp only [real_inner_self_eq_norm_sq]

theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ originComplement := by
  have : originComplement ∈ ae (volume : Measure ℂ) := compl_mem_ae_iff.2 (measure_singleton 0)
  exact this

theorem sqrt_le_of_le_add_mul (Q E A X Y : ℝ) (hE : 0 ≤ E) (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : Q ≤ E + A * (X + Y)) : √Q ≤ (1 + E + A) * (1 + √X + √Y) := by
  rw [Real.sqrt_le_iff]
  have sx := Real.sqrt_nonneg X
  have sy := Real.sqrt_nonneg Y
  have hx := Real.sq_sqrt hX
  have hy := Real.sq_sqrt hY
  refine ⟨by positivity, h.trans ?_⟩
  have h1 : (1 + √X + √Y) ^ 2 ≥ 1 + X + Y := by nlinarith
  have h2 : (1 + E + A) ^ 2 ≥ 1 + E + A := by nlinarith
  have h3 : 1 + E + A ≥ E := by linarith
  have h4 : 1 + E + A ≥ A := by linarith
  calc E + A * (X + Y) ≤ (1 + E + A) * (1 + X + Y) := by nlinarith
    _ ≤ (1 + E + A) ^ 2 * (1 + X + Y) := by nlinarith
    _ ≤ (1 + E + A) ^ 2 * (1 + √X + √Y) ^ 2 := by gcongr
    _ = _ := by ring

variable (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (h𝒮 : D.IsConcreteRealization 𝒮)
include hD h𝒮

theorem algebraScale_inner_zero_self : ∀ g : D.FibreAlgebraSectionSpace, 𝒮.algebraScale.innerForm 0 g g = ‖g.1‖ ^ 2 + ∫ z, ‖g.2.1 z‖ ^ 2 / lengthScale z ^ 2 := by
  intro g
  obtain ⟨s, hs, he⟩ := h𝒮.exists_algebraScale_eq_prod
  rw [he, ← inner_zero_eq_integral_of_isStandardScale hs g.2]
  simp [InnerProductScale.orthogonalProd, InnerProductScale.ofInnerProductSpace]

end MonopoleEquations.GaugeGroupL2Bounds
