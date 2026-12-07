import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace GaugeActionFreeness

theorem isScaledDerivBounded_of_hasCompactSupport [Fact ScaleFunctionsProperties] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {h : ℂ → A}
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) : IsScaledDerivBounded 0 h := by
  have hg := (Fact.out : ScaleFunctionsProperties)
  refine ⟨hh.contDiffOn, fun k => ?_⟩
  have hb : ∀ j : ℕ, ∃ M, ∀ z, ‖iteratedFDeriv ℝ j h z‖ ≤ M := fun j =>
    (hh.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv j)
  choose M hM using hb
  refine ⟨∑ j ∈ Finset.range (k + 1), (M j) ^ 2, fun z _ => ?_⟩
  simp only [mul_zero, Real.rpow_zero, mul_one]
  unfold scaledJetNormSq
  refine Finset.sum_le_sum fun j _ => ?_
  have he0 : 0 < lengthScale z := (hg.2.2.1 z).1
  have he1 : lengthScale z ≤ 1 := (hg.2.2.1 z).2.1
  have hp : lengthScale z ^ j ≤ 1 := pow_le_one₀ he0.le he1
  have hp0 : 0 ≤ lengthScale z ^ j := pow_nonneg he0.le j
  have hn := norm_nonneg (iteratedFDeriv ℝ j h z)
  have h1 : lengthScale z ^ j * ‖iteratedFDeriv ℝ j h z‖ ≤ M j := by nlinarith [hM j z]
  have h0 : 0 ≤ lengthScale z ^ j * ‖iteratedFDeriv ℝ j h z‖ := by positivity
  nlinarith

def invCouplingInnerCLM (t : GaugeFactor 2 2 → ℝ) : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] ℝ := innerSL ℝ ∘L InfinitesimalGaugeAlgebra.couplingScale (fun f => (t f)⁻¹)

theorem couplingWeightedInnerLinear_apply (t : GaugeFactor 2 2 → ℝ) (x y : GaugeAlgebra) : invCouplingInnerCLM t x y = couplingWeightedInner t x y := by
  show inner ℝ (InfinitesimalGaugeAlgebra.couplingScale (fun f => (t f)⁻¹) x) y = _
  rw [PiLp.inner_apply, couplingWeightedInner]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [InfinitesimalGaugeAlgebra.couplingScale_apply, real_inner_eq_re_inner, RCLike.inner_apply]
  simp only [conj_trivial, RCLike.re_to_real]
  field_simp

theorem couplingWeightedInner_self_nonneg {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, 0 < t f) (x : GaugeAlgebra) : 0 ≤ couplingWeightedInner t x x :=
  Finset.sum_nonneg fun α _ => div_nonneg (mul_self_nonneg _) (ht _).le

theorem eq_zero_of_couplingWeightedInner_self_eq_zero {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, 0 < t f) {x : GaugeAlgebra} (h : couplingWeightedInner t x x = 0) : x = 0 := by
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun α _ => div_nonneg (mul_self_nonneg (x α)) (ht α.factor).le).1 h
  ext α
  have := h2 α (Finset.mem_univ _)
  rw [div_eq_zero_iff] at this
  rcases this with h3 | h3
  · simpa using mul_self_eq_zero.1 h3
  · exact absurd h3 (ht _).ne'

theorem one_lt_rank_real_complex : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]; norm_num

theorem isPreconnected_puncturedPlane : IsPreconnected originComplement :=
  (isConnected_compl_singleton_of_one_lt_rank one_lt_rank_real_complex (0 : ℂ)).isPreconnected

theorem puncturedPlane_mem_cocompact : originComplement ∈ cocompact ℂ := isCompact_singleton.compl_mem_cocompact

theorem eq_of_fderiv_eq_zero_of_tendsto_cocompact {f : ℂ → ℝ} (hf : DifferentiableOn ℝ f originComplement) (h1 : ∀ z ∈ originComplement, fderiv ℝ f z 1 = 0)
    (hI : ∀ z ∈ originComplement, fderiv ℝ f z Complex.I = 0) {l : ℝ} (hl : Tendsto f (cocompact ℂ) (𝓝 l)) :
    ∀ z ∈ originComplement, f z = l := by
  have hd : EqOn (fderiv ℝ f) 0 originComplement := by
    intro z hz
    ext1 v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp
    rw [hv, map_add, map_smul, map_smul, h1 z hz, hI z hz]
    simp
  obtain ⟨a, ha⟩ := isOpen_puncturedPlane.exists_is_const_of_fderiv_eq_zero isPreconnected_puncturedPlane hf hd
  have h2 : Tendsto f (cocompact ℂ) (𝓝 a) :=
    tendsto_const_nhds.congr' (Filter.mem_of_superset puncturedPlane_mem_cocompact fun z hz => (ha z hz).symm)
  have := tendsto_nhds_unique h2 hl
  intro z hz
  rw [ha z hz, this]

end GaugeActionFreeness
end MonopoleEquations
