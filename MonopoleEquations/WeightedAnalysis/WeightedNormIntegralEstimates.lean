import MonopoleEquations.WeightedAnalysis.WeightSublevelSets
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CompactEmbedding
open WeightedPuncturedPlane

theorem innerProductScale_inner_self_nonneg {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) (u : S) :
    0 ≤ σ.innerForm k u u := (σ.inner_zero_self_nonneg u).trans (σ.inner_zero_le k u)

theorem innerProductScale_levelNorm_sq {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) (u : S) :
    σ.levelNorm k u ^ 2 = σ.innerForm k u u := Real.sq_sqrt (innerProductScale_inner_self_nonneg σ k u)

theorem innerProductScale_inner_sub_self_le {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) (a b : S) :
    σ.innerForm k (a - b) (a - b) ≤ 2 * σ.innerForm k a a + 2 * σ.innerForm k b b := by
  have h := innerProductScale_inner_self_nonneg σ k (a + b)
  have hs := σ.inner_symm k b a
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h ⊢
  linarith

section
variable [Fact ScaleFunctionsProperties] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem integral_le_mul_setIntegral_add_of_le_indicator {F G H : ℂ → ℝ} (R M : ℝ) (hF : Integrable F) (hG : Integrable G)
    (hH : IntegrableOn H (weightSublevelSet R)) (h : ∀ z ∈ originComplement, F z ≤ M * (weightSublevelSet R).indicator H z + G z) :
    ∫ z, F z ≤ M * (∫ z in weightSublevelSet R, H z) + ∫ z, G z := by
  have hI1 : Integrable (fun z => M * (weightSublevelSet R).indicator H z) :=
    (hH.integrable_indicator (measurableSet_weightSublevelSet R)).const_mul M
  calc ∫ z, F z ≤ ∫ z, (M * (weightSublevelSet R).indicator H z + G z) :=
        integral_mono_ae hF (hI1.add hG) (ae_volume_mem_puncturedPlane.mono h)
    _ = _ := by
        rw [integral_add hI1 hG, integral_const_mul, integral_indicator (measurableSet_weightSublevelSet R)]

theorem integrableOn_scaledJetNormSq_weightSublevelSet [Fact ScaledJetCalculus] {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) (j : ℕ) (R : ℝ) :
    IntegrableOn (scaledJetNormSq j f) (weightSublevelSet R) :=
  ContinuousOn.integrableOn_compact (isCompact_weightSublevelSet R)
    ((((Fact.out : ScaledJetCalculus) A A A j).1 f hf).1.mono fun z hz => hz.1)

theorem setIntegral_scaledJetNormSq_le_weightedNormSq [Fact ScaledJetCalculus] {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) {p : ℝ} (hp : 0 ≤ p) (j : ℕ)
    (R : ℝ) (hi : Integrable (weightedNormIntegrand p j f)) : ∫ z in weightSublevelSet R, scaledJetNormSq j f z ≤ weightedNormSq p j f :=
  (setIntegral_mono_on (integrableOn_scaledJetNormSq_weightSublevelSet hf j R) hi.integrableOn (measurableSet_weightSublevelSet R)
    fun z _ => scaledJetNormSq_le_weightedNormIntegrand hp j f z).trans
    (setIntegral_le_integral hi (Eventually.of_forall fun z => weightedNormIntegrand_nonneg p j f z))

theorem weightedNormIntegrand_le_indicator_add_succ {p : ℝ} (hp : 0 ≤ p) {R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hcl : ∀ z ∈ weightSublevelSet R, c ≤ lengthScale z) (j : ℕ) (f : ℂ → A) {z : ℂ} (hz : z ∈ originComplement) :
    weightedNormIntegrand p j f z ≤ R ^ (2 * p) / c ^ 2 * (weightSublevelSet R).indicator (scaledJetNormSq j f) z + weightedNormIntegrand (p + 1) (j + 1) f z / R ^ 2 := by
  by_cases h : z ∈ weightSublevelSet R
  · rw [Set.indicator_of_mem h]
    have := weightedNormIntegrand_le_of_mem_weightSublevelSet hp hc hcl j f h
    have := weightedNormIntegrand_nonneg (p + 1) (j + 1) f z
    have : 0 ≤ weightedNormIntegrand (p + 1) (j + 1) f z / R ^ 2 := by positivity
    linarith
  · rw [Set.indicator_of_notMem h, mul_zero, zero_add]
    have hr : R < slowWeight z := by
      by_contra h'
      exact h ⟨hz, not_lt.1 h'⟩
    exact (weightedNormIntegrand_le_succ p j f z).trans (weightedNormIntegrand_le_div_of_lt_slowWeight p hR (j + 1) f hr)

theorem weightedNormIntegrand_le_indicator_add_approx {q : ℝ} (hq : 0 ≤ q) {R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hcl : ∀ z ∈ weightSublevelSet R, c ≤ lengthScale z) (j : ℕ) {f g : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement)
    (hg : ContDiffOn ℝ ∞ g originComplement) {z : ℂ} (hz : z ∈ originComplement) :
    weightedNormIntegrand q j f z ≤ R ^ (2 * q) / c ^ 2 * (weightSublevelSet R).indicator (scaledJetNormSq j f) z +
      (2 * weightedNormIntegrand q j (f - g) z + 2 * (weightedNormIntegrand (q + 1) j g z / R ^ 2)) := by
  have h1 := weightedNormIntegrand_nonneg q j (f - g) z
  have h2 := weightedNormIntegrand_nonneg (q + 1) j g z
  have h3 : 0 ≤ weightedNormIntegrand (q + 1) j g z / R ^ 2 := by positivity
  by_cases h : z ∈ weightSublevelSet R
  · rw [Set.indicator_of_mem h]
    have := weightedNormIntegrand_le_of_mem_weightSublevelSet hq hc hcl j f h
    linarith
  · rw [Set.indicator_of_notMem h, mul_zero, zero_add]
    have hr : R < slowWeight z := by
      by_contra h'
      exact h ⟨hz, not_lt.1 h'⟩
    have := weightedNormIntegrand_le_two_mul_sub_add hf hg q j hz
    have := weightedNormIntegrand_le_div_of_lt_slowWeight q hR j g hr
    linarith
end

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {σ : W →L[ℝ] W}

theorem contDiffOn_of_mem_rapidEquivariantSubmodule (u : rapidEquivariantSubmodule σ) : ContDiffOn ℝ ∞ u.1 originComplement := (u.2.1 0).contDiffOn

theorem integrable_weightedNormIntegrand_of_mem_rapidEquivariant [Fact ScaledDerivBoundedCalculus] (u : rapidEquivariantSubmodule σ) (q : ℝ) (j : ℕ) : Integrable (weightedNormIntegrand q j u.1) :=
  ((((Fact.out : ScaledDerivBoundedCalculus) W W W).2.2.2.1 (-2 - q) u.1 (u.2.1 _)).2.2.2.2 q j (by linarith))
end

end CompactEmbedding
end MonopoleEquations
